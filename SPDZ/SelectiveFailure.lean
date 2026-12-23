/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import SPDZ.FieldProtocol
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-!
# Pillar 2: selective failure of single-batch SPDZ

In the single-batch variant `singleBatchReal`, honest parties open the circuit outputs
*before* verifying the MACs of the opened multiplication masks.  On the one-gate circuit
`(x_0, x_1) ↦ x_0 * x_1` with `x_0 = 0`, a corrupt party that adds `+1` to its share of the
opened mask `d` turns the output into `(x_0 + 1) * x_1 = x_1`: the honest input `x_1` is
opened in the clear, although the ideal output `0 * x_1 = 0` reveals nothing about it.

Main theorem: `SPDZ.single_batch_pillar2` (flagship form:
`SPDZ.single_batch_selective_failure_separation` in `Solution.lean`).  For every `a ≠ b`, the
ideal outputs on `![0, a]` and `![0, b]` agree, yet the real joint views are at total
variation distance `1`; consequently no simulator that only receives the ideal output
gets within `1/2` of both, and the subsequent `MACCheck` aborts with probability exactly
`1 - (2q - 1)/q^2` — too late.
-/

@[expose] public section

namespace SPDZ

open Finset

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem mulCircuit_errWire (x : Fin 2 → F) (δ : Fin 1 → F × F) :
    ((mulCircuit F).out 0).eval (evalErrWires (mulCircuit F) x δ) =
      (x 0 + (δ 0).1) * (x 1 + (δ 0).2) := by
  have h2 : evalErrWires (mulCircuit F) x δ ⟨2 + (0 : Fin 1).val, by decide⟩ =
      errStep (mulCircuit F) δ 0 (wiresUpTo x (errStep (mulCircuit F) δ) 0 (Nat.zero_le _)) :=
    wires_gate _ _ 0
  have hout : ∀ W : Fin (2 + 1) → F, ((mulCircuit F).out 0).eval W = W 2 := by
    intro W; simp [LinComb.eval, mulCircuit, Fin.sum_univ_succ]
  have hl : ∀ v : Fin (2 + (0 : Fin 1).val) → F, ((mulCircuit F).left 0).eval v = v 0 := by
    intro v; simp [LinComb.eval, mulCircuit]
  have hr : ∀ v : Fin (2 + (0 : Fin 1).val) → F, ((mulCircuit F).right 0).eval v = v 1 := by
    intro v; simp [LinComb.eval, mulCircuit, Fin.sum_univ_succ]
  rw [hout]
  show evalErrWires (mulCircuit F) x δ ⟨2 + (0 : Fin 1).val, by decide⟩ = _
  rw [h2, errStep, hl, hr]
  rfl

omit [DecidableEq F] in
/-- The one-gate circuit computes `x_0 * x_1`. -/
theorem mulCircuit_eval (x : Fin 2 → F) : (mulCircuit F).eval x = ![x 0 * x 1] := by
  have := mulCircuit_errWire x 0
  simp only [evalErrWires_zero] at this
  funext l
  fin_cases l
  simp [ArithCircuit.eval, this]

section Generic

variable {n numIn numMul numOut : ℕ} (circ : ArithCircuit F numIn numMul numOut)
  (C : Finset (Fin n)) (h0 : Fin n)

/-! ### Decomposition of the single-batch execution -/

section Decomp

variable (adv : SingleBatchAdversary F n C circ) (x : Fin numIn → F)
  (ω : FieldRand F n numIn numMul numOut)

def sbRun : Fin (numIn + numMul) → AuthShare F n × GateRec F n :=
  onlineRun circ C h0 adv.mulMask x (ω.keys h0) ω.prep

def sbO : Fin numOut → AuthShare F n := outputShares circ h0 (ω.keys h0) (sbRun circ C h0 adv x ω)

def sbSh : Fin numOut → Fin n → F := fun l i => (sbO circ C h0 adv x ω l).val i

def sbCp : C → PartyPrep F numIn numMul := corruptPrep C h0 (ω.keys h0) x ω.prep

def sbY : Fin numOut → F := fun l =>
  ∑ j : C, adv.outShift (sbCp C h0 x ω) (onlineView (sbRun circ C h0 adv x ω))
    (sbSh circ C h0 adv x ω) j l + ∑ i ∈ Cᶜ, sbSh circ C h0 adv x ω l i

def sbσ : Fin n → F := fun i =>
  AuthShare.checkResidual (ω.keys h0) ω.r1 (stage1Shares (sbRun circ C h0 adv x ω))
      (stage1Opened (sbRun circ C h0 adv x ω)) i +
    AuthShare.checkResidual (ω.keys h0) ω.r2 (sbO circ C h0 adv x ω) (sbY circ C h0 adv x ω) i

theorem singleBatch_opened :
    (singleBatchReal circ C h0 x adv ω).opened = sbY circ C h0 adv x ω := rfl

theorem singleBatch_acc :
    (singleBatchReal circ C h0 x adv ω).acc =
      decide (∑ j : C, adv.commit (sbCp C h0 x ω) (onlineView (sbRun circ C h0 adv x ω))
          (sbSh circ C h0 adv x ω) ω.r1 ω.r2 (fun j => sbσ circ C h0 adv x ω j) j +
        ∑ i ∈ Cᶜ, sbσ circ C h0 adv x ω i = 0) := rfl

end Decomp

/-! ### The selective-failure adversary -/

variable (j0 : Fin n)

omit [DecidableEq F] in
theorem sf_runErr (hj0 : j0 ∈ C) (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    runErr (sbRun circ C h0 (selectiveFailureAdv F n C j0 circ) x ω) = fun _ => (1, 0) :=
  forge_runErr circ C h0 hj0 x (ω.keys h0) ω.prep

omit [DecidableEq F] in
/-- The opened outputs are the (error-propagated) output secrets. -/
theorem sf_opened (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    sbY circ C h0 (selectiveFailureAdv F n C j0 circ) x ω =
      fun l => (sbO circ C h0 (selectiveFailureAdv F n C j0 circ) x ω l).secret := by
  funext l
  have hsh : ∀ cp ov (sh : Fin numOut → Fin n → F) j l,
      (selectiveFailureAdv F n C j0 circ).outShift cp ov sh j l = sh l j := fun _ _ _ _ _ => rfl
  unfold sbY
  simp only [hsh]
  rw [Finset.sum_coe_sort C (fun j => sbSh circ C h0 (selectiveFailureAdv F n C j0 circ) x ω l j),
    Finset.sum_add_sum_compl]
  rfl

/-- The single-batch `MACCheck` accepts iff the key coordinates hit the forgery
hyperplane of the `+1` error. -/
theorem sf_acc_iff (hj0 : j0 ∈ C) (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    (singleBatchReal circ C h0 x (selectiveFailureAdv F n C j0 circ) ω).acc = true ↔
      (ω.αh0 + ∑ i ∈ univ.erase h0, ω.αRest i) * ∑ k, ω.r1 k * maskInd F numMul k = 0 := by
  set adv := selectiveFailureAdv F n C j0 circ
  have hcm : ∀ cp ov sh r1 r2 σ, adv.commit cp ov sh r1 r2 σ = σ := fun _ _ _ _ _ _ => rfl
  rw [singleBatch_acc, decide_eq_true_iff]
  simp only [hcm]
  rw [Finset.sum_coe_sort C (fun j => sbσ circ C h0 adv x ω j), Finset.sum_add_sum_compl]
  unfold sbσ
  rw [Finset.sum_add_distrib,
    AuthShare.sum_checkResidual (ω.keys h0) ω.r1 (stage1Shares (sbRun circ C h0 adv x ω))
      (stage1Opened (sbRun circ C h0 adv x ω)) (stage1Shares_valid circ C h0 adv.mulMask x _ _),
    AuthShare.sum_checkResidual (ω.keys h0) ω.r2 (sbO circ C h0 adv x ω) (sbY circ C h0 adv x ω)
      (outputShares_valid circ C h0 adv.mulMask x _ _), sf_opened]
  have h1 : ∀ k, stage1Opened (sbRun circ C h0 adv x ω) k -
      (stage1Shares (sbRun circ C h0 adv x ω) k).secret = maskInd F numMul k := fun k =>
    congrFun (stage1Err_of_shift (sf_runErr circ C h0 j0 hj0 x ω)) k
  have hkeys : ω.keys h0 = keysOf h0 ω.αRest ω.αh0 := rfl
  have h2 : ∀ l, (sbO circ C h0 (selectiveFailureAdv F n C j0 circ) x ω l).secret -
      (sbO circ C h0 adv x ω l).secret = 0 := fun l => sub_self _
  simp only [h1, hkeys, globalKey_keysOf]
  simp [h2]

end Generic

/-! ### Pillar 2 -/

/-- **Pillar 2: single-batch selective-failure separation.**

On the circuit `x_0 * x_1`, against the explicit adversary in which corrupt party `j0`
adds `+1` to its `d`-broadcast, for any two values `a ≠ b` of the honest input `x_1`:

1. the ideal outputs on `![0, a]` and `![0, b]` coincide (both equal `![0]`);
2. the real joint views of the single-batch protocol are at total variation distance `1`;
3. hence no simulator receiving only the ideal output can be within `1/2` of both;
4. the (late) `MACCheck` aborts with probability exactly `1 - (2q - 1)/q^2`. -/
theorem single_batch_pillar2 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (C : Finset (Fin n)) (h0 : Fin n) (hh0 : h0 ∉ C) (j0 : Fin n)
    (hj0 : j0 ∈ C) (a b : F) (hab : a ≠ b) :
    (mulCircuit F).eval ![0, a] = ![0] ∧
    (mulCircuit F).eval ![0, a] = (mulCircuit F).eval ![0, b] ∧
    FinProb.tvDist (singleBatchReal (mulCircuit F) C h0 ![0, a] (selectiveFailureAdv F n C j0 _))
        (singleBatchReal (mulCircuit F) C h0 ![0, b] (selectiveFailureAdv F n C j0 _)) = 1 ∧
    (∀ (Ωs : Type) [Fintype Ωs] [Nonempty Ωs]
        (sim : (Fin 1 → F) → Ωs → SingleBatchView F n C 2 1 1),
      1 / 2 ≤ FinProb.tvDist
          (singleBatchReal (mulCircuit F) C h0 ![0, a] (selectiveFailureAdv F n C j0 _))
          (sim ((mulCircuit F).eval ![0, a])) ∨
      1 / 2 ≤ FinProb.tvDist
          (singleBatchReal (mulCircuit F) C h0 ![0, b] (selectiveFailureAdv F n C j0 _))
          (sim ((mulCircuit F).eval ![0, b]))) ∧
    (∀ x : Fin 2 → F,
      FinProb.prob (fun ω => (singleBatchReal (mulCircuit F) C h0 x
          (selectiveFailureAdv F n C j0 _) ω).acc = false) =
        1 - (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2) := by
  have hideal : ∀ c : F, (mulCircuit F).eval ![0, c] = ![0] := by
    intro c; rw [mulCircuit_eval]; simp
  -- the opened output reveals the honest input `x_1`
  have hopen : ∀ (c : F) (ω : FieldRand F n 2 1 1),
      (singleBatchReal (mulCircuit F) C h0 ![0, c] (selectiveFailureAdv F n C j0 _) ω).opened 0
        = c := by
    intro c ω
    rw [singleBatch_opened, sf_opened]
    show (sbO (mulCircuit F) C h0 (selectiveFailureAdv F n C j0 (mulCircuit F)) ![0, c] ω 0).secret
      = c
    unfold sbO outputShares
    rw [AuthShare.secret_evalLinComb]
    have hs := fun w => run_secret_eq (mulCircuit F) C h0 hh0
      (selectiveFailureAdv F n C j0 (mulCircuit F)).mulMask ![0, c] (ω.keys h0) ω.prep w
    simp only [sbRun] at hs ⊢
    simp only [hs]
    rw [show runErr (onlineRun (mulCircuit F) C h0 (selectiveFailureAdv F n C j0 (mulCircuit F)).mulMask
      ![0, c] (ω.keys h0) ω.prep) = fun _ => (1, 0) from sf_runErr (mulCircuit F) C h0 j0 hj0 _ ω]
    rw [mulCircuit_errWire]
    simp
  have htv : FinProb.tvDist
      (singleBatchReal (mulCircuit F) C h0 ![0, a] (selectiveFailureAdv F n C j0 _))
      (singleBatchReal (mulCircuit F) C h0 ![0, b] (selectiveFailureAdv F n C j0 _)) = 1 := by
    apply FinProb.tvDist_eq_one_of_disjoint
    intro ω₁ ω₂ h
    apply hab
    rw [← hopen a ω₁, ← hopen b ω₂, h]
  refine ⟨hideal a, (hideal a).trans (hideal b).symm, htv, ?_, ?_⟩
  · intro Ωs _ _ sim
    rw [hideal a, hideal b]
    by_contra hcon
    push Not at hcon
    have := FinProb.tvDist_triangle
      (singleBatchReal (mulCircuit F) C h0 ![0, a] (selectiveFailureAdv F n C j0 _))
      (sim ![0]) (singleBatchReal (mulCircuit F) C h0 ![0, b] (selectiveFailureAdv F n C j0 _))
    rw [htv, FinProb.tvDist_comm (sim ![0])] at this
    linarith [hcon.1, hcon.2]
  · intro x
    rw [FinProb.prob_congr (Q := fun ω => ¬ ((singleBatchReal (mulCircuit F) C h0 x
      (selectiveFailureAdv F n C j0 _) ω).acc = true)) (fun ω => by simp), FinProb.prob_not,
      FinProb.prob_congr (fun ω => sf_acc_iff (mulCircuit F) C h0 j0 hj0 x ω),
      prob_key_forgery h0 _ (maskInd_ne_zero (0 : Fin 1))]

end SPDZ
