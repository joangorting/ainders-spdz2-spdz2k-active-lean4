/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import SPDZ.SelectiveFailure

/-!
# Exact tightness of the SPDZ2 simulation bound in total variation distance

On the one-gate circuit `x_0 * x_1` with two parties, `C = {0}`, `h0 = 1` and honest
inputs `x = ![0, 1]`, the forging adversary `forgeAdv` (party `0` adds `+1` to its share
of the opened mask `d` and otherwise behaves honestly) satisfies

`tvDist (spdz2Real …) (spdz2Sim …) = (2q - 1) / q^2`

*exactly*.  The lower bound is witnessed by the distinguisher "the honest output is
`some 1`": in the real execution this happens precisely when Stage 1 accepts the forged
mask (probability `(2q - 1)/q^2`), and the simulator only ever outputs `none` or the
ideal output `0`.  So the bound `spdz2_tvDist_le` is attained by the total variation
distance itself, not only by the bad event.
-/

@[expose] public section

namespace SPDZ

open Finset

section Generic

variable {F : Type*} [Field F] [DecidableEq F] {n numIn numMul numOut : ℕ}
  (circ : ArithCircuit F numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)

/-- The simulator only ever outputs `none` or the ideal output. -/
theorem spdz2Sim_output (adv : AdaptiveSPDZAdversary F n C circ) (idealOut : Fin numOut → F)
    (ω : FieldRand F n numIn numMul numOut) :
    (spdz2Sim circ C h0 adv idealOut ω).output = none ∨
      (spdz2Sim circ C h0 adv idealOut ω).output = some idealOut := by
  rw [spdz2Sim_eq]
  show (fieldStage2 adv _ _ _ _ _ (fun _ => idealOut)).2 = none ∨
    (fieldStage2 adv _ _ _ _ _ (fun _ => idealOut)).2 = some idealOut
  unfold fieldStage2
  split_ifs <;> simp

/-- For an adversary that behaves honestly in Stage 2, the real honest output is the
vector of output secrets whenever Stage 1 accepts. -/
theorem spdz2Real_output_of_honest_stage2 (adv : AdaptiveSPDZAdversary F n C circ)
    (hos : ∀ cp st (sh : Fin numOut → Fin n → F) j l, adv.stage2OutShift cp st sh j l = sh l j)
    (hc2 : ∀ cp st sh r σ, adv.stage2Commit cp st sh r σ = σ)
    (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    (spdz2Real circ C h0 x adv ω).output =
      if (fieldStage1 circ C h0 adv x ω).acc1 = true then
        some (fun l => (realO circ C h0 adv x ω l).secret) else none := by
  have hy : (fun l => ∑ j : C, adv.stage2OutShift (corruptPrep C h0 (ω.keys h0) x ω.prep)
      (fieldStage1 circ C h0 adv x ω) (realSh circ C h0 adv x ω) j l +
      ∑ i ∈ Cᶜ, realSh circ C h0 adv x ω l i) =
        fun l => (realO circ C h0 adv x ω l).secret := by
    funext l
    simp only [hos]
    rw [Finset.sum_coe_sort C (fun j => realSh circ C h0 adv x ω l j), Finset.sum_add_sum_compl]
    rfl
  rw [spdz2Real_eq]
  show (fieldStage2 adv _ _ _ _ _ _).2 = _
  unfold fieldStage2
  by_cases hacc : (fieldStage1 circ C h0 adv x ω).acc1 = true
  · rw [ite_eq_left hacc, ite_eq_left hacc]
    simp only [hy]
    rw [ite_eq_left]
    rw [decide_eq_true_eq]
    simp only [hc2]
    rw [Finset.sum_coe_sort C (fun j => realσ2 circ C h0 adv x ω
      (fun l => (realO circ C h0 adv x ω l).secret) j), Finset.sum_add_sum_compl]
    unfold realσ2
    rw [AuthShare.sum_checkResidual (ω.keys h0) ω.r2 (realO circ C h0 adv x ω) _
      (outputShares_valid circ C h0 adv.mulMask x (ω.keys h0) ω.prep)]
    simp
  · rw [ite_eq_right hacc, ite_eq_right hacc]

/-- Stage-1 acceptance of the forging adversary, on arbitrary inputs. -/
theorem forge_acc1_iff {j0 : Fin n} (hj0 : j0 ∈ C) (inp : Fin numIn → F)
    (ω : FieldRand F n numIn numMul numOut) :
    (fieldStage1 circ C h0 (forgeAdv circ C j0) inp ω).acc1 = true ↔
      (ω.αh0 + ∑ i ∈ univ.erase h0, ω.αRest i) * ∑ k, ω.r1 k * maskInd F numMul k = 0 := by
  set adv1 := forgeAdv circ C j0
  have hS : stage1Err (fieldRun circ C h0 adv1 inp ω) = maskInd F numMul :=
    stage1Err_of_shift (forge_runErr circ C h0 hj0 _ _ _)
  have hkeys : ω.keys h0 = keysOf h0 ω.αRest ω.αh0 := rfl
  have hc1 : ∀ cp ov r σ, adv1.stage1Commit cp ov r σ = σ := fun _ _ _ _ => rfl
  rw [fieldStage1_eq, stage1Of_acc1_iff adv1 (fieldRun circ C h0 adv1 inp ω) _ _ _
    (stage1Shares_valid circ C h0 adv1.mulMask _ _ _), hS, hkeys, globalKey_keysOf]
  simp only [hc1]
  rw [Finset.sum_coe_sort C (fun j => AuthShare.checkResidual (keysOf h0 ω.αRest ω.αh0) ω.r1
    (stage1Shares (fieldRun circ C h0 adv1 inp ω))
    (stage1Opened (fieldRun circ C h0 adv1 inp ω)) j)]
  simp only [sub_self, add_zero]

end Generic

/-- **Exact tightness in total variation distance.**  On the circuit `x_0 * x_1` with two
parties, `C = {0}`, `h0 = 1`, honest inputs `![0, 1]` and the forging adversary, the real
and simulated joint views are at total variation distance exactly `(2q - 1) / q^2`. -/
theorem spdz2_tvDist_tight (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    FinProb.tvDist (spdz2Real (mulCircuit F) ({0} : Finset (Fin 2)) 1 ![0, 1]
        (forgeAdv (mulCircuit F) {0} 0))
        (spdz2Sim (mulCircuit F) ({0} : Finset (Fin 2)) 1 (forgeAdv (mulCircuit F) {0} 0)
          ((mulCircuit F).eval ![0, 1])) =
      (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 := by
  set adv := forgeAdv (mulCircuit F) ({0} : Finset (Fin 2)) 0
  have hh0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hj0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := Finset.mem_singleton_self 0
  have hideal : (mulCircuit F).eval ![0, 1] = ![0] := by rw [mulCircuit_eval]; simp
  -- the real output secrets are `(0 + 1) * (1 + 0) = 1`
  have hsec : ∀ ω : FieldRand F 2 2 1 1,
      (fun l => (realO (mulCircuit F) {0} 1 adv ![0, 1] ω l).secret) = fun _ => 1 := by
    intro ω
    funext l
    fin_cases l
    unfold realO outputShares
    rw [AuthShare.secret_evalLinComb]
    have hs := fun w => run_secret_eq (mulCircuit F) {0} 1 hh0 adv.mulMask ![0, 1]
      (ω.keys 1) ω.prep w
    simp only [fieldRun] at hs ⊢
    simp only [hs]
    rw [show runErr (onlineRun (mulCircuit F) {0} 1 adv.mulMask ![0, 1] (ω.keys 1) ω.prep) =
      fun _ => (1, 0) from forge_runErr (mulCircuit F) {0} 1 hj0 _ _ _]
    show ((mulCircuit F).out 0).eval (evalErrWires (mulCircuit F) ![0, 1] fun _ => (1, 0)) = 1
    rw [mulCircuit_errWire]
    simp
  have hreal : ∀ ω : FieldRand F 2 2 1 1,
      (spdz2Real (mulCircuit F) {0} 1 ![0, 1] adv ω).output = some (fun _ => 1) ↔
        (ω.αh0 + ∑ i ∈ univ.erase 1, ω.αRest i) * ∑ k, ω.r1 k * maskInd F 1 k = 0 := by
    intro ω
    rw [spdz2Real_output_of_honest_stage2 (mulCircuit F) {0} 1 adv (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl), hsec, ← forge_acc1_iff (mulCircuit F) {0} 1 hj0 ![0, 1] ω]
    by_cases h : (fieldStage1 (mulCircuit F) {0} 1 adv ![0, 1] ω).acc1 = true
    · rw [ite_eq_left h]; exact iff_of_true rfl h
    · rw [ite_eq_right h]; exact iff_of_false (by simp) h
  have hsim : ∀ ω : FieldRand F 2 2 1 1,
      ¬ (spdz2Sim (mulCircuit F) {0} 1 adv ((mulCircuit F).eval ![0, 1]) ω).output =
        some (fun _ => 1) := by
    intro ω h
    rcases spdz2Sim_output (mulCircuit F) {0} 1 adv ((mulCircuit F).eval ![0, 1]) ω with h' | h'
    · rw [h'] at h; simp at h
    · rw [h', hideal] at h
      have := congrFun (Option.some.inj h) 0
      simp at this
  apply le_antisymm (spdz2_tvDist_le (mulCircuit F) {0} 1 adv hh0 ![0, 1])
  have hD := FinProb.abs_prob_distinguish_le_tvDist
    (fun v : SPDZ2View F 2 {0} 2 1 1 => decide (v.output = some (fun _ => 1)))
    (spdz2Real (mulCircuit F) {0} 1 ![0, 1] adv)
    (spdz2Sim (mulCircuit F) {0} 1 adv ((mulCircuit F).eval ![0, 1]))
  simp only [decide_eq_true_eq] at hD
  rw [FinProb.prob_congr hreal, prob_key_forgery 1 _ (maskInd_ne_zero (0 : Fin 1)),
    FinProb.prob_eq_zero_of hsim, sub_zero, abs_of_nonneg eps_nonneg] at hD
  exact hD

end SPDZ
