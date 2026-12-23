/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import SPDZ.FieldProtocol
public import SPDZ.RingMAC

/-!
# Pillar 3: two-stage adaptive active security of SPDℤ2k over `ZMod (2^(k+s))`

Main theorem: `SPDZ.spdz2k_pillar3`.

## Proof structure

1. Reduction modulo `2^k` (`plaintextHom`) commutes with the lifted circuit: if every
   opening error vanishes modulo `2^k`, the error-propagated output reduces to
   `circ.eval x` (`plaintextHom_outEval`).
2. The *carry embedding* `a ↦ 2^k * a` from `ZMod (2^s)` into `ZMod (2^(k+s))` is additive
   and hits every multiple of `2^k` exactly via `carryQuot` (`carryEmb_carryQuot`).
3. The **ring Feistel + carry-mask bijection** `ringFeistel : RingRand ≃ RingRand` shifts
   the Beaver-triple secrets gate by gate (as for fields) and shifts every output carry
   mask `r_l` by the exact quotient `(z_l - circ.eval x l) / 2^k`, where `z_l` is the
   error-propagated output.  Whenever all Stage-1 errors vanish modulo `2^k`, the real
   opened masked output `z_l + 2^k r'_l` equals the simulated `circ.eval x l + 2^k r_l`.
4. The bad event `spdz2kBad` (Stage 1 accepts a harmful mask error, or Stage 2 accepts an
   output whose reduction differs from the ideal output) and the pointwise coupling
   `spdz2kReal (ringFeistel ω) = spdz2kSim ω` outside it.
5. The bound `Pr[Bad] ≤ (s + 5) / (4 * 2^s)` by conditioning on everything except
   `(α_h0, χ1, χ2)`.  If some Stage-1 error is harmful, Stage 1 must be forged
   (`ring_batch_mac_soundness` over `(α_h0, χ1)`).  Otherwise, *on the event that Stage 1
   accepts*, the residual of `h0` is forced to
   `-(∑_{j ∈ C} σ̂_j + ∑_{i ∈ Cᶜ, i ≠ h0} σ_i)`, which does not depend on `α_h0`; hence the
   whole Stage-1 view, and with it every Stage-2 message of the adversary, is a function
   of `χ1` alone, and Stage 2 must be forged over `(α_h0, χ2)` — with no factor-2 loss.
-/

@[expose] public section

namespace SPDZ

open Finset

/-! ## 1. Reduction modulo `2^k` and the carry embedding -/

section Plaintext

variable {k s : ℕ}

theorem plaintextHom_liftZMod (a : ZMod (2 ^ k)) : plaintextHom k s (liftZMod k s a) = a := by
  unfold liftZMod
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem plaintextHom_two_pow_mul (c : ZMod (2 ^ (k + s))) :
    plaintextHom k s (2 ^ k * c) = 0 := by
  have h : (2 : ZMod (2 ^ k)) ^ k = 0 := by
    rw [show (2 : ZMod (2 ^ k)) ^ k = ((2 ^ k : ℕ) : ZMod (2 ^ k)) by push_cast; rfl,
      ZMod.natCast_self]
  rw [map_mul, map_pow, map_ofNat, h, zero_mul]

theorem plaintextHom_linComb {m : ℕ} (L : LinComb (ZMod (2 ^ k)) m)
    (w : Fin m → ZMod (2 ^ (k + s))) :
    plaintextHom k s ((L.map (liftZMod k s)).eval w) = L.eval (fun j => plaintextHom k s (w j)) := by
  simp only [LinComb.eval, LinComb.map, map_add, map_sum, map_mul, plaintextHom_liftZMod]

theorem carryEmb_natCast (a : ℕ) :
    (2 : ZMod (2 ^ (k + s))) ^ k * liftKey k s (a : ZMod (2 ^ s)) =
      ((2 ^ k * a : ℕ) : ZMod (2 ^ (k + s))) := by
  have h : 2 ^ k * (a % 2 ^ s) = (2 ^ k * a) % 2 ^ (k + s) := by
    rw [pow_add, Nat.mul_mod_mul_left]
  unfold liftKey
  rw [ZMod.val_natCast, ← ZMod.natCast_mod (2 ^ k * a) (2 ^ (k + s)), ← h]
  push_cast
  ring

theorem carryEmb_add (a b : ZMod (2 ^ s)) :
    (2 : ZMod (2 ^ (k + s))) ^ k * liftKey k s (a + b) =
      2 ^ k * liftKey k s a + 2 ^ k * liftKey k s b := by
  have h : a + b = ((a.val + b.val : ℕ) : ZMod (2 ^ s)) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h, carryEmb_natCast]
  unfold liftKey
  push_cast
  ring

theorem carryEmb_sub (a b : ZMod (2 ^ s)) :
    (2 : ZMod (2 ^ (k + s))) ^ k * liftKey k s (a - b) =
      2 ^ k * liftKey k s a - 2 ^ k * liftKey k s b := by
  have h := carryEmb_add (k := k) (a - b) b
  rw [sub_add_cancel] at h
  linear_combination -h

/-- The exact carry quotient `D / 2^k ∈ ZMod (2^s)` of a multiple `D` of `2^k`. -/
def carryQuot (k s : ℕ) (D : ZMod (2 ^ (k + s))) : ZMod (2 ^ s) :=
  ((D.val / 2 ^ k : ℕ) : ZMod (2 ^ s))

theorem carryEmb_carryQuot (D : ZMod (2 ^ (k + s))) (hD : plaintextHom k s D = 0) :
    (2 : ZMod (2 ^ (k + s))) ^ k * liftKey k s (carryQuot k s D) = D := by
  rw [plaintextHom_eq_zero_iff] at hD
  unfold carryQuot
  rw [carryEmb_natCast, Nat.mul_div_cancel' hD, ZMod.natCast_zmod_val]

variable {numIn numMul numOut : ℕ}

/-- Error-propagated evaluation of the lifted circuit reduces to the plaintext evaluation
when every opening error vanishes modulo `2^k`. -/
theorem plaintextHom_evalErrWires (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut)
    (x : Fin numIn → ZMod (2 ^ k)) (δ : Fin numMul → ZMod (2 ^ (k + s)) × ZMod (2 ^ (k + s)))
    (hδ : ∀ g, plaintextHom k s (δ g).1 = 0 ∧ plaintextHom k s (δ g).2 = 0)
    (w : Fin (numIn + numMul)) :
    plaintextHom k s (evalErrWires (liftCircuit k s circ) (fun l => liftZMod k s (x l)) δ w) =
      circ.evalWires x w := by
  unfold evalErrWires ArithCircuit.evalWires
  refine wires_rel (fun l => liftZMod k s (x l)) (errStep (liftCircuit k s circ) δ) x
    (fun g w => (circ.left g).eval w * (circ.right g).eval w)
    (fun _ a b => plaintextHom k s a = b) (fun l => plaintextHom_liftZMod _) ?_ w
  intro g ih
  have hw : (fun j => plaintextHom k s (wiresUpTo (fun l => liftZMod k s (x l))
      (errStep (liftCircuit k s circ) δ) g.val g.isLt.le j)) =
      wiresUpTo x (fun g w => (circ.left g).eval w * (circ.right g).eval w) g.val g.isLt.le :=
    funext ih
  simp only [errStep, map_mul, map_add, (hδ g).1, (hδ g).2, add_zero]
  show plaintextHom k s (((circ.left g).map (liftZMod k s)).eval _) *
    plaintextHom k s (((circ.right g).map (liftZMod k s)).eval _) = _
  rw [plaintextHom_linComb, plaintextHom_linComb, hw]

theorem plaintextHom_outEval (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut)
    (x : Fin numIn → ZMod (2 ^ k)) (δ : Fin numMul → ZMod (2 ^ (k + s)) × ZMod (2 ^ (k + s)))
    (hδ : ∀ g, plaintextHom k s (δ g).1 = 0 ∧ plaintextHom k s (δ g).2 = 0) (l : Fin numOut) :
    plaintextHom k s (((liftCircuit k s circ).out l).eval
      (evalErrWires (liftCircuit k s circ) (fun l => liftZMod k s (x l)) δ)) = circ.eval x l := by
  show plaintextHom k s (((circ.out l).map (liftZMod k s)).eval _) = _
  rw [plaintextHom_linComb]
  unfold ArithCircuit.eval
  congr 1
  funext w
  exact plaintextHom_evalErrWires circ x δ hδ w

end Plaintext

/-! ## 2. Generic helpers -/

section Helpers

variable {R : Type*} [CommRing R] {n numIn numMul numOut : ℕ}

theorem shareAgree_add {h0 : Fin n} {x x' y y' : AuthShare R n} (hx : ShareAgree h0 x x')
    (hy : ShareAgree h0 y y') : ShareAgree h0 (AuthShare.add x y) (AuthShare.add x' y') :=
  ⟨fun i hi => by simp [AuthShare.add, hx.val i hi, hy.val i hi],
   fun i hi => by simp [AuthShare.add, hx.mac i hi, hy.mac i hi]⟩

theorem run_secret_eq_gen (circ : ArithCircuit R numIn numMul numOut) (C : Finset (Fin n))
    (h0 : Fin n) (hh0 : h0 ∉ C) (mulMask : MulMaskStrategy R n C numIn numMul)
    (inp : Fin numIn → R) (αs : Fin n → R) (p : Prep R n numIn numMul) (w : Fin (numIn + numMul)) :
    (onlineRun circ C h0 mulMask inp αs p w).1.secret =
      evalErrWires circ inp (runErr (onlineRun circ C h0 mulMask inp αs p)) w :=
  (run_coupling circ C h0 mulMask hh0 (inp1 := inp) (inp2 := inp) (αs1 := αs) (αs2 := αs)
    (prep1 := p) (prep2 := p) (fun _ _ => rfl) (PrepAgree.refl p) (fun _ => by simp)
    (fun _ => by simp) w).2.1

/-- Shift the triple secrets of the dealer randomness (any commutative ring). -/
def shiftPrepR (p : Prep R n numIn numMul) (sa sb : Fin numMul → R) : Prep R n numIn numMul :=
  { p with a := fun g => p.a g + sa g, b := fun g => p.b g + sb g }

theorem sum_compl_erase_h0 {C : Finset (Fin n)} {h0 : Fin n} (hh0 : h0 ∉ C) (σ : Fin n → R) :
    ∑ i ∈ Cᶜ, σ i = σ h0 + ∑ i ∈ Cᶜ.erase h0, σ i :=
  (Finset.add_sum_erase _ _ (Finset.mem_compl.2 hh0)).symm

end Helpers

/-! ## 3. The SPDℤ2k Stage-1 view -/

section Stage1

variable {k s n numIn numMul numOut : ℕ}

/-- Stage-1 residuals with lifted weights `χ1`. -/
def ringσ1 (αs : Fin n → ZMod (2 ^ (k + s))) (χ1 : Fin (2 * numMul) → ZMod (2 ^ s))
    (run : Fin (numIn + numMul) → AuthShare (ZMod (2 ^ (k + s))) n ×
      GateRec (ZMod (2 ^ (k + s))) n) (i : Fin n) : ZMod (2 ^ (k + s)) :=
  AuthShare.checkResidual αs (fun m => liftKey k s (χ1 m)) (stage1Shares run) (stage1Opened run) i

/-- The Stage-1 view of SPDℤ2k as a function of the run, the corrupt data, the keys and
the weights. -/
def ringStage1Of {circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut} {C : Finset (Fin n)}
    (adv : AdaptiveSPDZ2kAdversary k s n C circ)
    (run : Fin (numIn + numMul) → AuthShare (ZMod (2 ^ (k + s))) n ×
      GateRec (ZMod (2 ^ (k + s))) n)
    (cd : C → RingCorrupt k s numIn numMul numOut) (αs : Fin n → ZMod (2 ^ (k + s)))
    (χ1 : Fin (2 * numMul) → ZMod (2 ^ s)) : RingStage1View k s n numMul :=
  ⟨onlineView run, χ1, fun i => ringσ1 αs χ1 run i,
    decide (∑ j : C, adv.stage1Commit cd (onlineView run) χ1 (fun j => ringσ1 αs χ1 run j) j +
      ∑ i ∈ Cᶜ, ringσ1 αs χ1 run i = 0)⟩

theorem ringStage1_eq (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut)
    (C : Finset (Fin n)) (h0 : Fin n) (adv : AdaptiveSPDZ2kAdversary k s n C circ)
    (inp : Fin numIn → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    ringStage1 circ C h0 adv inp ω =
      ringStage1Of adv (ringRun circ C h0 adv inp ω) (ringCorrupt C h0 inp ω) (ω.keys h0) ω.χ1 :=
  rfl

theorem ringRun_eq (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut)
    (C : Finset (Fin n)) (h0 : Fin n) (adv : AdaptiveSPDZ2kAdversary k s n C circ)
    (inp : Fin numIn → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    ringRun circ C h0 adv inp ω =
      onlineRun (liftCircuit k s circ) C h0 (adv.onlineMask (ringCorrupt C h0 inp ω))
        (fun l => liftZMod k s (inp l)) (ω.keys h0) ω.prep :=
  rfl

theorem ringStage1Of_acc1_iff {circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut}
    {C : Finset (Fin n)} (adv : AdaptiveSPDZ2kAdversary k s n C circ)
    (run : Fin (numIn + numMul) → AuthShare (ZMod (2 ^ (k + s))) n ×
      GateRec (ZMod (2 ^ (k + s))) n)
    (cd : C → RingCorrupt k s numIn numMul numOut) (αs : Fin n → ZMod (2 ^ (k + s)))
    (χ1 : Fin (2 * numMul) → ZMod (2 ^ s))
    (hv : ∀ m, (stage1Shares run m).Valid (globalKey αs)) :
    (ringStage1Of adv run cd αs χ1).acc1 = true ↔
      globalKey αs * ∑ m, liftKey k s (χ1 m) * stage1Err run m +
        (∑ j ∈ C, ringσ1 αs χ1 run j -
          ∑ j : C, adv.stage1Commit cd (onlineView run) χ1 (fun j => ringσ1 αs χ1 run j) j) = 0 := by
  unfold ringStage1Of
  simp only [decide_eq_true_eq]
  rw [sum_compl_eq]
  unfold ringσ1
  rw [AuthShare.sum_checkResidual αs _ _ _ hv]
  unfold stage1Err
  constructor <;> intro h <;> linear_combination -h

theorem ringStage1Of_congr {circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut}
    {C : Finset (Fin n)} {h0 : Fin n} (adv : AdaptiveSPDZ2kAdversary k s n C circ)
    {run1 run2 : Fin (numIn + numMul) → AuthShare (ZMod (2 ^ (k + s))) n ×
      GateRec (ZMod (2 ^ (k + s))) n}
    (hc : ∀ w, Couple h0 (run1 w) (run2 w)) (cd : C → RingCorrupt k s numIn numMul numOut)
    {αs : Fin n → ZMod (2 ^ (k + s))}
    (hv1 : ∀ m, (stage1Shares run1 m).Valid (globalKey αs))
    (hv2 : ∀ m, (stage1Shares run2 m).Valid (globalKey αs)) (χ1 : Fin (2 * numMul) → ZMod (2 ^ s)) :
    ringStage1Of adv run1 cd αs χ1 = ringStage1Of adv run2 cd αs χ1 := by
  have hσ : ∀ i, ringσ1 αs χ1 run1 i = ringσ1 αs χ1 run2 i := by
    intro i
    unfold ringσ1
    rw [stage1Opened_eq_of_couple hc]
    exact checkResidual_eq_all (stage1Shares_agree_of_couple hc)
      (stage1Shares_secret_of_couple hc) hv1 hv2 _ _ i
  unfold ringStage1Of
  simp only [hσ, onlineView_eq_of_couple hc]

/-- Corrupt data depend only on coordinates of parties `≠ h0`. -/
theorem ringCorrupt_eq {C : Finset (Fin n)} {h0 : Fin n} (hh0 : h0 ∉ C)
    (inp inp' : Fin numIn → ZMod (2 ^ k)) (ω ω' : RingRand k s n numIn numMul numOut)
    (hα : ∀ i, i ≠ h0 → ω.keys h0 i = ω'.keys h0 i) (hp : PrepAgree ω.prep ω'.prep)
    (hV : ω.carryV = ω'.carryV) (hM : ω.carryM = ω'.carryM) :
    ringCorrupt C h0 inp ω = ringCorrupt C h0 inp' ω' := by
  funext j
  have hj : (j : Fin n) ≠ h0 := ne_h0_of_mem hh0 j.2
  have hpp := congrFun (corruptPrep_eq (C := C) hh0 hα (fun l => liftZMod k s (inp l))
    (fun l => liftZMod k s (inp' l)) hp) j
  unfold ringCorrupt
  simp only [corruptPrep] at hpp
  rw [hpp]
  congr 1
  · funext l
    simp only [carryShares, dealAuth, dealShare_of_ne _ _ hj, hV]
  · funext l
    simp only [carryShares, dealAuth, dealShare_of_ne _ _ hj, hM]

end Stage1

/-! ## 4. The ring Feistel + carry-mask bijection and the coupling -/

section RingProtocol

variable {k s n numIn numMul numOut : ℕ} (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut)
  (C : Finset (Fin n)) (h0 : Fin n) (adv : AdaptiveSPDZ2kAdversary k s n C circ)

/-- Opening errors of the simulated run (dummy inputs `0`). -/
def simErrR (ω : RingRand k s n numIn numMul numOut) :
    Fin numMul → ZMod (2 ^ (k + s)) × ZMod (2 ^ (k + s)) :=
  runErr (ringRun circ C h0 adv (fun _ => 0) ω)

/-- Opening errors of the real run on inputs `x`. -/
def realErrR (x : Fin numIn → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    Fin numMul → ZMod (2 ^ (k + s)) × ZMod (2 ^ (k + s)) :=
  runErr (ringRun circ C h0 adv x ω)

/-- Error-propagated output `l` of the lifted circuit on inputs `x`. -/
def zOut (x : Fin numIn → ZMod (2 ^ k)) (δ : Fin numMul → ZMod (2 ^ (k + s)) × ZMod (2 ^ (k + s)))
    (l : Fin numOut) : ZMod (2 ^ (k + s)) :=
  ((liftCircuit k s circ).out l).eval
    (evalErrWires (liftCircuit k s circ) (fun l => liftZMod k s (x l)) δ)

/-- The carry shift: exact quotient `(z_l - circ.eval x l) / 2^k`. -/
def carryShift (x : Fin numIn → ZMod (2 ^ k))
    (δ : Fin numMul → ZMod (2 ^ (k + s)) × ZMod (2 ^ (k + s))) (l : Fin numOut) : ZMod (2 ^ s) :=
  carryQuot k s (zOut circ x δ l - liftZMod k s (circ.eval x l))

/-- Triple shift of gate `g` for the errors `δ`. -/
def ringShiftA (x : Fin numIn → ZMod (2 ^ k))
    (δ : Fin numMul → ZMod (2 ^ (k + s)) × ZMod (2 ^ (k + s))) (g : Fin numMul) :
    ZMod (2 ^ (k + s)) :=
  evalErrL (liftCircuit k s circ) (fun l => liftZMod k s (x l)) δ g -
    evalErrL (liftCircuit k s circ) (fun _ => liftZMod k s 0) δ g

def ringShiftB (x : Fin numIn → ZMod (2 ^ k))
    (δ : Fin numMul → ZMod (2 ^ (k + s)) × ZMod (2 ^ (k + s))) (g : Fin numMul) :
    ZMod (2 ^ (k + s)) :=
  evalErrR (liftCircuit k s circ) (fun l => liftZMod k s (x l)) δ g -
    evalErrR (liftCircuit k s circ) (fun _ => liftZMod k s 0) δ g

/-- Forward map: Feistel shift of the triples and carry-mask shift `r_l ↦ r_l - q_l`. -/
def ringFwd (x : Fin numIn → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    RingRand k s n numIn numMul numOut :=
  { ω with
    prep := shiftPrepR ω.prep (ringShiftA circ x (simErrR circ C h0 adv ω))
      (ringShiftB circ x (simErrR circ C h0 adv ω))
    carry := fun l => ω.carry l - carryShift circ x (simErrR circ C h0 adv ω) l }

/-- Backward map, defined by the same recursion on the real run. -/
def ringBwd (x : Fin numIn → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    RingRand k s n numIn numMul numOut :=
  { ω with
    prep := shiftPrepR ω.prep (fun g => -ringShiftA circ x (realErrR circ C h0 adv x ω) g)
      (fun g => -ringShiftB circ x (realErrR circ C h0 adv x ω) g)
    carry := fun l => ω.carry l + carryShift circ x (realErrR circ C h0 adv x ω) l }

theorem ringFwd_keys (x : Fin numIn → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    (ringFwd circ C h0 adv x ω).keys h0 = ω.keys h0 := rfl

theorem ringFwd_χ2 (x : Fin numIn → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    (ringFwd circ C h0 adv x ω).χ2 = ω.χ2 := rfl

theorem ring_fwd_coupling (hh0 : h0 ∉ C) (x : Fin numIn → ZMod (2 ^ k))
    (ω : RingRand k s n numIn numMul numOut) (w : Fin (numIn + numMul)) :
    Couple h0 (ringRun circ C h0 adv x (ringFwd circ C h0 adv x ω) w)
        (ringRun circ C h0 adv (fun _ => 0) ω w) ∧
      (ringRun circ C h0 adv x (ringFwd circ C h0 adv x ω) w).1.secret =
        evalErrWires (liftCircuit k s circ) (fun l => liftZMod k s (x l))
          (simErrR circ C h0 adv ω) w ∧
      (ringRun circ C h0 adv (fun _ => 0) ω w).1.secret =
        evalErrWires (liftCircuit k s circ) (fun _ => liftZMod k s 0) (simErrR circ C h0 adv ω) w := by
  have hcd : ringCorrupt C h0 x (ringFwd circ C h0 adv x ω) = ringCorrupt C h0 (fun _ => 0) ω :=
    ringCorrupt_eq hh0 _ _ _ _ (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  rw [ringRun_eq circ C h0 adv x, hcd]
  exact run_coupling (liftCircuit k s circ) C h0
    (adv.onlineMask (ringCorrupt C h0 (fun _ => 0) ω)) hh0
    (inp1 := fun l => liftZMod k s (x l)) (inp2 := fun _ => liftZMod k s 0)
    (αs1 := ω.keys h0) (αs2 := ω.keys h0) (prep1 := (ringFwd circ C h0 adv x ω).prep)
    (prep2 := ω.prep) (fun _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (fun _ => rfl) w

theorem ring_bwd_coupling (hh0 : h0 ∉ C) (x : Fin numIn → ZMod (2 ^ k))
    (ω : RingRand k s n numIn numMul numOut) (w : Fin (numIn + numMul)) :
    Couple h0 (ringRun circ C h0 adv (fun _ => 0) (ringBwd circ C h0 adv x ω) w)
        (ringRun circ C h0 adv x ω w) := by
  have hcd : ringCorrupt C h0 (fun _ => 0) (ringBwd circ C h0 adv x ω) = ringCorrupt C h0 x ω :=
    ringCorrupt_eq hh0 _ _ _ _ (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  rw [ringRun_eq circ C h0 adv (fun _ => 0), hcd]
  exact (run_coupling (liftCircuit k s circ) C h0 (adv.onlineMask (ringCorrupt C h0 x ω)) hh0
    (inp1 := fun _ => liftZMod k s 0) (inp2 := fun l => liftZMod k s (x l))
    (αs1 := ω.keys h0) (αs2 := ω.keys h0) (prep1 := (ringBwd circ C h0 adv x ω).prep)
    (prep2 := ω.prep) (fun _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun g => by
      show ω.prep.a g + -ringShiftA circ x (realErrR circ C h0 adv x ω) g = _
      unfold ringShiftA realErrR ringRun; ring)
    (fun g => by
      show ω.prep.b g + -ringShiftB circ x (realErrR circ C h0 adv x ω) g = _
      unfold ringShiftB realErrR ringRun; ring) w).1

theorem realErrR_fwd (hh0 : h0 ∉ C) (x : Fin numIn → ZMod (2 ^ k))
    (ω : RingRand k s n numIn numMul numOut) :
    realErrR circ C h0 adv x (ringFwd circ C h0 adv x ω) = simErrR circ C h0 adv ω :=
  runErr_eq_of_couple fun w => (ring_fwd_coupling circ C h0 adv hh0 x ω w).1

theorem simErrR_bwd (hh0 : h0 ∉ C) (x : Fin numIn → ZMod (2 ^ k))
    (ω : RingRand k s n numIn numMul numOut) :
    simErrR circ C h0 adv (ringBwd circ C h0 adv x ω) = realErrR circ C h0 adv x ω :=
  runErr_eq_of_couple fun w => ring_bwd_coupling circ C h0 adv hh0 x ω w

/-- The **ring Feistel + carry-mask bijection** of the SPDℤ2k randomness space. -/
def ringFeistel (hh0 : h0 ∉ C) (x : Fin numIn → ZMod (2 ^ k)) :
    RingRand k s n numIn numMul numOut ≃ RingRand k s n numIn numMul numOut where
  toFun := ringFwd circ C h0 adv x
  invFun := ringBwd circ C h0 adv x
  left_inv ω := by
    have h := realErrR_fwd circ C h0 adv hh0 x ω
    unfold ringBwd
    rw [h]
    rcases ω with ⟨⟨inV, inM, a, b, aV, aM, bV, bM, cV, cM⟩, cr, crV, crM, αR, αh, χ1, χ2⟩
    simp only [ringFwd, shiftPrepR, add_neg_cancel_right, sub_add_cancel]
  right_inv ω := by
    have h := simErrR_bwd circ C h0 adv hh0 x ω
    unfold ringFwd
    rw [h]
    rcases ω with ⟨⟨inV, inM, a, b, aV, aM, bV, bM, cV, cM⟩, cr, crV, crM, αR, αh, χ1, χ2⟩
    simp only [ringBwd, shiftPrepR, neg_add_cancel_right, add_sub_cancel_right]

/-! ### Real and simulated views -/

/-- Real carry-masked output sharings `[z_l + 2^k r_l]`. -/
def realYR (x : Fin numIn → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    Fin numOut → AuthShare (ZMod (2 ^ (k + s))) n := fun l =>
  AuthShare.add (outputShares (liftCircuit k s circ) h0 (ω.keys h0) (ringRun circ C h0 adv x ω) l)
    (carryShares h0 ω l)

def realShR (x : Fin numIn → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    Fin numOut → Fin n → ZMod (2 ^ (k + s)) :=
  fun l i => (realYR circ C h0 adv x ω l).val i

def realσ2R (x : Fin numIn → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    (Fin numOut → ZMod (2 ^ (k + s))) → Fin n → ZMod (2 ^ (k + s)) :=
  fun y i => AuthShare.checkResidual (ω.keys h0) (fun l => liftKey k s (ω.χ2 l))
    (realYR circ C h0 adv x ω) y i

theorem spdz2kReal_eq (x : Fin numIn → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    spdz2kReal circ C h0 x adv ω =
      ⟨ringCorrupt C h0 x ω, ringStage1 circ C h0 adv x ω,
        (ringStage2 adv (ringCorrupt C h0 x ω) (ringStage1 circ C h0 adv x ω) ω.χ2
          (realShR circ C h0 adv x ω) (realσ2R circ C h0 adv x ω)
          (fun y l => plaintextHom k s (y l))).1,
        (ringStage2 adv (ringCorrupt C h0 x ω) (ringStage1 circ C h0 adv x ω) ω.χ2
          (realShR circ C h0 adv x ω) (realσ2R circ C h0 adv x ω)
          (fun y l => plaintextHom k s (y l))).2⟩ := rfl

/-- Simulated carry-masked output sharings (dummy inputs). -/
def simYR (ω : RingRand k s n numIn numMul numOut) :
    Fin numOut → AuthShare (ZMod (2 ^ (k + s))) n := fun l =>
  AuthShare.add (outputShares (liftCircuit k s circ) h0 (ω.keys h0)
    (ringRun circ C h0 adv (fun _ => 0) ω) l) (carryShares h0 ω l)

/-- The programmed opening target `idealOut l + 2^k r_l`. -/
def targetR (idealOut : Fin numOut → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut)
    (l : Fin numOut) : ZMod (2 ^ (k + s)) :=
  liftZMod k s (idealOut l) + 2 ^ k * liftKey k s (ω.carry l)

def simShR (idealOut : Fin numOut → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    Fin numOut → Fin n → ZMod (2 ^ (k + s)) := fun l i =>
  if i = h0 then targetR idealOut ω l - ∑ i' ∈ univ.erase h0, (simYR circ C h0 adv ω l).val i'
  else (simYR circ C h0 adv ω l).val i

def simσ2R (idealOut : Fin numOut → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    (Fin numOut → ZMod (2 ^ (k + s))) → Fin n → ZMod (2 ^ (k + s)) := fun y i =>
  if i = h0 then
    globalKey (ω.keys h0) * ∑ l, liftKey k s (ω.χ2 l) * (targetR idealOut ω l - y l) -
      ∑ i' ∈ univ.erase h0, AuthShare.checkResidual (ω.keys h0) (fun l => liftKey k s (ω.χ2 l))
        (simYR circ C h0 adv ω) y i'
  else AuthShare.checkResidual (ω.keys h0) (fun l => liftKey k s (ω.χ2 l)) (simYR circ C h0 adv ω) y i

theorem spdz2kSim_eq (idealOut : Fin numOut → ZMod (2 ^ k))
    (ω : RingRand k s n numIn numMul numOut) :
    spdz2kSim circ C h0 adv idealOut ω =
      ⟨ringCorrupt C h0 (fun _ => 0) ω, ringStage1 circ C h0 adv (fun _ => 0) ω,
        (ringStage2 adv (ringCorrupt C h0 (fun _ => 0) ω) (ringStage1 circ C h0 adv (fun _ => 0) ω)
          ω.χ2 (simShR circ C h0 adv idealOut ω) (simσ2R circ C h0 adv idealOut ω)
          (fun _ => idealOut)).1,
        (ringStage2 adv (ringCorrupt C h0 (fun _ => 0) ω) (ringStage1 circ C h0 adv (fun _ => 0) ω)
          ω.χ2 (simShR circ C h0 adv idealOut ω) (simσ2R circ C h0 adv idealOut ω)
          (fun _ => idealOut)).2⟩ := rfl

/-- Opened carry-masked outputs in the simulation. -/
def simOpenR (idealOut : Fin numOut → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    Fin numOut → ZMod (2 ^ (k + s)) := fun l =>
  ∑ j : C, adv.stage2OutShift (ringCorrupt C h0 (fun _ => 0) ω)
      (ringStage1 circ C h0 adv (fun _ => 0) ω) (simShR circ C h0 adv idealOut ω) j l +
    ∑ i ∈ Cᶜ, simShR circ C h0 adv idealOut ω l i

/-- Stage-2 acceptance in the simulation. -/
def simAcc2R (idealOut : Fin numOut → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    Prop :=
  ∑ j : C, adv.stage2Commit (ringCorrupt C h0 (fun _ => 0) ω)
      (ringStage1 circ C h0 adv (fun _ => 0) ω) (simShR circ C h0 adv idealOut ω) ω.χ2
      (fun j => simσ2R circ C h0 adv idealOut ω (simOpenR circ C h0 adv idealOut ω) j) j +
    ∑ i ∈ Cᶜ, simσ2R circ C h0 adv idealOut ω (simOpenR circ C h0 adv idealOut ω) i = 0

/-- The **bad event** of SPDℤ2k: Stage 1 accepts although some opened mask carries a
harmful error (nonzero modulo `2^k`), or Stage 2 accepts an opened output whose reduction
modulo `2^k` differs from the ideal output. -/
def spdz2kBad (idealOut : Fin numOut → ZMod (2 ^ k)) (ω : RingRand k s n numIn numMul numOut) :
    Prop :=
  (ringStage1 circ C h0 adv (fun _ => 0) ω).acc1 = true ∧
    ((∃ g, plaintextHom k s (simErrR circ C h0 adv ω g).1 ≠ 0 ∨
        plaintextHom k s (simErrR circ C h0 adv ω g).2 ≠ 0) ∨
      (simAcc2R circ C h0 adv idealOut ω ∧
        (fun l => plaintextHom k s (simOpenR circ C h0 adv idealOut ω l)) ≠ idealOut))

instance (idealOut : Fin numOut → ZMod (2 ^ k)) :
    DecidablePred (spdz2kBad circ C h0 adv idealOut) := by
  intro ω; unfold spdz2kBad simAcc2R; infer_instance

theorem ringStage2_not_acc1 {cd : C → RingCorrupt k s numIn numMul numOut}
    {st1 : RingStage1View k s n numMul} (h : st1.acc1 = false) (χ2 : Fin numOut → ZMod (2 ^ s))
    (sh : Fin numOut → Fin n → ZMod (2 ^ (k + s)))
    (σ2of : (Fin numOut → ZMod (2 ^ (k + s))) → Fin n → ZMod (2 ^ (k + s)))
    (outOf : (Fin numOut → ZMod (2 ^ (k + s))) → Fin numOut → ZMod (2 ^ k)) :
    ringStage2 adv cd st1 χ2 sh σ2of outOf = (none, none) := by
  unfold ringStage2; simp [h]

theorem ringStage2_out_congr (cd : C → RingCorrupt k s numIn numMul numOut)
    (st1 : RingStage1View k s n numMul) (χ2 : Fin numOut → ZMod (2 ^ s))
    (sh : Fin numOut → Fin n → ZMod (2 ^ (k + s)))
    (σ2of : (Fin numOut → ZMod (2 ^ (k + s))) → Fin n → ZMod (2 ^ (k + s)))
    (outOf1 outOf2 : (Fin numOut → ZMod (2 ^ (k + s))) → Fin numOut → ZMod (2 ^ k))
    (h : st1.acc1 = true →
      (∑ j : C, adv.stage2Commit cd st1 sh χ2
          (fun j => σ2of (fun l => ∑ j : C, adv.stage2OutShift cd st1 sh j l +
            ∑ i ∈ Cᶜ, sh l i) j) j +
        ∑ i ∈ Cᶜ, σ2of (fun l => ∑ j : C, adv.stage2OutShift cd st1 sh j l +
          ∑ i ∈ Cᶜ, sh l i) i = 0) →
      outOf1 (fun l => ∑ j : C, adv.stage2OutShift cd st1 sh j l + ∑ i ∈ Cᶜ, sh l i) =
        outOf2 (fun l => ∑ j : C, adv.stage2OutShift cd st1 sh j l + ∑ i ∈ Cᶜ, sh l i)) :
    ringStage2 adv cd st1 χ2 sh σ2of outOf1 = ringStage2 adv cd st1 χ2 sh σ2of outOf2 := by
  unfold ringStage2
  by_cases h1 : st1.acc1 = true
  · simp only [h1, ite_true]
    by_cases h2 : ∑ j : C, adv.stage2Commit cd st1 sh χ2
          (fun j => σ2of (fun l => ∑ j : C, adv.stage2OutShift cd st1 sh j l +
            ∑ i ∈ Cᶜ, sh l i) j) j +
        ∑ i ∈ Cᶜ, σ2of (fun l => ∑ j : C, adv.stage2OutShift cd st1 sh j l +
          ∑ i ∈ Cᶜ, sh l i) i = 0
    · simp only [h2, decide_true, ite_true, h h1 h2]
    · simp only [h2, decide_false]
      rfl
  · simp [h1]

/-- **Pointwise coupling outside `spdz2kBad`.** -/
theorem spdz2k_coupling (hh0 : h0 ∉ C) (x : Fin numIn → ZMod (2 ^ k))
    (ω : RingRand k s n numIn numMul numOut)
    (hbad : ¬ spdz2kBad circ C h0 adv (circ.eval x) ω) :
    spdz2kReal circ C h0 x adv (ringFeistel circ C h0 adv hh0 x ω) =
      spdz2kSim circ C h0 adv (circ.eval x) ω := by
  have hc := fun w => ring_fwd_coupling circ C h0 adv hh0 x ω w
  set ω' := ringFwd circ C h0 adv x ω with hω'
  have hcd : ringCorrupt C h0 x ω' = ringCorrupt C h0 (fun _ => 0) ω :=
    ringCorrupt_eq hh0 _ _ _ _ (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  have hst1 : ringStage1 circ C h0 adv x ω' = ringStage1 circ C h0 adv (fun _ => 0) ω := by
    rw [ringStage1_eq, ringStage1_eq, hcd]
    exact ringStage1Of_congr adv (fun w => (hc w).1) _
      (stage1Shares_valid (liftCircuit k s circ) C h0 (adv.onlineMask _) _ (ω.keys h0) _)
      (stage1Shares_valid (liftCircuit k s circ) C h0 (adv.onlineMask _) _ (ω.keys h0) _) ω.χ1
  show spdz2kReal circ C h0 x adv ω' = _
  rw [spdz2kReal_eq, spdz2kSim_eq, hcd, hst1]
  by_cases hacc : (ringStage1 circ C h0 adv (fun _ => 0) ω).acc1 = true
  · have herr : ∀ g, plaintextHom k s (simErrR circ C h0 adv ω g).1 = 0 ∧
        plaintextHom k s (simErrR circ C h0 adv ω g).2 = 0 := by
      intro g
      by_contra h
      apply hbad
      refine ⟨hacc, Or.inl ⟨g, ?_⟩⟩
      by_contra h'
      push Not at h'
      exact h h'
    have hOagree : ∀ l, ShareAgree h0
        (outputShares (liftCircuit k s circ) h0 (ω'.keys h0) (ringRun circ C h0 adv x ω') l)
        (outputShares (liftCircuit k s circ) h0 (ω.keys h0)
          (ringRun circ C h0 adv (fun _ => 0) ω) l) := fun l =>
      shareAgree_evalLinComb _ (fun _ _ => rfl) _ fun w => (hc w).1.1
    have hOsec : ∀ l, (outputShares (liftCircuit k s circ) h0 (ω'.keys h0)
        (ringRun circ C h0 adv x ω') l).secret = zOut circ x (simErrR circ C h0 adv ω) l := by
      intro l
      unfold outputShares
      rw [AuthShare.secret_evalLinComb]
      simp only [fun w => (hc w).2.1]
      rfl
    have hD : ∀ l, plaintextHom k s (zOut circ x (simErrR circ C h0 adv ω) l -
        liftZMod k s (circ.eval x l)) = 0 := by
      intro l
      rw [map_sub, plaintextHom_liftZMod, zOut, plaintextHom_outEval circ x _ herr, sub_self]
    have hYagree : ∀ l, ShareAgree h0 (realYR circ C h0 adv x ω' l) (simYR circ C h0 adv ω l) :=
      fun l => shareAgree_add (hOagree l) (shareAgree_dealAuth _ _ _ _ _ _ _)
    have hYsec : ∀ l, (realYR circ C h0 adv x ω' l).secret = targetR (circ.eval x) ω l := by
      intro l
      unfold realYR targetR
      rw [AuthShare.secret_add, hOsec, carryShares, secret_dealAuth]
      show zOut circ x (simErrR circ C h0 adv ω) l +
        2 ^ k * liftKey k s (ω.carry l - carryShift circ x (simErrR circ C h0 adv ω) l) = _
      rw [carryEmb_sub, carryShift, carryEmb_carryQuot _ (hD l)]
      ring
    have hYvalid : ∀ l, (realYR circ C h0 adv x ω' l).Valid (globalKey (ω.keys h0)) := fun l =>
      AuthShare.valid_add (outputShares_valid (liftCircuit k s circ) C h0 (adv.onlineMask _) _ _ _ l)
        (valid_dealAuth _ _ _ _ _)
    have hsh : realShR circ C h0 adv x ω' = simShR circ C h0 adv (circ.eval x) ω := by
      funext l i
      unfold realShR simShR
      by_cases hi : i = h0
      · subst hi
        rw [ite_eq_left rfl, ← hYsec l, AuthShare.secret,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [Finset.sum_congr rfl fun j hj => (hYagree l).val j (Finset.ne_of_mem_erase hj)]
        ring
      · rw [ite_eq_right hi]; exact (hYagree l).val i hi
    have hσ : realσ2R circ C h0 adv x ω' = simσ2R circ C h0 adv (circ.eval x) ω := by
      funext y i
      unfold realσ2R simσ2R
      by_cases hi : i = h0
      · subst hi
        rw [ite_eq_left rfl, ringFwd_keys, ringFwd_χ2,
          AuthShare.checkResidual_h0_eq _ _ _ _ hYvalid]
        simp only [hYsec]
        rw [Finset.sum_congr rfl fun j hj => checkResidual_eq_of_agree hYagree _ y
          (Finset.ne_of_mem_erase hj) rfl]
        have : ∀ l, liftKey k s (ω.χ2 l) * (y l - targetR (circ.eval x) ω l) =
            -(liftKey k s (ω.χ2 l) * (targetR (circ.eval x) ω l - y l)) := fun l => by ring
        simp only [this, Finset.sum_neg_distrib]
        ring
      · rw [ite_eq_right hi, ringFwd_χ2]; exact checkResidual_eq_of_agree hYagree _ y hi rfl
    show (⟨_, _, _, _⟩ : SPDZ2kView k s n C numIn numMul numOut) = ⟨_, _, _, _⟩
    rw [ringFwd_χ2, hsh, hσ, ringStage2_out_congr circ C adv _ _ _ _ _
      (fun y l => plaintextHom k s (y l)) (fun _ => circ.eval x)]
    intro _ h2
    by_contra hne
    exact hbad ⟨hacc, Or.inr ⟨h2, hne⟩⟩
  · have hf : (ringStage1 circ C h0 adv (fun _ => 0) ω).acc1 = false := by simpa using hacc
    rw [ringStage2_not_acc1 circ C adv hf, ringStage2_not_acc1 circ C adv hf]

/-! ### Honest completeness -/

/-- Exact honest completeness: with honest behaviour of the corrupt parties, the honest
parties output `circ.eval x` for every random tape. -/
theorem spdz2k_honest_output (hh0 : h0 ∉ C) (x : Fin numIn → ZMod (2 ^ k))
    (ω : RingRand k s n numIn numMul numOut) :
    (spdz2kReal circ C h0 x (AdaptiveSPDZ2kAdversary.honest k s n C circ) ω).output =
      some (circ.eval x) := by
  set adv0 := AdaptiveSPDZ2kAdversary.honest k s n C circ
  have hc1 : ∀ cd ov χ σ, adv0.stage1Commit cd ov χ σ = σ := fun _ _ _ _ => rfl
  have hos : ∀ cd st (sh : Fin numOut → Fin n → ZMod (2 ^ (k + s))) j l,
      adv0.stage2OutShift cd st sh j l = sh l j := fun _ _ _ _ _ => rfl
  have hc2 : ∀ cd st sh χ σ, adv0.stage2Commit cd st sh χ σ = σ := fun _ _ _ _ _ => rfl
  have herr : realErrR circ C h0 adv0 x ω = 0 :=
    runErr_of_honest (liftCircuit k s circ) C h0 (adv0.onlineMask (ringCorrupt C h0 x ω))
      (fun _ _ _ _ => rfl) _ _ _
  have herr' : ∀ g, plaintextHom k s (realErrR circ C h0 adv0 x ω g).1 = 0 ∧
      plaintextHom k s (realErrR circ C h0 adv0 x ω g).2 = 0 := by
    intro g; rw [herr]; simp
  have hOsec : ∀ l, (outputShares (liftCircuit k s circ) h0 (ω.keys h0)
      (ringRun circ C h0 adv0 x ω) l).secret = zOut circ x (realErrR circ C h0 adv0 x ω) l := by
    intro l
    unfold outputShares
    rw [AuthShare.secret_evalLinComb]
    simp only [ringRun, run_secret_eq_gen (liftCircuit k s circ) C h0 hh0]
    rfl
  have hYsec : ∀ l, plaintextHom k s (realYR circ C h0 adv0 x ω l).secret = circ.eval x l := by
    intro l
    unfold realYR
    rw [AuthShare.secret_add, hOsec, carryShares, secret_dealAuth, map_add,
      plaintextHom_two_pow_mul, add_zero, zOut, plaintextHom_outEval circ x _ herr']
  have hacc1 : (ringStage1 circ C h0 adv0 x ω).acc1 = true := by
    rw [ringStage1_eq, ringStage1Of_acc1_iff adv0 (ringRun circ C h0 adv0 x ω) _ _ _
      (stage1Shares_valid (liftCircuit k s circ) C h0 (adv0.onlineMask _) _ (ω.keys h0) ω.prep)]
    have h1 : stage1Err (ringRun circ C h0 adv0 x ω) = 0 := stage1Err_eq_zero herr
    rw [h1]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hc1]
    rw [Finset.sum_coe_sort C (fun j => ringσ1 (ω.keys h0) ω.χ1 (ringRun circ C h0 adv0 x ω) j)]
    ring
  have hy : (fun l => ∑ j : C, adv0.stage2OutShift (ringCorrupt C h0 x ω)
      (ringStage1 circ C h0 adv0 x ω) (realShR circ C h0 adv0 x ω) j l +
      ∑ i ∈ Cᶜ, realShR circ C h0 adv0 x ω l i) =
        fun l => (realYR circ C h0 adv0 x ω l).secret := by
    funext l
    simp only [hos]
    rw [Finset.sum_coe_sort C (fun j => realShR circ C h0 adv0 x ω l j), Finset.sum_add_sum_compl]
    rfl
  rw [spdz2kReal_eq]
  show (ringStage2 adv0 _ _ _ _ _ _).2 = _
  unfold ringStage2
  rw [ite_eq_left hacc1]
  simp only [hy]
  rw [ite_eq_left]
  · simp only [Option.some.injEq]
    funext l
    have := congrFun hy l
    rw [this]
    exact hYsec l
  rw [decide_eq_true_eq]
  simp only [hc2]
  rw [Finset.sum_coe_sort C (fun j => realσ2R circ C h0 adv0 x ω
    (fun l => (realYR circ C h0 adv0 x ω l).secret) j), Finset.sum_add_sum_compl]
  unfold realσ2R
  rw [AuthShare.sum_checkResidual (ω.keys h0) _ (realYR circ C h0 adv0 x ω) _
    (fun l => AuthShare.valid_add
      (outputShares_valid (liftCircuit k s circ) C h0 (adv0.onlineMask _) _ _ _ l)
      (valid_dealAuth _ _ _ _ _))]
  simp

/-! ### The probability of the bad event -/

section Bound

/-- Batch soundness with keys and weights embedded by `liftKey`. -/
theorem ring_batch_lift {m : ℕ} (hk : 1 ≤ k) (A : ZMod (2 ^ (k + s)))
    (err : Fin m → ZMod (2 ^ (k + s))) (herr : ∃ j, plaintextHom k s (err j) ≠ 0)
    (f : (Fin m → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    FinProb.prob (fun p : ZMod (2 ^ s) × (Fin m → ZMod (2 ^ s)) =>
        (liftKey k s p.1 + A) * (∑ j, liftKey k s (p.2 j) * err j) + f p.2 = 0) ≤
      (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) := by
  have h := ring_batch_mac_soundness hk A err herr f
  simp only [← liftKey_eq_cast] at h
  exact h

theorem ring_eps_nonneg : (0 : ℚ) ≤ (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) := by positivity

/-- Splitting of the SPDℤ2k randomness into "rest" and the key coordinates
`(α_h0, χ1, χ2)`. -/
def ringRandEquiv :
    ((Prep (ZMod (2 ^ (k + s))) n numIn numMul × (Fin numOut → ZMod (2 ^ s)) ×
      (Fin numOut → Fin n → ZMod (2 ^ (k + s))) × (Fin numOut → Fin n → ZMod (2 ^ (k + s)))) ×
      (Fin n → ZMod (2 ^ s))) ×
    (ZMod (2 ^ s) × (Fin (2 * numMul) → ZMod (2 ^ s)) × (Fin numOut → ZMod (2 ^ s))) ≃
      RingRand k s n numIn numMul numOut where
  toFun q := ⟨q.1.1.1, q.1.1.2.1, q.1.1.2.2.1, q.1.1.2.2.2, q.1.2, q.2.1, q.2.2.1, q.2.2.2⟩
  invFun ω := (((ω.prep, ω.carry, ω.carryV, ω.carryM), ω.αRest), (ω.αh0, ω.χ1, ω.χ2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- MAC key shares with `α_h0 = a`, lifted to the share ring. -/
def ringKeysOf (αR : Fin n → ZMod (2 ^ s)) (a : ZMod (2 ^ s)) : Fin n → ZMod (2 ^ (k + s)) :=
  fun i => liftKey k s (if i = h0 then a else αR i)

theorem globalKey_ringKeysOf (αR : Fin n → ZMod (2 ^ s)) (a : ZMod (2 ^ s)) :
    globalKey (ringKeysOf (k := k) h0 αR a) =
      liftKey k s a + ∑ i ∈ univ.erase h0, liftKey k s (αR i) := by
  unfold globalKey ringKeysOf
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h0), ite_eq_left rfl]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.ne_of_mem_erase hi)]

/-- Conditional bound: for every fixed value of all coordinates except `(α_h0, χ1, χ2)`,
the bad event has probability at most `(s + 5) / (4 * 2^s)`. -/
theorem ring_bad_section_bound (hk : 1 ≤ k) (hh0 : h0 ∉ C) (idealOut : Fin numOut → ZMod (2 ^ k))
    (rest : (Prep (ZMod (2 ^ (k + s))) n numIn numMul × (Fin numOut → ZMod (2 ^ s)) ×
      (Fin numOut → Fin n → ZMod (2 ^ (k + s))) × (Fin numOut → Fin n → ZMod (2 ^ (k + s)))) ×
      (Fin n → ZMod (2 ^ s))) :
    FinProb.prob (fun q : ZMod (2 ^ s) × (Fin (2 * numMul) → ZMod (2 ^ s)) ×
        (Fin numOut → ZMod (2 ^ s)) =>
        spdz2kBad circ C h0 adv idealOut (ringRandEquiv (rest, q))) ≤
      (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) := by
  obtain ⟨⟨p, cr, crV, crM⟩, αR⟩ := rest
  let ωq : ZMod (2 ^ s) × (Fin (2 * numMul) → ZMod (2 ^ s)) × (Fin numOut → ZMod (2 ^ s)) →
      RingRand k s n numIn numMul numOut := fun q => ringRandEquiv (((p, cr, crV, crM), αR), q)
  set A := ∑ i ∈ univ.erase h0, liftKey k s (αR i)
  have hα : ∀ a, ∀ i, i ≠ h0 → ringKeysOf (k := k) h0 αR a i = ringKeysOf h0 αR 0 i := by
    intro a i hi; simp [ringKeysOf, hi]
  let ω0 := ωq (0, 0, 0)
  let cd0 := ringCorrupt C h0 (fun _ => 0) ω0
  have hcd : ∀ q, ringCorrupt C h0 (fun _ => 0) (ωq q) = cd0 := fun q =>
    ringCorrupt_eq hh0 _ _ _ _ (hα q.1) (PrepAgree.refl p) rfl rfl
  let run : ZMod (2 ^ s) → Fin (numIn + numMul) →
      AuthShare (ZMod (2 ^ (k + s))) n × GateRec (ZMod (2 ^ (k + s))) n := fun a =>
    onlineRun (liftCircuit k s circ) C h0 (adv.onlineMask cd0) (fun _ => liftZMod k s 0)
      (ringKeysOf h0 αR a) p
  have hcpl : ∀ a w, Couple h0 (run a w) (run 0 w) := fun a w =>
    (run_coupling (liftCircuit k s circ) C h0 (adv.onlineMask cd0) hh0
      (inp1 := fun _ => liftZMod k s 0)
      (inp2 := fun _ => liftZMod k s 0) (αs1 := ringKeysOf h0 αR a)
      (αs2 := ringKeysOf h0 αR 0) (prep1 := p) (prep2 := p) (hα a)
      (PrepAgree.refl p) (fun _ => by simp) (fun _ => by simp) w).1
  have hrun : ∀ q, ringRun circ C h0 adv (fun _ => 0) (ωq q) = run q.1 := fun q => by
    rw [ringRun_eq, hcd q]; rfl
  have hv : ∀ a m, (stage1Shares (run a) m).Valid (globalKey (ringKeysOf (k := k) h0 αR a)) :=
    fun a => stage1Shares_valid (liftCircuit k s circ) C h0 (adv.onlineMask cd0) _ _ p
  have hst1 : ∀ q, ringStage1 circ C h0 adv (fun _ => 0) (ωq q) =
      ringStage1Of adv (run q.1) cd0 (ringKeysOf h0 αR q.1) q.2.1 := fun q => by
    rw [ringStage1_eq, hrun q, hcd q]; rfl
  have hδq : ∀ q, simErrR circ C h0 adv (ωq q) = runErr (run 0) := fun q => by
    rw [simErrR, hrun q]; exact runErr_eq_of_couple (hcpl q.1)
  let σ0 : (Fin (2 * numMul) → ZMod (2 ^ s)) → Fin n → ZMod (2 ^ (k + s)) := fun χ1 i =>
    ringσ1 (ringKeysOf h0 αR 0) χ1 (run 0) i
  have hσne : ∀ a χ1 i, i ≠ h0 → ringσ1 (ringKeysOf h0 αR a) χ1 (run a) i = σ0 χ1 i := by
    intro a χ1 i hi
    unfold ringσ1
    rw [stage1Opened_eq_of_couple (hcpl a)]
    exact checkResidual_eq_of_agree (stage1Shares_agree_of_couple (hcpl a)) _ _ hi (hα a i hi)
  have hfunC : ∀ a χ1, (fun j : C => ringσ1 (ringKeysOf h0 αR a) χ1 (run a) j) =
      fun j : C => σ0 χ1 j := fun a χ1 => funext fun (j : C) => hσne a χ1 j (ne_h0_of_mem hh0 j.2)
  by_cases hδ : ∃ g, plaintextHom k s (runErr (run 0) g).1 ≠ 0 ∨
      plaintextHom k s (runErr (run 0) g).2 ≠ 0
  · -- a harmful Stage-1 error: Stage 1 has to be forged over `(α_h0, χ1)`
    have hm : ∃ m, plaintextHom k s (stage1Err (run 0) m) ≠ 0 := by
      obtain ⟨g, hg⟩ := hδ
      rcases hg with hg | hg
      · refine ⟨finProdFinEquiv (0, g), ?_⟩
        simpa [stage1Err_eq, maskIdx] using hg
      · refine ⟨finProdFinEquiv (1, g), ?_⟩
        simpa [stage1Err_eq, maskIdx] using hg
    let f : (Fin (2 * numMul) → ZMod (2 ^ s)) → ZMod (2 ^ (k + s)) := fun χ1 =>
      ∑ j ∈ C, σ0 χ1 j - ∑ j : C, adv.stage1Commit cd0 (onlineView (run 0)) χ1
        (fun j => σ0 χ1 j) j
    have hacc : ∀ q, spdz2kBad circ C h0 adv idealOut (ωq q) →
        (liftKey k s q.1 + A) * ∑ m, liftKey k s (q.2.1 m) * stage1Err (run 0) m + f q.2.1 = 0 := by
      rintro ⟨a, χ1, χ2⟩ ⟨hacc1, -⟩
      rw [hst1, ringStage1Of_acc1_iff adv _ _ _ _ (hv a), globalKey_ringKeysOf,
        stage1Err_eq_of_couple (hcpl a), onlineView_eq_of_couple (hcpl a), hfunC,
        Finset.sum_congr rfl fun j hj => hσne a χ1 j (ne_h0_of_mem hh0 hj)] at hacc1
      exact hacc1
    calc FinProb.prob (fun q : ZMod (2 ^ s) × (Fin (2 * numMul) → ZMod (2 ^ s)) ×
          (Fin numOut → ZMod (2 ^ s)) => spdz2kBad circ C h0 adv idealOut (ωq q))
        ≤ FinProb.prob (fun q : ZMod (2 ^ s) × (Fin (2 * numMul) → ZMod (2 ^ s)) ×
          (Fin numOut → ZMod (2 ^ s)) =>
          (liftKey k s q.1 + A) * ∑ m, liftKey k s (q.2.1 m) * stage1Err (run 0) m + f q.2.1 = 0) :=
          FinProb.prob_mono hacc
      _ = FinProb.prob (fun q : (ZMod (2 ^ s) × (Fin (2 * numMul) → ZMod (2 ^ s))) ×
          (Fin numOut → ZMod (2 ^ s)) =>
          (liftKey k s q.1.1 + A) * ∑ m, liftKey k s (q.1.2 m) * stage1Err (run 0) m +
            f q.1.2 = 0) :=
          (FinProb.prob_congr_equiv (Equiv.prodAssoc _ _ _) _).symm
      _ = FinProb.prob (fun q : ZMod (2 ^ s) × (Fin (2 * numMul) → ZMod (2 ^ s)) =>
          (liftKey k s q.1 + A) * ∑ m, liftKey k s (q.2 m) * stage1Err (run 0) m + f q.2 = 0) :=
          FinProb.prob_fst (fun q : ZMod (2 ^ s) × (Fin (2 * numMul) → ZMod (2 ^ s)) =>
            (liftKey k s q.1 + A) * ∑ m, liftKey k s (q.2 m) * stage1Err (run 0) m + f q.2 = 0)
      _ ≤ _ := ring_batch_lift hk A _ hm f
  · -- all Stage-1 errors vanish modulo `2^k`: Stage 2 has to be forged over `(α_h0, χ2)`
    push Not at hδ
    -- the forced Stage-1 view on the accepting event
    let σHat0 : (Fin (2 * numMul) → ZMod (2 ^ s)) → C → ZMod (2 ^ (k + s)) := fun χ1 j =>
      adv.stage1Commit cd0 (onlineView (run 0)) χ1 (fun j => σ0 χ1 j) j
    let Sstar : (Fin (2 * numMul) → ZMod (2 ^ s)) → RingStage1View k s n numMul := fun χ1 =>
      ⟨onlineView (run 0), χ1, fun i => if i = h0 then
          -(∑ j : C, σHat0 χ1 j + ∑ i' ∈ Cᶜ.erase h0, σ0 χ1 i') else σ0 χ1 i, true⟩
    have hS : ∀ q, (ringStage1 circ C h0 adv (fun _ => 0) (ωq q)).acc1 = true →
        ringStage1 circ C h0 adv (fun _ => 0) (ωq q) = Sstar q.2.1 := by
      rintro ⟨a, χ1, χ2⟩ hacc
      rw [hst1] at hacc ⊢
      unfold ringStage1Of at hacc ⊢
      have hacc0 := hacc
      simp only [decide_eq_true_eq] at hacc
      rw [hfunC, onlineView_eq_of_couple (hcpl a), sum_compl_erase_h0 hh0,
        Finset.sum_congr rfl fun i hi => hσne a χ1 i (Finset.ne_of_mem_erase hi)] at hacc
      simp only [Sstar]
      rw [RingStage1View.mk.injEq]
      refine ⟨onlineView_eq_of_couple (hcpl a), rfl, funext fun i => ?_, hacc0⟩
      by_cases hi : i = h0
      · subst hi
        rw [ite_eq_left rfl]
        linear_combination hacc
      · rw [ite_eq_right hi]
        exact hσne a χ1 i hi
    -- Stage-2 quantities on the accepting event
    have hYag : ∀ q l, ShareAgree h0 (simYR circ C h0 adv (ωq q) l) (simYR circ C h0 adv ω0 l) :=
      fun q l => shareAgree_add
        (shareAgree_evalLinComb _ (hα q.1) _ fun w => by
          rw [hrun q, hrun (0, 0, 0)]; exact (hcpl q.1 w).1)
        (shareAgree_dealAuth _ _ _ _ _ _ _)
    let sh0 := simShR circ C h0 adv idealOut ω0
    have hsh : ∀ q, simShR circ C h0 adv idealOut (ωq q) = sh0 := by
      intro q
      funext l i
      show (if i = h0 then targetR idealOut (ωq q) l -
          ∑ i' ∈ univ.erase h0, (simYR circ C h0 adv (ωq q) l).val i'
        else (simYR circ C h0 adv (ωq q) l).val i) =
        (if i = h0 then targetR idealOut ω0 l -
          ∑ i' ∈ univ.erase h0, (simYR circ C h0 adv ω0 l).val i'
        else (simYR circ C h0 adv ω0 l).val i)
      split_ifs with hi
      · congr 1
        exact Finset.sum_congr rfl fun j hj => (hYag q l).val j (Finset.ne_of_mem_erase hj)
      · exact (hYag q l).val i hi
    let Ystar : (Fin (2 * numMul) → ZMod (2 ^ s)) → Fin numOut → ZMod (2 ^ (k + s)) :=
      fun χ1 l => ∑ j : C, adv.stage2OutShift cd0 (Sstar χ1) sh0 j l + ∑ i ∈ Cᶜ, sh0 l i
    have hY : ∀ q, (ringStage1 circ C h0 adv (fun _ => 0) (ωq q)).acc1 = true →
        simOpenR circ C h0 adv idealOut (ωq q) = Ystar q.2.1 := by
      intro q hacc
      unfold simOpenR
      rw [hsh q, hS q hacc, hcd q]
    let tgt : Fin numOut → ZMod (2 ^ (k + s)) := targetR idealOut ω0
    let σ20 : (Fin (2 * numMul) → ZMod (2 ^ s)) → (Fin numOut → ZMod (2 ^ s)) → Fin n →
        ZMod (2 ^ (k + s)) := fun χ1 χ2 i =>
      AuthShare.checkResidual (ringKeysOf h0 αR 0) (fun l => liftKey k s (χ2 l))
        (simYR circ C h0 adv ω0) (Ystar χ1) i
    let G : (Fin (2 * numMul) → ZMod (2 ^ s)) → (Fin numOut → ZMod (2 ^ s)) →
        ZMod (2 ^ (k + s)) := fun χ1 χ2 =>
      ∑ j : C, adv.stage2Commit cd0 (Sstar χ1) sh0 χ2 (fun j => σ20 χ1 χ2 j) j -
        ∑ j ∈ C, σ20 χ1 χ2 j
    have hacc2 : ∀ q, (ringStage1 circ C h0 adv (fun _ => 0) (ωq q)).acc1 = true →
        simAcc2R circ C h0 adv idealOut (ωq q) →
          (liftKey k s q.1 + A) * ∑ l, liftKey k s (q.2.2 l) * (tgt l - Ystar q.2.1 l) +
            G q.2.1 q.2.2 = 0 := by
      rintro ⟨a, χ1, χ2⟩ hacc hk2
      have hσne2 : ∀ i, i ≠ h0 → simσ2R circ C h0 adv idealOut (ωq (a, χ1, χ2)) (Ystar χ1) i =
          σ20 χ1 χ2 i := by
        intro i hi
        show (if i = h0 then _ else AuthShare.checkResidual (ringKeysOf h0 αR a)
          (fun l => liftKey k s (χ2 l)) (simYR circ C h0 adv (ωq (a, χ1, χ2))) (Ystar χ1) i) = _
        rw [ite_eq_right hi]
        exact checkResidual_eq_of_agree (hYag (a, χ1, χ2)) _ _ hi (hα a i hi)
      have hσh0 : simσ2R circ C h0 adv idealOut (ωq (a, χ1, χ2)) (Ystar χ1) h0 =
          (liftKey k s a + A) * ∑ l, liftKey k s (χ2 l) * (tgt l - Ystar χ1 l) -
            ∑ i' ∈ univ.erase h0, σ20 χ1 χ2 i' := by
        show (if h0 = h0 then globalKey (ringKeysOf h0 αR a) *
            ∑ l, liftKey k s (χ2 l) * (targetR idealOut (ωq (a, χ1, χ2)) l - Ystar χ1 l) -
          ∑ i' ∈ univ.erase h0, AuthShare.checkResidual (ringKeysOf h0 αR a)
            (fun l => liftKey k s (χ2 l)) (simYR circ C h0 adv (ωq (a, χ1, χ2))) (Ystar χ1) i'
          else _) = _
        rw [ite_eq_left rfl, globalKey_ringKeysOf]
        congr 1
        exact Finset.sum_congr rfl fun j hj =>
          checkResidual_eq_of_agree (hYag (a, χ1, χ2)) _ _ (Finset.ne_of_mem_erase hj)
            (hα a j (Finset.ne_of_mem_erase hj))
      unfold simAcc2R at hk2
      rw [hY _ hacc, hsh, hS _ hacc, hcd] at hk2
      have hfun : (fun j : C => simσ2R circ C h0 adv idealOut (ωq (a, χ1, χ2)) (Ystar χ1) j) =
          fun j : C => σ20 χ1 χ2 j :=
        funext fun (j : C) => hσne2 j (ne_h0_of_mem hh0 j.2)
      rw [hfun, sum_compl_eq_h0 (h0 := h0), hσh0,
        Finset.sum_congr rfl fun j hj => hσne2 j (Finset.ne_of_mem_erase hj),
        Finset.sum_congr rfl fun j hj => hσne2 j (ne_h0_of_mem hh0 hj)] at hk2
      dsimp only [ωq, ringRandEquiv, Equiv.coe_fn_mk] at hk2
      simp only [G]
      linear_combination hk2
    have hnotS1 : ∀ q, ¬ ((∃ g, plaintextHom k s (simErrR circ C h0 adv (ωq q) g).1 ≠ 0 ∨
        plaintextHom k s (simErrR circ C h0 adv (ωq q) g).2 ≠ 0)) := by
      intro q ⟨g, hg⟩
      rw [hδq q] at hg
      rcases hg with hg | hg
      · exact hg (hδ g).1
      · exact hg (hδ g).2
    have htgt : ∀ l, plaintextHom k s (tgt l) = idealOut l := by
      intro l
      show plaintextHom k s (liftZMod k s (idealOut l) + 2 ^ k * liftKey k s (cr l)) = _
      rw [map_add, plaintextHom_liftZMod, plaintextHom_two_pow_mul, add_zero]
    -- regroup the coordinates as `χ1 × (α_h0 × χ2)`
    let e : (Fin (2 * numMul) → ZMod (2 ^ s)) × (ZMod (2 ^ s) × (Fin numOut → ZMod (2 ^ s))) ≃
        ZMod (2 ^ s) × (Fin (2 * numMul) → ZMod (2 ^ s)) × (Fin numOut → ZMod (2 ^ s)) :=
      { toFun := fun q => (q.2.1, q.1, q.2.2), invFun := fun q => (q.2.1, (q.1, q.2.2)),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    show FinProb.prob (fun q => spdz2kBad circ C h0 adv idealOut (ωq q)) ≤ _
    rw [← FinProb.prob_congr_equiv e]
    apply FinProb.prob_prod_le
    intro χ1
    by_cases hY0 : (fun l => plaintextHom k s (Ystar χ1 l)) = idealOut
    · rw [FinProb.prob_eq_zero_of]
      · exact ring_eps_nonneg
      · rintro ⟨a, χ2⟩ ⟨hacc, hb⟩
        rcases hb with hb | hb
        · exact hnotS1 (a, χ1, χ2) hb
        · exact hb.2 ((congrArg (fun y : Fin numOut → ZMod (2 ^ (k + s)) =>
            fun l => plaintextHom k s (y l)) (hY (a, χ1, χ2) hacc)).trans hY0)
    · have herr2 : ∃ l, plaintextHom k s (tgt l - Ystar χ1 l) ≠ 0 := by
        by_contra h
        push Not at h
        apply hY0
        funext l
        have := h l
        rw [map_sub, sub_eq_zero, htgt] at this
        exact this.symm
      calc FinProb.prob (fun q : ZMod (2 ^ s) × (Fin numOut → ZMod (2 ^ s)) =>
            spdz2kBad circ C h0 adv idealOut (ωq (e (χ1, q))))
          ≤ FinProb.prob (fun q : ZMod (2 ^ s) × (Fin numOut → ZMod (2 ^ s)) =>
            (liftKey k s q.1 + A) * (∑ l, liftKey k s (q.2 l) * (fun l => tgt l - Ystar χ1 l) l) +
              G χ1 q.2 = 0) := by
            apply FinProb.prob_mono
            rintro ⟨a, χ2⟩ ⟨hacc, hb⟩
            rcases hb with hb | hb
            · exact absurd hb (hnotS1 (a, χ1, χ2))
            · exact hacc2 (a, χ1, χ2) hacc hb.1
        _ ≤ _ := ring_batch_lift hk A _ herr2 (G χ1)

/-- **Bad-event bound** `Pr[spdz2kBad] ≤ (s + 5) / (4 * 2^s)`. -/
theorem spdz2k_bad_bound (hk : 1 ≤ k) (hh0 : h0 ∉ C) (idealOut : Fin numOut → ZMod (2 ^ k)) :
    FinProb.prob (spdz2kBad circ C h0 adv idealOut) ≤ (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) := by
  rw [← FinProb.prob_congr_equiv ringRandEquiv]
  exact FinProb.prob_prod_le _ _ fun q =>
    ring_bad_section_bound circ C h0 adv hk hh0 idealOut q

/-- Statistical simulation-with-abort for SPDℤ2k. -/
theorem spdz2k_tvDist_le (hk : 1 ≤ k) (hh0 : h0 ∉ C) (x : Fin numIn → ZMod (2 ^ k)) :
    FinProb.tvDist (spdz2kReal circ C h0 x adv) (spdz2kSim circ C h0 adv (circ.eval x)) ≤
      (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) := by
  rw [← FinProb.tvDist_congr_left (ringFeistel circ C h0 adv hh0 x)]
  refine (FinProb.tvDist_le_prob_ne _ _).trans ((FinProb.prob_mono ?_).trans
    (spdz2k_bad_bound circ C h0 adv hk hh0 (circ.eval x)))
  intro ω hne
  by_contra hb
  exact hne (spdz2k_coupling circ C h0 adv hh0 x ω hb)

end Bound

end RingProtocol

/-! ## 5. Pillar 3 -/

/-- **Pillar 3: two-stage adaptive active security of SPDℤ2k.**

For all `k, s ≥ 1`, any number of parties, any corrupt coalition `C` missing the honest
party `h0`, any circuit over `ZMod (2^k)`, any honest inputs `x` and any two-stage
gate-by-gate adaptive rushing active adversary `adv`:

1. (exact honest completeness) with honest corrupt parties the output is `circ.eval x`
   for every random tape, hence with probability `1`;
2. (ring Feistel + carry-mask coupling) the bijection `ringFeistel` maps the real
   execution onto the simulation pointwise outside `spdz2kBad`;
3. (bad event) `Pr[spdz2kBad] ≤ (s + 5) / (4 * 2^s)`;
4. (simulation with abort) the real and simulated joint views are at total variation
   distance at most `(s + 5) / (4 * 2^s)`, and so is every distinguisher's advantage;
5. (improvement) for `s ≥ 2` this is strictly below the `(s + 1) / 2^s` bound of Cramer
   et al.;
6. (zero divisors) the error `2^(k+s-1)`, invisible modulo `2^k`, passes a single MAC
   check with probability exactly `1 / 2`. -/
theorem spdz2k_pillar3 {k s n numIn numMul numOut : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)
    (hh0 : h0 ∉ C) (x : Fin numIn → ZMod (2 ^ k)) (adv : AdaptiveSPDZ2kAdversary k s n C circ) :
    (∀ ω, (spdz2kReal circ C h0 x (AdaptiveSPDZ2kAdversary.honest k s n C circ) ω).output =
        some (circ.eval x)) ∧
    FinProb.prob (fun ω => (spdz2kReal circ C h0 x (AdaptiveSPDZ2kAdversary.honest k s n C circ)
        ω).output = some (circ.eval x)) = 1 ∧
    (∀ ω, ¬ spdz2kBad circ C h0 adv (circ.eval x) ω →
        spdz2kReal circ C h0 x adv (ringFeistel circ C h0 adv hh0 x ω) =
          spdz2kSim circ C h0 adv (circ.eval x) ω) ∧
    FinProb.prob (spdz2kBad circ C h0 adv (circ.eval x)) ≤ (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) ∧
    FinProb.tvDist (spdz2kReal circ C h0 x adv) (spdz2kSim circ C h0 adv (circ.eval x)) ≤
        (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) ∧
    (∀ D : SPDZ2kView k s n C numIn numMul numOut → Bool,
      |FinProb.prob (fun ω => D (spdz2kReal circ C h0 x adv ω) = true) -
          FinProb.prob (fun ω => D (spdz2kSim circ C h0 adv (circ.eval x) ω) = true)| ≤
        (s + 5 : ℚ) / (4 * (2 ^ s : ℚ))) ∧
    (2 ≤ s → (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) < (s + 1 : ℚ) / (2 ^ s : ℚ)) ∧
    (plaintextHom k s ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s))) = 0 ∧
      FinProb.prob (fun α : ZMod (2 ^ s) =>
        ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s))) * (α.cast : ZMod (2 ^ (k + s))) = 0) =
        1 / 2) := by
  have hcompl := fun ω => spdz2k_honest_output (s := s) circ C h0 hh0 x ω
  refine ⟨hcompl, ?_, fun ω hb => spdz2k_coupling circ C h0 adv hh0 x ω hb,
    spdz2k_bad_bound circ C h0 adv hk hh0 _, spdz2k_tvDist_le circ C h0 adv hk hh0 x,
    fun D => (FinProb.abs_prob_distinguish_le_tvDist D _ _).trans
      (spdz2k_tvDist_le circ C h0 adv hk hh0 x),
    fun h2 => spdz2k_bound_lt_cramer h2, ring_zero_divisor_counterexample hs⟩
  rw [FinProb.prob_congr (fun ω => iff_true_intro (hcompl ω))]
  exact FinProb.prob_true

end SPDZ
