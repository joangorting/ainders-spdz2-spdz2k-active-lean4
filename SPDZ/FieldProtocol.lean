/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import SPDZ.FinProb
public import SPDZ.AuthShare
public import SPDZ.FieldMAC

/-!
# Pillar 1: two-stage adaptive active security of SPDZ2 over finite fields

Main theorem: `SPDZ.spdz2_pillar1` (flagship form:
`SPDZ.spdz2_two_stage_adaptive_active_security` in `Solution.lean`).

## Proof structure

1. Generic induction principles for the topological wire evaluation `wiresUpTo`.
2. The *coupling lemma* `run_coupling`: two online runs whose dealer randomness agrees on
   all coordinates of parties `≠ h0`, whose MAC keys agree off `h0`, and whose triple
   secrets differ by the *Feistel shift* (difference of error-propagated wire values),
   produce identical transcripts, identical shares for all parties `≠ h0` and identical
   errors.  The wire secrets are the error-propagated evaluations of the circuit.
3. The Feistel bijection `feistel : FieldRand ≃ FieldRand`.
4. The bad event `spdz2Bad` (Stage 1 accepts a wrong mask, or Stage 2 accepts a wrong
   output) and the pointwise coupling `spdz2Real (feistel ω) = spdz2Sim ω` outside it.
5. The bound `Pr[Bad] ≤ (2q - 1)/q^2` by conditioning on everything except
   `(α_h0, r1, r2)`, using the zero-leakage identity of `h0`'s Stage-1 residual.
-/

@[expose] public section

namespace SPDZ

open Finset

/-! ## 1. Topological wire evaluation -/

section Wires

variable {X : Type*} {numIn numMul : ℕ} (init : Fin numIn → X)
  (step : (g : Fin numMul) → (Fin (numIn + g) → X) → X)

theorem wiresUpTo_succ_castSucc (m : ℕ) (h : m + 1 ≤ numMul) (w : Fin (numIn + m)) :
    wiresUpTo init step (m + 1) h (Fin.castSucc w) =
      wiresUpTo init step m (Nat.le_of_succ_le h) w := by
  simp only [wiresUpTo, Fin.snoc_castSucc]

theorem wiresUpTo_succ_last (m : ℕ) (h : m + 1 ≤ numMul) :
    wiresUpTo init step (m + 1) h (Fin.last (numIn + m)) =
      step ⟨m, h⟩ (wiresUpTo init step m (Nat.le_of_succ_le h)) := by
  simp only [wiresUpTo]
  exact Fin.snoc_last (α := fun _ => X) _ _

theorem wiresUpTo_mono : ∀ (m' : ℕ) (h' : m' ≤ numMul) (m : ℕ) (hm : m ≤ m') (w : ℕ)
    (hw : w < numIn + m),
    wiresUpTo init step m' h' ⟨w, by omega⟩ = wiresUpTo init step m (hm.trans h') ⟨w, hw⟩ := by
  intro m'
  induction m' with
  | zero =>
    intro h' m hm w hw
    obtain rfl : m = 0 := by omega
    rfl
  | succ m' ih =>
    intro h' m hm w hw
    by_cases hmm : m = m' + 1
    · subst hmm; rfl
    · have hle : m ≤ m' := by omega
      have hlt : w < numIn + m' := by omega
      have : (⟨w, by omega⟩ : Fin (numIn + (m' + 1))) = Fin.castSucc ⟨w, hlt⟩ := rfl
      rw [this, wiresUpTo_succ_castSucc]
      exact ih _ m hle w hw

theorem wires_eq_wiresUpTo (m : ℕ) (hm : m ≤ numMul) (w : ℕ) (hw : w < numIn + m) :
    wires init step ⟨w, by omega⟩ = wiresUpTo init step m hm ⟨w, hw⟩ :=
  wiresUpTo_mono init step numMul le_rfl m hm w hw

theorem wires_gate (g : Fin numMul) :
    wires init step ⟨numIn + g.val, by omega⟩ = step g (wiresUpTo init step g.val g.isLt.le) := by
  rw [wires_eq_wiresUpTo init step (g.val + 1) g.isLt (numIn + g.val) (by omega)]
  exact wiresUpTo_succ_last init step g.val g.isLt

theorem wires_input (l : Fin numIn) : wires init step ⟨l.val, by omega⟩ = init l :=
  wires_eq_wiresUpTo init step 0 (Nat.zero_le _) l.val l.isLt

/-- Simultaneous induction over two topological evaluations. -/
theorem wiresUpTo_rel {Y : Type*} (initY : Fin numIn → Y)
    (stepY : (g : Fin numMul) → (Fin (numIn + g) → Y) → Y) (Rel : ℕ → X → Y → Prop)
    (hinit : ∀ l : Fin numIn, Rel l.val (init l) (initY l))
    (hstep : ∀ g : Fin numMul,
      (∀ w : Fin (numIn + g.val), Rel w.val (wiresUpTo init step g.val g.isLt.le w)
        (wiresUpTo initY stepY g.val g.isLt.le w)) →
      Rel (numIn + g.val) (step g (wiresUpTo init step g.val g.isLt.le))
        (stepY g (wiresUpTo initY stepY g.val g.isLt.le))) :
    ∀ (m : ℕ) (h : m ≤ numMul) (w : Fin (numIn + m)),
      Rel w.val (wiresUpTo init step m h w) (wiresUpTo initY stepY m h w) := by
  intro m
  induction m with
  | zero => intro h w; exact hinit w
  | succ m ih =>
    intro h w
    refine Fin.lastCases (motive := fun w : Fin (numIn + m + 1) =>
      Rel w.val (wiresUpTo init step (m + 1) h w) (wiresUpTo initY stepY (m + 1) h w)) ?_ ?_ w
    · rw [wiresUpTo_succ_last, wiresUpTo_succ_last, Fin.val_last]
      exact hstep ⟨m, h⟩ (ih _)
    · intro w'
      rw [wiresUpTo_succ_castSucc, wiresUpTo_succ_castSucc, Fin.val_castSucc]
      exact ih _ w'

theorem wires_rel {Y : Type*} (initY : Fin numIn → Y)
    (stepY : (g : Fin numMul) → (Fin (numIn + g) → Y) → Y) (Rel : ℕ → X → Y → Prop)
    (hinit : ∀ l : Fin numIn, Rel l.val (init l) (initY l))
    (hstep : ∀ g : Fin numMul,
      (∀ w : Fin (numIn + g.val), Rel w.val (wiresUpTo init step g.val g.isLt.le w)
        (wiresUpTo initY stepY g.val g.isLt.le w)) →
      Rel (numIn + g.val) (step g (wiresUpTo init step g.val g.isLt.le))
        (stepY g (wiresUpTo initY stepY g.val g.isLt.le)))
    (w : Fin (numIn + numMul)) : Rel w.val (wires init step w) (wires initY stepY w) :=
  wiresUpTo_rel init step initY stepY Rel hinit hstep numMul le_rfl w

end Wires

/-! ## 2. Error-propagated circuit evaluation -/

section ErrEval

variable {R : Type*} [CommRing R] {numIn numMul numOut : ℕ}
  (circ : ArithCircuit R numIn numMul numOut)

/-- Gate rule of the circuit when the opened masks of gate `g` carry additive errors
`δ g`: the product becomes `(x + δd) * (y + δe)`. -/
def errStep (δ : Fin numMul → R × R) (g : Fin numMul) (w : Fin (numIn + g) → R) : R :=
  ((circ.left g).eval w + (δ g).1) * ((circ.right g).eval w + (δ g).2)

/-- Error-propagated wire values. -/
def evalErrWires (inp : Fin numIn → R) (δ : Fin numMul → R × R) : Fin (numIn + numMul) → R :=
  wires inp (errStep circ δ)

/-- Error-propagated left input of gate `g`. -/
def evalErrL (inp : Fin numIn → R) (δ : Fin numMul → R × R) (g : Fin numMul) : R :=
  (circ.left g).eval (wiresUpTo inp (errStep circ δ) g.val g.isLt.le)

/-- Error-propagated right input of gate `g`. -/
def evalErrR (inp : Fin numIn → R) (δ : Fin numMul → R × R) (g : Fin numMul) : R :=
  (circ.right g).eval (wiresUpTo inp (errStep circ δ) g.val g.isLt.le)

theorem evalErrWires_zero (inp : Fin numIn → R) :
    evalErrWires circ inp 0 = circ.evalWires inp := by
  unfold evalErrWires ArithCircuit.evalWires
  congr 1
  funext g w
  simp [errStep]

end ErrEval

/-! ## 3. Online runs -/

section Run

variable {R : Type*} [CommRing R] {n numIn numMul numOut : ℕ}
  (circ : ArithCircuit R numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)
  (mulMask : MulMaskStrategy R n C numIn numMul)

/-- Initial records of the input wires. -/
def runInit (inp : Fin numIn → R) (αs : Fin n → R) (prep : Prep R n numIn numMul) :
    Fin numIn → AuthShare R n × GateRec R n :=
  fun l => (inputShare h0 αs inp prep l, GateRec.zero)

/-- Records of the wires preceding gate `g`. -/
def runPrefix (inp : Fin numIn → R) (αs : Fin n → R) (prep : Prep R n numIn numMul)
    (g : Fin numMul) : Fin (numIn + g.val) → AuthShare R n × GateRec R n :=
  wiresUpTo (runInit h0 inp αs prep) (onlineStep circ C h0 mulMask inp αs prep) g.val g.isLt.le

/-- Opening errors of gate `g` in a run. -/
def runErr (run : Fin (numIn + numMul) → AuthShare R n × GateRec R n) (g : Fin numMul) : R × R :=
  ((gateRecs run g).dHat - (gateRecs run g).D.secret, (gateRecs run g).eHat - (gateRecs run g).E.secret)

theorem onlineRun_eq_wires (inp : Fin numIn → R) (αs : Fin n → R)
    (prep : Prep R n numIn numMul) :
    onlineRun circ C h0 mulMask inp αs prep =
      wires (runInit h0 inp αs prep) (onlineStep circ C h0 mulMask inp αs prep) := rfl

theorem onlineRun_gate (inp : Fin numIn → R) (αs : Fin n → R) (prep : Prep R n numIn numMul)
    (g : Fin numMul) :
    onlineRun circ C h0 mulMask inp αs prep (gateWire g) =
      onlineStep circ C h0 mulMask inp αs prep g (runPrefix circ C h0 mulMask inp αs prep g) :=
  wires_gate _ _ g

/-! ### Decomposition of one gate -/

section Step

variable (inp : Fin numIn → R) (αs : Fin n → R) (prep : Prep R n numIn numMul) (g : Fin numMul)
  (prev : Fin (numIn + g) → AuthShare R n × GateRec R n)

def stepD : AuthShare R n :=
  AuthShare.sub (AuthShare.evalLinComb (leadParty h0) αs (circ.left g) (fun w => (prev w).1))
    (tripleShare h0 αs prep g).a

def stepE : AuthShare R n :=
  AuthShare.sub (AuthShare.evalLinComb (leadParty h0) αs (circ.right g) (fun w => (prev w).1))
    (tripleShare h0 αs prep g).b

def stepBc : C → R × R :=
  mulMask g (corruptPrep C h0 αs inp prep)
    (maskHistory g prev (fun i => ((stepD circ h0 αs prep g prev).val i,
      (stepE circ h0 αs prep g prev).val i)))

def stepDHat : R :=
  ∑ j : C, (stepBc circ C h0 mulMask inp αs prep g prev j).1 +
    ∑ i ∈ Cᶜ, (stepD circ h0 αs prep g prev).val i

def stepEHat : R :=
  ∑ j : C, (stepBc circ C h0 mulMask inp αs prep g prev j).2 +
    ∑ i ∈ Cᶜ, (stepE circ h0 αs prep g prev).val i

theorem onlineStep_eq :
    onlineStep circ C h0 mulMask inp αs prep g prev =
      (AuthShare.beaverMul (leadParty h0) αs (tripleShare h0 αs prep g)
          (stepDHat circ C h0 mulMask inp αs prep g prev)
          (stepEHat circ C h0 mulMask inp αs prep g prev),
        ⟨stepD circ h0 αs prep g prev, stepE circ h0 αs prep g prev,
          stepDHat circ C h0 mulMask inp αs prep g prev,
          stepEHat circ C h0 mulMask inp αs prep g prev⟩) := rfl

end Step

/-! ### Validity of all MACs in a run -/

theorem tripleShare_valid (αs : Fin n → R) (prep : Prep R n numIn numMul) (g : Fin numMul) :
    (tripleShare h0 αs prep g).a.Valid (globalKey αs) ∧
      (tripleShare h0 αs prep g).b.Valid (globalKey αs) ∧
      (tripleShare h0 αs prep g).c.Valid (globalKey αs) ∧
      (tripleShare h0 αs prep g).c.secret =
        (tripleShare h0 αs prep g).a.secret * (tripleShare h0 αs prep g).b.secret := by
  refine ⟨valid_dealAuth _ _ _ _ _, valid_dealAuth _ _ _ _ _, valid_dealAuth _ _ _ _ _, ?_⟩
  simp [tripleShare]

/-- Every authenticated sharing produced in a run (wires and masks) satisfies the MAC
relation, whatever the adversary does. -/
theorem onlineRun_valid (inp : Fin numIn → R) (αs : Fin n → R) (prep : Prep R n numIn numMul)
    (w : Fin (numIn + numMul)) :
    (onlineRun circ C h0 mulMask inp αs prep w).1.Valid (globalKey αs) ∧
      (onlineRun circ C h0 mulMask inp αs prep w).2.D.Valid (globalKey αs) ∧
      (onlineRun circ C h0 mulMask inp αs prep w).2.E.Valid (globalKey αs) := by
  rw [onlineRun_eq_wires]
  refine wires_rel (runInit h0 inp αs prep) (onlineStep circ C h0 mulMask inp αs prep)
    (runInit h0 inp αs prep) (onlineStep circ C h0 mulMask inp αs prep)
    (fun _ x _ => x.1.Valid (globalKey αs) ∧ x.2.D.Valid (globalKey αs) ∧
      x.2.E.Valid (globalKey αs)) ?_ ?_ w
  · intro l
    refine ⟨valid_dealAuth _ _ _ _ _, ?_, ?_⟩ <;>
      simp [runInit, GateRec.zero, AuthShare.Valid, AuthShare.secret]
  · intro g ih
    obtain ⟨ha, hb, hc, -⟩ := tripleShare_valid h0 αs prep g
    have hL := AuthShare.valid_evalLinComb (leadParty h0) αs (circ.left g)
      (fun w => (wiresUpTo (runInit h0 inp αs prep)
        (onlineStep circ C h0 mulMask inp αs prep) g.val g.isLt.le w).1) (fun w => (ih w).1)
    have hR := AuthShare.valid_evalLinComb (leadParty h0) αs (circ.right g)
      (fun w => (wiresUpTo (runInit h0 inp αs prep)
        (onlineStep circ C h0 mulMask inp αs prep) g.val g.isLt.le w).1) (fun w => (ih w).1)
    rw [onlineStep_eq]
    exact ⟨AuthShare.beaverMul_valid _ _ _ _ _ ha hb hc, AuthShare.valid_sub hL ha,
      AuthShare.valid_sub hR hb⟩

theorem gateRecs_valid (inp : Fin numIn → R) (αs : Fin n → R) (prep : Prep R n numIn numMul)
    (g : Fin numMul) :
    (gateRecs (onlineRun circ C h0 mulMask inp αs prep) g).D.Valid (globalKey αs) ∧
      (gateRecs (onlineRun circ C h0 mulMask inp αs prep) g).E.Valid (globalKey αs) :=
  (onlineRun_valid circ C h0 mulMask inp αs prep (gateWire g)).2

theorem stage1Shares_valid (inp : Fin numIn → R) (αs : Fin n → R)
    (prep : Prep R n numIn numMul) (k : Fin (2 * numMul)) :
    (stage1Shares (onlineRun circ C h0 mulMask inp αs prep) k).Valid (globalKey αs) := by
  unfold stage1Shares
  split_ifs
  · exact (gateRecs_valid circ C h0 mulMask inp αs prep _).1
  · exact (gateRecs_valid circ C h0 mulMask inp αs prep _).2

theorem outputShares_valid (inp : Fin numIn → R) (αs : Fin n → R)
    (prep : Prep R n numIn numMul) (l : Fin numOut) :
    (outputShares circ h0 αs (onlineRun circ C h0 mulMask inp αs prep) l).Valid
      (globalKey αs) :=
  AuthShare.valid_evalLinComb _ _ _ _ fun w => (onlineRun_valid circ C h0 mulMask inp αs prep w).1

end Run

/-! ## 4. The coupling lemma -/

section Coupling

variable {R : Type*} [CommRing R] {n numIn numMul numOut : ℕ}

/-- Two authenticated sharings agree on all parties other than `h0`. -/
structure ShareAgree (h0 : Fin n) (x y : AuthShare R n) : Prop where
  val : ∀ i, i ≠ h0 → x.val i = y.val i
  mac : ∀ i, i ≠ h0 → x.mac i = y.mac i

/-- Coupling relation between wire records of two runs. -/
def Couple (h0 : Fin n) (x y : AuthShare R n × GateRec R n) : Prop :=
  ShareAgree h0 x.1 y.1 ∧ x.2.D.val = y.2.D.val ∧ x.2.E.val = y.2.E.val ∧
    ShareAgree h0 x.2.D y.2.D ∧ ShareAgree h0 x.2.E y.2.E ∧ x.2.dHat = y.2.dHat ∧
    x.2.eHat = y.2.eHat

/-- Dealer randomness agreeing on every coordinate except the triple secrets. -/
def PrepAgree (p q : Prep R n numIn numMul) : Prop :=
  p.inV = q.inV ∧ p.inM = q.inM ∧ p.aV = q.aV ∧ p.aM = q.aM ∧ p.bV = q.bV ∧ p.bM = q.bM ∧
    p.cV = q.cV ∧ p.cM = q.cM

omit [CommRing R] in
theorem PrepAgree.refl (p : Prep R n numIn numMul) : PrepAgree p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shareAgree_dealAuth (h0 : Fin n) (α α' s s' : R) (v m : Fin n → R) :
    ShareAgree h0 (dealAuth h0 α s v m) (dealAuth h0 α' s' v m) :=
  ⟨fun i hi => by simp [dealAuth, dealShare, hi], fun i hi => by simp [dealAuth, dealShare, hi]⟩

theorem shareAgree_sub {h0 : Fin n} {x x' y y' : AuthShare R n} (hx : ShareAgree h0 x x')
    (hy : ShareAgree h0 y y') : ShareAgree h0 (AuthShare.sub x y) (AuthShare.sub x' y') :=
  ⟨fun i hi => by simp [AuthShare.sub, hx.val i hi, hy.val i hi],
   fun i hi => by simp [AuthShare.sub, hx.mac i hi, hy.mac i hi]⟩

theorem shareAgree_evalLinComb {h0 : Fin n} {k : ℕ} (lead : Fin n) {αs αs' : Fin n → R}
    (hα : ∀ i, i ≠ h0 → αs i = αs' i) (L : LinComb R k) {S S' : Fin k → AuthShare R n}
    (hS : ∀ j, ShareAgree h0 (S j) (S' j)) :
    ShareAgree h0 (AuthShare.evalLinComb lead αs L S) (AuthShare.evalLinComb lead αs' L S') :=
  ⟨fun i hi => by simp [AuthShare.evalLinComb, fun j => (hS j).val i hi],
   fun i hi => by simp [AuthShare.evalLinComb, fun j => (hS j).mac i hi, hα i hi]⟩

theorem shareAgree_beaverMul {h0 : Fin n} (lead : Fin n) {αs αs' : Fin n → R}
    (hα : ∀ i, i ≠ h0 → αs i = αs' i) {t t' : AuthTriple R n} (ha : ShareAgree h0 t.a t'.a)
    (hb : ShareAgree h0 t.b t'.b) (hc : ShareAgree h0 t.c t'.c) (d e : R) :
    ShareAgree h0 (AuthShare.beaverMul lead αs t d e) (AuthShare.beaverMul lead αs' t' d e) :=
  ⟨fun i hi => by
    simp [AuthShare.beaverMul, AuthShare.addConst, ha.val i hi, hb.val i hi, hc.val i hi],
   fun i hi => by
    simp [AuthShare.beaverMul, AuthShare.addConst, ha.mac i hi, hb.mac i hi, hc.mac i hi,
      hα i hi]⟩

theorem val_eq_of_shareAgree {h0 : Fin n} {x y : AuthShare R n} (h : ShareAgree h0 x y)
    (hs : x.secret = y.secret) : x.val = y.val := by
  have hrest : ∑ i ∈ univ.erase h0, x.val i = ∑ i ∈ univ.erase h0, y.val i :=
    Finset.sum_congr rfl fun i hi => h.val i (Finset.ne_of_mem_erase hi)
  have h0eq : x.val h0 = y.val h0 := by
    unfold AuthShare.secret at hs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ h0), hrest] at hs
    exact add_right_cancel hs
  funext i
  by_cases hi : i = h0
  · subst hi; exact h0eq
  · exact h.val i hi

/-- Corrupt preprocessing depends only on coordinates of parties `≠ h0`. -/
theorem corruptPrep_eq {C : Finset (Fin n)} {h0 : Fin n} (hh0 : h0 ∉ C)
    {αs αs' : Fin n → R} (hα : ∀ i, i ≠ h0 → αs i = αs' i) (inp inp' : Fin numIn → R)
    {p p' : Prep R n numIn numMul} (hp : PrepAgree p p') :
    corruptPrep C h0 αs inp p = corruptPrep C h0 αs' inp' p' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
  funext j
  have hj : (j : Fin n) ≠ h0 := fun h => hh0 (h ▸ j.2)
  simp [corruptPrep, partyPrep, inputShare, tripleShare, dealAuth, dealShare, hj, h1, h2, h3,
    h4, h5, h6, h7, h8, hα _ hj]

section StepCouple

variable (circ : ArithCircuit R numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)
  (mulMask : MulMaskStrategy R n C numIn numMul)

/-- One gate preserves the coupling. -/
theorem step_couple (hh0 : h0 ∉ C) {inp1 inp2 : Fin numIn → R} {αs1 αs2 : Fin n → R}
    (hα : ∀ i, i ≠ h0 → αs1 i = αs2 i) {prep1 prep2 : Prep R n numIn numMul}
    (hprep : PrepAgree prep1 prep2) (g : Fin numMul)
    (p1 p2 : Fin (numIn + g) → AuthShare R n × GateRec R n) (hp : ∀ w, Couple h0 (p1 w) (p2 w))
    (e1 e2 : Fin (numIn + g) → R) (he1 : ∀ w, (p1 w).1.secret = e1 w)
    (he2 : ∀ w, (p2 w).1.secret = e2 w)
    (ha : prep1.a g = prep2.a g + ((circ.left g).eval e1 - (circ.left g).eval e2))
    (hb : prep1.b g = prep2.b g + ((circ.right g).eval e1 - (circ.right g).eval e2)) :
    Couple h0 (onlineStep circ C h0 mulMask inp1 αs1 prep1 g p1)
      (onlineStep circ C h0 mulMask inp2 αs2 prep2 g p2) ∧
    (onlineStep circ C h0 mulMask inp1 αs1 prep1 g p1).1.secret =
      ((circ.left g).eval e1 + ((onlineStep circ C h0 mulMask inp2 αs2 prep2 g p2).2.dHat -
          (onlineStep circ C h0 mulMask inp2 αs2 prep2 g p2).2.D.secret)) *
        ((circ.right g).eval e1 + ((onlineStep circ C h0 mulMask inp2 αs2 prep2 g p2).2.eHat -
          (onlineStep circ C h0 mulMask inp2 αs2 prep2 g p2).2.E.secret)) ∧
    (onlineStep circ C h0 mulMask inp2 αs2 prep2 g p2).1.secret =
      ((circ.left g).eval e2 + ((onlineStep circ C h0 mulMask inp2 αs2 prep2 g p2).2.dHat -
          (onlineStep circ C h0 mulMask inp2 αs2 prep2 g p2).2.D.secret)) *
        ((circ.right g).eval e2 + ((onlineStep circ C h0 mulMask inp2 αs2 prep2 g p2).2.eHat -
          (onlineStep circ C h0 mulMask inp2 αs2 prep2 g p2).2.E.secret)) := by
  obtain ⟨_, _, hpaV, hpaM, hpbV, hpbM, hpcV, hpcM⟩ := hprep
  rw [onlineStep_eq, onlineStep_eq]
  -- agreement of the triples
  have hta : ShareAgree h0 (tripleShare h0 αs1 prep1 g).a (tripleShare h0 αs2 prep2 g).a := by
    simp only [tripleShare, hpaV, hpaM]; exact shareAgree_dealAuth _ _ _ _ _ _ _
  have htb : ShareAgree h0 (tripleShare h0 αs1 prep1 g).b (tripleShare h0 αs2 prep2 g).b := by
    simp only [tripleShare, hpbV, hpbM]; exact shareAgree_dealAuth _ _ _ _ _ _ _
  have htc : ShareAgree h0 (tripleShare h0 αs1 prep1 g).c (tripleShare h0 αs2 prep2 g).c := by
    simp only [tripleShare, hpcV, hpcM]; exact shareAgree_dealAuth _ _ _ _ _ _ _
  -- the linear inputs
  have hL := shareAgree_evalLinComb (leadParty h0) hα (circ.left g) (fun w => (hp w).1)
  have hR := shareAgree_evalLinComb (leadParty h0) hα (circ.right g) (fun w => (hp w).1)
  have hLs1 : (AuthShare.evalLinComb (leadParty h0) αs1 (circ.left g) (fun w => (p1 w).1)).secret
      = (circ.left g).eval e1 := by
    rw [AuthShare.secret_evalLinComb]; congr 1; funext w; exact he1 w
  have hLs2 : (AuthShare.evalLinComb (leadParty h0) αs2 (circ.left g) (fun w => (p2 w).1)).secret
      = (circ.left g).eval e2 := by
    rw [AuthShare.secret_evalLinComb]; congr 1; funext w; exact he2 w
  have hRs1 : (AuthShare.evalLinComb (leadParty h0) αs1 (circ.right g) (fun w => (p1 w).1)).secret
      = (circ.right g).eval e1 := by
    rw [AuthShare.secret_evalLinComb]; congr 1; funext w; exact he1 w
  have hRs2 : (AuthShare.evalLinComb (leadParty h0) αs2 (circ.right g) (fun w => (p2 w).1)).secret
      = (circ.right g).eval e2 := by
    rw [AuthShare.secret_evalLinComb]; congr 1; funext w; exact he2 w
  -- the masks
  have hDag : ShareAgree h0 (stepD circ h0 αs1 prep1 g p1) (stepD circ h0 αs2 prep2 g p2) :=
    shareAgree_sub hL hta
  have hEag : ShareAgree h0 (stepE circ h0 αs1 prep1 g p1) (stepE circ h0 αs2 prep2 g p2) :=
    shareAgree_sub hR htb
  have hDs1 : (stepD circ h0 αs1 prep1 g p1).secret = (circ.left g).eval e1 - prep1.a g := by
    simp [stepD, hLs1, tripleShare]
  have hDs2 : (stepD circ h0 αs2 prep2 g p2).secret = (circ.left g).eval e2 - prep2.a g := by
    simp [stepD, hLs2, tripleShare]
  have hEs1 : (stepE circ h0 αs1 prep1 g p1).secret = (circ.right g).eval e1 - prep1.b g := by
    simp [stepE, hRs1, tripleShare]
  have hEs2 : (stepE circ h0 αs2 prep2 g p2).secret = (circ.right g).eval e2 - prep2.b g := by
    simp [stepE, hRs2, tripleShare]
  have hDs : (stepD circ h0 αs1 prep1 g p1).secret = (stepD circ h0 αs2 prep2 g p2).secret := by
    rw [hDs1, hDs2, ha]; ring
  have hEs : (stepE circ h0 αs1 prep1 g p1).secret = (stepE circ h0 αs2 prep2 g p2).secret := by
    rw [hEs1, hEs2, hb]; ring
  have hDval := val_eq_of_shareAgree hDag hDs
  have hEval := val_eq_of_shareAgree hEag hEs
  -- the adversary sees the same history
  have hhist : maskHistory g p1 (fun i => ((stepD circ h0 αs1 prep1 g p1).val i,
      (stepE circ h0 αs1 prep1 g p1).val i)) =
      maskHistory g p2 (fun i => ((stepD circ h0 αs2 prep2 g p2).val i,
        (stepE circ h0 αs2 prep2 g p2).val i)) := by
    funext g'
    unfold maskHistory
    split_ifs with h1 h2
    · funext i
      obtain ⟨_, hD, hE, _⟩ := hp ⟨numIn + g'.val, by omega⟩
      rw [hD, hE]
    · rw [hDval, hEval]
    · rfl
  have hbc : stepBc circ C h0 mulMask inp1 αs1 prep1 g p1 =
      stepBc circ C h0 mulMask inp2 αs2 prep2 g p2 := by
    unfold stepBc
    rw [corruptPrep_eq hh0 hα inp1 inp2 ⟨‹_›, ‹_›, hpaV, hpaM, hpbV, hpbM, hpcV, hpcM⟩, hhist]
  have hdHat : stepDHat circ C h0 mulMask inp1 αs1 prep1 g p1 =
      stepDHat circ C h0 mulMask inp2 αs2 prep2 g p2 := by
    unfold stepDHat; rw [hbc, hDval]
  have heHat : stepEHat circ C h0 mulMask inp1 αs1 prep1 g p1 =
      stepEHat circ C h0 mulMask inp2 αs2 prep2 g p2 := by
    unfold stepEHat; rw [hbc, hEval]
  obtain ⟨-, -, -, hc1⟩ := tripleShare_valid h0 αs1 prep1 g
  obtain ⟨-, -, -, hc2⟩ := tripleShare_valid h0 αs2 prep2 g
  refine ⟨⟨?_, hDval, hEval, hDag, hEag, hdHat, heHat⟩, ?_, ?_⟩
  · rw [hdHat, heHat]; exact shareAgree_beaverMul _ hα hta htb htc _ _
  · simp only
    rw [AuthShare.beaverMul_secret _ _ _ _ _ hc1, hdHat, heHat, ← hDs, ← hEs, hDs1, hEs1]
    simp only [tripleShare, secret_dealAuth]
    ring
  · simp only
    rw [AuthShare.beaverMul_secret _ _ _ _ _ hc2, hDs2, hEs2]
    simp only [tripleShare, secret_dealAuth]
    ring

/-- **Coupling lemma.**  Two online runs whose dealer randomness agrees off the triple
secrets, whose keys agree off `h0`, and whose triple secrets differ by the Feistel shift
computed from the errors `δ2` of the second run, are coupled on every wire; their wire
secrets are the error-propagated evaluations with the same errors `δ2`. -/
theorem run_coupling (hh0 : h0 ∉ C) {inp1 inp2 : Fin numIn → R} {αs1 αs2 : Fin n → R}
    (hα : ∀ i, i ≠ h0 → αs1 i = αs2 i) {prep1 prep2 : Prep R n numIn numMul}
    (hprep : PrepAgree prep1 prep2)
    (ha : ∀ g, prep1.a g = prep2.a g +
      (evalErrL circ inp1 (runErr (onlineRun circ C h0 mulMask inp2 αs2 prep2)) g -
        evalErrL circ inp2 (runErr (onlineRun circ C h0 mulMask inp2 αs2 prep2)) g))
    (hb : ∀ g, prep1.b g = prep2.b g +
      (evalErrR circ inp1 (runErr (onlineRun circ C h0 mulMask inp2 αs2 prep2)) g -
        evalErrR circ inp2 (runErr (onlineRun circ C h0 mulMask inp2 αs2 prep2)) g))
    (w : Fin (numIn + numMul)) :
    Couple h0 (onlineRun circ C h0 mulMask inp1 αs1 prep1 w)
        (onlineRun circ C h0 mulMask inp2 αs2 prep2 w) ∧
      (onlineRun circ C h0 mulMask inp1 αs1 prep1 w).1.secret =
        evalErrWires circ inp1 (runErr (onlineRun circ C h0 mulMask inp2 αs2 prep2)) w ∧
      (onlineRun circ C h0 mulMask inp2 αs2 prep2 w).1.secret =
        evalErrWires circ inp2 (runErr (onlineRun circ C h0 mulMask inp2 αs2 prep2)) w := by
  set δ2 := runErr (onlineRun circ C h0 mulMask inp2 αs2 prep2) with hδ2
  have key := wires_rel (runInit h0 inp1 αs1 prep1) (onlineStep circ C h0 mulMask inp1 αs1 prep1)
    (runInit h0 inp2 αs2 prep2) (onlineStep circ C h0 mulMask inp2 αs2 prep2)
    (fun w x y => Couple h0 x y ∧ ∀ hw : w < numIn + numMul,
      x.1.secret = evalErrWires circ inp1 δ2 ⟨w, hw⟩ ∧
      y.1.secret = evalErrWires circ inp2 δ2 ⟨w, hw⟩) ?_ ?_ w
  · exact ⟨key.1, key.2 w.isLt⟩
  · intro l
    obtain ⟨h1, h2, -⟩ := hprep
    refine ⟨⟨?_, rfl, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      rfl, rfl⟩, fun hw => ⟨?_, ?_⟩⟩
    · simp only [runInit, inputShare, h1, h2]; exact shareAgree_dealAuth _ _ _ _ _ _ _
    · simp only [runInit, inputShare, secret_dealAuth, evalErrWires]
      exact (wires_input _ _ l).symm
    · simp only [runInit, inputShare, secret_dealAuth, evalErrWires]
      exact (wires_input _ _ l).symm
  · intro g ih
    have hpre : ∀ (inp : Fin numIn → R) (w : Fin (numIn + g.val)),
        evalErrWires circ inp δ2 ⟨w.val, by omega⟩ =
          wiresUpTo inp (errStep circ δ2) g.val g.isLt.le w :=
      fun inp w => wires_eq_wiresUpTo _ _ g.val g.isLt.le w.val w.isLt
    have hst := step_couple circ C h0 mulMask hh0 (inp1 := inp1) (inp2 := inp2) hα hprep g _ _ (fun w => (ih w).1)
      (wiresUpTo inp1 (errStep circ δ2) g.val g.isLt.le)
      (wiresUpTo inp2 (errStep circ δ2) g.val g.isLt.le)
      (fun w => by rw [← hpre]; exact ((ih w).2 (by omega)).1)
      (fun w => by rw [← hpre]; exact ((ih w).2 (by omega)).2) (ha g) (hb g)
    refine ⟨hst.1, fun hw => ?_⟩
    have hδg : δ2 g = ((onlineStep circ C h0 mulMask inp2 αs2 prep2 g
        (wiresUpTo (runInit h0 inp2 αs2 prep2) (onlineStep circ C h0 mulMask inp2 αs2 prep2)
          g.val g.isLt.le)).2.dHat -
        (onlineStep circ C h0 mulMask inp2 αs2 prep2 g
        (wiresUpTo (runInit h0 inp2 αs2 prep2) (onlineStep circ C h0 mulMask inp2 αs2 prep2)
          g.val g.isLt.le)).2.D.secret,
        (onlineStep circ C h0 mulMask inp2 αs2 prep2 g
        (wiresUpTo (runInit h0 inp2 αs2 prep2) (onlineStep circ C h0 mulMask inp2 αs2 prep2)
          g.val g.isLt.le)).2.eHat -
        (onlineStep circ C h0 mulMask inp2 αs2 prep2 g
        (wiresUpTo (runInit h0 inp2 αs2 prep2) (onlineStep circ C h0 mulMask inp2 αs2 prep2)
          g.val g.isLt.le)).2.E.secret) := by
      rw [hδ2]; unfold runErr gateRecs
      rw [onlineRun_gate]; rfl
    have hE : ∀ inp : Fin numIn → R, evalErrWires circ inp δ2 ⟨numIn + g.val, hw⟩ =
        errStep circ δ2 g (wiresUpTo inp (errStep circ δ2) g.val g.isLt.le) :=
      fun inp => wires_gate _ _ g
    rw [hE, hE, errStep, errStep, hδg]
    exact ⟨hst.2.1, hst.2.2⟩

end StepCouple

end Coupling

/-! ## 5. Generic consequences of the coupling -/

section Consequences

variable {R : Type*} [CommRing R] {n numIn numMul numOut : ℕ}

theorem sum_compl_eq (C : Finset (Fin n)) (σ : Fin n → R) :
    ∑ i ∈ Cᶜ, σ i = ∑ i, σ i - ∑ i ∈ C, σ i := by
  rw [← Finset.sum_add_sum_compl C σ]; ring

theorem sum_compl_eq_h0 {C : Finset (Fin n)} {h0 : Fin n} (σ : Fin n → R) :
    ∑ i ∈ Cᶜ, σ i = σ h0 + ∑ i ∈ univ.erase h0, σ i - ∑ i ∈ C, σ i := by
  rw [sum_compl_eq, Finset.add_sum_erase _ _ (Finset.mem_univ h0)]

theorem ne_h0_of_mem {C : Finset (Fin n)} {h0 : Fin n} (hh0 : h0 ∉ C) {j : Fin n} (hj : j ∈ C) :
    j ≠ h0 := fun h => hh0 (h ▸ hj)

/-- Opening errors of the Stage-1 batch. -/
def stage1Err (run : Fin (numIn + numMul) → AuthShare R n × GateRec R n) (k : Fin (2 * numMul)) :
    R :=
  stage1Opened run k - (stage1Shares run k).secret

theorem stage1Err_eq (run : Fin (numIn + numMul) → AuthShare R n × GateRec R n)
    (k : Fin (2 * numMul)) :
    stage1Err run k = if (maskIdx k).1 = 0 then (runErr run (maskIdx k).2).1
      else (runErr run (maskIdx k).2).2 := by
  unfold stage1Err stage1Opened stage1Shares runErr
  split_ifs <;> rfl

theorem stage1Err_eq_zero {run : Fin (numIn + numMul) → AuthShare R n × GateRec R n}
    (h : runErr run = 0) : stage1Err run = 0 := by
  funext k
  rw [stage1Err_eq, h]
  split_ifs <;> rfl

theorem stage1Err_ne_zero {run : Fin (numIn + numMul) → AuthShare R n × GateRec R n}
    (h : runErr run ≠ 0) : stage1Err run ≠ 0 := by
  intro hz
  apply h
  funext g
  have h0' := congrFun hz (finProdFinEquiv (0, g))
  have h1' := congrFun hz (finProdFinEquiv (1, g))
  simp only [stage1Err_eq, maskIdx, Equiv.symm_apply_apply] at h0' h1'
  exact Prod.ext (by simpa using h0') (by simpa using h1')

variable {h0 : Fin n} {run1 run2 : Fin (numIn + numMul) → AuthShare R n × GateRec R n}

omit [CommRing R] in
theorem gate_couple (hc : ∀ w, Couple h0 (run1 w) (run2 w)) (g : Fin numMul) :
    (gateRecs run1 g).D.val = (gateRecs run2 g).D.val ∧
      (gateRecs run1 g).E.val = (gateRecs run2 g).E.val ∧
      ShareAgree h0 (gateRecs run1 g).D (gateRecs run2 g).D ∧
      ShareAgree h0 (gateRecs run1 g).E (gateRecs run2 g).E ∧
      (gateRecs run1 g).dHat = (gateRecs run2 g).dHat ∧
      (gateRecs run1 g).eHat = (gateRecs run2 g).eHat :=
  (hc (gateWire g)).2

omit [CommRing R] in
theorem onlineView_eq_of_couple (hc : ∀ w, Couple h0 (run1 w) (run2 w)) :
    onlineView run1 = onlineView run2 := by
  unfold onlineView
  congr 1
  · funext g i; obtain ⟨hD, hE, -⟩ := gate_couple hc g; rw [hD, hE]
  · funext g; obtain ⟨-, -, -, -, hd, he⟩ := gate_couple hc g; rw [hd, he]

theorem runErr_eq_of_couple (hc : ∀ w, Couple h0 (run1 w) (run2 w)) : runErr run1 = runErr run2 := by
  funext g
  obtain ⟨hD, hE, -, -, hd, he⟩ := gate_couple hc g
  simp only [runErr, AuthShare.secret, hD, hE, hd, he]

omit [CommRing R] in
theorem stage1Opened_eq_of_couple (hc : ∀ w, Couple h0 (run1 w) (run2 w)) :
    stage1Opened run1 = stage1Opened run2 := by
  funext k
  obtain ⟨-, -, -, -, hd, he⟩ := gate_couple hc (maskIdx k).2
  unfold stage1Opened; rw [hd, he]

omit [CommRing R] in
theorem stage1Shares_agree_of_couple (hc : ∀ w, Couple h0 (run1 w) (run2 w))
    (k : Fin (2 * numMul)) : ShareAgree h0 (stage1Shares run1 k) (stage1Shares run2 k) := by
  obtain ⟨-, -, hD, hE, -⟩ := gate_couple hc (maskIdx k).2
  unfold stage1Shares; split_ifs
  · exact hD
  · exact hE

theorem stage1Shares_secret_of_couple (hc : ∀ w, Couple h0 (run1 w) (run2 w))
    (k : Fin (2 * numMul)) : (stage1Shares run1 k).secret = (stage1Shares run2 k).secret := by
  obtain ⟨hD, hE, -⟩ := gate_couple hc (maskIdx k).2
  unfold stage1Shares AuthShare.secret; split_ifs
  · rw [hD]
  · rw [hE]

theorem stage1Err_eq_of_couple (hc : ∀ w, Couple h0 (run1 w) (run2 w)) :
    stage1Err run1 = stage1Err run2 := by
  funext k
  unfold stage1Err
  rw [stage1Opened_eq_of_couple hc, stage1Shares_secret_of_couple hc]

theorem checkResidual_eq_of_agree {m : ℕ} {αs1 αs2 : Fin n → R} {S1 S2 : Fin m → AuthShare R n}
    (hS : ∀ k, ShareAgree h0 (S1 k) (S2 k)) (r o : Fin m → R) {i : Fin n} (hi : i ≠ h0)
    (hα : αs1 i = αs2 i) : AuthShare.checkResidual αs1 r S1 o i = AuthShare.checkResidual αs2 r S2 o i := by
  simp [AuthShare.checkResidual, (hS _).mac i hi, hα]

theorem checkResidual_eq_all {m : ℕ} {αs : Fin n → R} {S1 S2 : Fin m → AuthShare R n}
    (hS : ∀ k, ShareAgree h0 (S1 k) (S2 k)) (hsec : ∀ k, (S1 k).secret = (S2 k).secret)
    (hv1 : ∀ k, (S1 k).Valid (globalKey αs)) (hv2 : ∀ k, (S2 k).Valid (globalKey αs))
    (r o : Fin m → R) (i : Fin n) :
    AuthShare.checkResidual αs r S1 o i = AuthShare.checkResidual αs r S2 o i := by
  by_cases hi : i = h0
  · subst hi
    rw [AuthShare.checkResidual_h0_eq αs r S1 o hv1, AuthShare.checkResidual_h0_eq αs r S2 o hv2]
    simp only [hsec]
    congr 1
    exact Finset.sum_congr rfl fun j hj =>
      checkResidual_eq_of_agree hS r o (Finset.ne_of_mem_erase hj) rfl
  · exact checkResidual_eq_of_agree hS r o hi rfl

/-- The Stage-1 view as a function of a run, the corrupt preprocessing, the keys and `r1`. -/
def stage1Of {C : Finset (Fin n)} {numOut : ℕ} {circ : ArithCircuit R numIn numMul numOut}
    [DecidableEq R] (adv : AdaptiveSPDZAdversary R n C circ)
    (run : Fin (numIn + numMul) → AuthShare R n × GateRec R n)
    (cp : C → PartyPrep R numIn numMul) (αs : Fin n → R) (r1 : Fin (2 * numMul) → R) :
    Stage1View R n numMul :=
  ⟨onlineView run, r1, fun i => AuthShare.checkResidual αs r1 (stage1Shares run) (stage1Opened run) i,
    decide (∑ j : C, adv.stage1Commit cp (onlineView run) r1
      (fun j => AuthShare.checkResidual αs r1 (stage1Shares run) (stage1Opened run) j) j +
      ∑ i ∈ Cᶜ, AuthShare.checkResidual αs r1 (stage1Shares run) (stage1Opened run) i = 0)⟩

/-- Characterisation of Stage-1 acceptance: the adversary passes iff
`α * ⟨r1, err⟩ + (∑_{j ∈ C} σ_j - ∑_{j ∈ C} σ̂_j) = 0`. -/
theorem stage1Of_acc1_iff {C : Finset (Fin n)} {circ : ArithCircuit R numIn numMul numOut}
    [DecidableEq R] (adv : AdaptiveSPDZAdversary R n C circ)
    (run : Fin (numIn + numMul) → AuthShare R n × GateRec R n)
    (cp : C → PartyPrep R numIn numMul) (αs : Fin n → R) (r1 : Fin (2 * numMul) → R)
    (hv : ∀ k, (stage1Shares run k).Valid (globalKey αs)) :
    (stage1Of adv run cp αs r1).acc1 = true ↔
      globalKey αs * ∑ k, r1 k * stage1Err run k +
        (∑ j ∈ C, AuthShare.checkResidual αs r1 (stage1Shares run) (stage1Opened run) j -
          ∑ j : C, adv.stage1Commit cp (onlineView run) r1
            (fun j => AuthShare.checkResidual αs r1 (stage1Shares run) (stage1Opened run) j) j)
        = 0 := by
  unfold stage1Of
  simp only [decide_eq_true_eq]
  rw [sum_compl_eq, AuthShare.sum_checkResidual αs r1 _ _ hv]
  unfold stage1Err
  constructor <;> intro h <;> linear_combination -h

theorem stage1Of_congr {C : Finset (Fin n)} {circ : ArithCircuit R numIn numMul numOut}
    [DecidableEq R] (adv : AdaptiveSPDZAdversary R n C circ)
    (hc : ∀ w, Couple h0 (run1 w) (run2 w)) (cp : C → PartyPrep R numIn numMul) {αs : Fin n → R}
    (hv1 : ∀ k, (stage1Shares run1 k).Valid (globalKey αs))
    (hv2 : ∀ k, (stage1Shares run2 k).Valid (globalKey αs)) (r1 : Fin (2 * numMul) → R) :
    stage1Of adv run1 cp αs r1 = stage1Of adv run2 cp αs r1 := by
  have hσ : ∀ i, AuthShare.checkResidual αs r1 (stage1Shares run1) (stage1Opened run1) i =
      AuthShare.checkResidual αs r1 (stage1Shares run2) (stage1Opened run2) i := by
    intro i
    rw [stage1Opened_eq_of_couple hc]
    exact checkResidual_eq_all (stage1Shares_agree_of_couple hc)
      (stage1Shares_secret_of_couple hc) hv1 hv2 r1 _ i
  unfold stage1Of
  simp only [hσ, onlineView_eq_of_couple hc]

/-- With correct openings the Stage-1 view does not depend on `α_h0`. -/
theorem stage1Of_congr_of_correct {C : Finset (Fin n)} {circ : ArithCircuit R numIn numMul numOut}
    [DecidableEq R] (adv : AdaptiveSPDZAdversary R n C circ)
    (hc : ∀ w, Couple h0 (run1 w) (run2 w)) (cp : C → PartyPrep R numIn numMul)
    {αs1 αs2 : Fin n → R} (hα : ∀ i, i ≠ h0 → αs1 i = αs2 i)
    (hv1 : ∀ k, (stage1Shares run1 k).Valid (globalKey αs1))
    (hv2 : ∀ k, (stage1Shares run2 k).Valid (globalKey αs2))
    (herr : stage1Err run2 = 0) (r1 : Fin (2 * numMul) → R) :
    stage1Of adv run1 cp αs1 r1 = stage1Of adv run2 cp αs2 r1 := by
  have herr1 : stage1Err run1 = 0 := by rw [stage1Err_eq_of_couple hc, herr]
  have hσ : ∀ i, AuthShare.checkResidual αs1 r1 (stage1Shares run1) (stage1Opened run1) i =
      AuthShare.checkResidual αs2 r1 (stage1Shares run2) (stage1Opened run2) i := by
    have hne : ∀ i, i ≠ h0 →
        AuthShare.checkResidual αs1 r1 (stage1Shares run1) (stage1Opened run1) i =
        AuthShare.checkResidual αs2 r1 (stage1Shares run2) (stage1Opened run2) i := by
      intro i hi
      rw [stage1Opened_eq_of_couple hc]
      exact checkResidual_eq_of_agree (stage1Shares_agree_of_couple hc) r1 _ hi (hα i hi)
    intro i
    by_cases hi : i = h0
    · subst hi
      have hc1 : ∀ k, stage1Opened run1 k = (stage1Shares run1 k).secret := fun k =>
        sub_eq_zero.mp (congrFun herr1 k)
      have hc2 : ∀ k, stage1Opened run2 k = (stage1Shares run2 k).secret := fun k =>
        sub_eq_zero.mp (congrFun herr k)
      rw [AuthShare.checkResidual_h0_eq_of_correct αs1 r1 _ _ hv1 hc1,
        AuthShare.checkResidual_h0_eq_of_correct αs2 r1 _ _ hv2 hc2]
      congr 1
      exact Finset.sum_congr rfl fun j hj => hne j (Finset.ne_of_mem_erase hj)
    · exact hne i hi
  unfold stage1Of
  simp only [hσ, onlineView_eq_of_couple hc]

end Consequences

/-! ## 6. Echo strategies -/

section Echo

variable {R : Type*} [CommRing R] {n numIn numMul numOut : ℕ}
  (circ : ArithCircuit R numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)

theorem maskHistory_self (g : Fin numMul) (prev : Fin (numIn + g) → AuthShare R n × GateRec R n)
    (cur : Fin n → R × R) : maskHistory g prev cur g = cur := by
  unfold maskHistory
  rw [dite_eq_right (lt_irrefl _), ite_eq_left rfl]

/-- For a strategy that broadcasts the correct shares plus constant offsets `c j`, the
opening errors are the total offsets. -/
theorem runErr_of_echo (mulMask : MulMaskStrategy R n C numIn numMul) (c : C → R × R)
    (hm : ∀ g cp hist j, mulMask g cp hist j = ((hist g j).1 + (c j).1, (hist g j).2 + (c j).2))
    (inp : Fin numIn → R) (αs : Fin n → R) (prep : Prep R n numIn numMul) (g : Fin numMul) :
    runErr (onlineRun circ C h0 mulMask inp αs prep) g = (∑ j : C, (c j).1, ∑ j : C, (c j).2) := by
  unfold runErr gateRecs
  rw [onlineRun_gate, onlineStep_eq]
  simp only [stepDHat, stepEHat, stepBc, hm, maskHistory_self, AuthShare.secret]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_coe_sort C (fun j => (stepD circ h0 αs prep g _).val j),
    Finset.sum_coe_sort C (fun j => (stepE circ h0 αs prep g _).val j)]
  refine Prod.ext ?_ ?_
  · simp only
    rw [← Finset.sum_add_sum_compl C]; ring
  · simp only
    rw [← Finset.sum_add_sum_compl C]; ring

theorem runErr_of_honest (mulMask : MulMaskStrategy R n C numIn numMul)
    (hm : ∀ g cp hist j, mulMask g cp hist j = hist g j)
    (inp : Fin numIn → R) (αs : Fin n → R) (prep : Prep R n numIn numMul) :
    runErr (onlineRun circ C h0 mulMask inp αs prep) = 0 := by
  funext g
  rw [runErr_of_echo circ C h0 mulMask (fun _ => 0) (fun g cp hist j => by simp [hm]) inp αs prep g]
  simp

end Echo

/-! ## 7. The SPDZ2 protocol: Feistel bijection, bad event, coupling, bound -/

section Field

variable {F : Type*} [Field F] [DecidableEq F] {n numIn numMul numOut : ℕ}
  (circ : ArithCircuit F numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)
  (adv : AdaptiveSPDZAdversary F n C circ)

theorem fieldStage1_eq (inp : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    fieldStage1 circ C h0 adv inp ω =
      stage1Of adv (fieldRun circ C h0 adv inp ω) (corruptPrep C h0 (ω.keys h0) inp ω.prep)
        (ω.keys h0) ω.r1 := rfl

/-- Errors of the simulated run (dummy inputs `0`). -/
def simErr (ω : FieldRand F n numIn numMul numOut) : Fin numMul → F × F :=
  runErr (fieldRun circ C h0 adv (fun _ => 0) ω)

/-- Errors of the real run on inputs `x`. -/
def realErr (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) : Fin numMul → F × F :=
  runErr (fieldRun circ C h0 adv x ω)

/-- Shift the triple secrets of the dealer randomness. -/
def shiftPrep (p : Prep F n numIn numMul) (sa sb : Fin numMul → F) : Prep F n numIn numMul :=
  { p with a := fun g => p.a g + sa g, b := fun g => p.b g + sb g }

/-- Forward Feistel map: shift `(a_g, b_g)` by the difference of the error-propagated
wire values on `x` and on the dummy input, with the errors of the simulated run. -/
def feistelFwd (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    FieldRand F n numIn numMul numOut :=
  ⟨shiftPrep ω.prep
      (fun g => evalErrL circ x (simErr circ C h0 adv ω) g -
        evalErrL circ (fun _ => 0) (simErr circ C h0 adv ω) g)
      (fun g => evalErrR circ x (simErr circ C h0 adv ω) g -
        evalErrR circ (fun _ => 0) (simErr circ C h0 adv ω) g),
    ω.αRest, ω.αh0, ω.r1, ω.r2⟩

/-- Backward Feistel map, defined by the same forward recursion on the real run. -/
def feistelBwd (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    FieldRand F n numIn numMul numOut :=
  ⟨shiftPrep ω.prep
      (fun g => -(evalErrL circ x (realErr circ C h0 adv x ω) g -
        evalErrL circ (fun _ => 0) (realErr circ C h0 adv x ω) g))
      (fun g => -(evalErrR circ x (realErr circ C h0 adv x ω) g -
        evalErrR circ (fun _ => 0) (realErr circ C h0 adv x ω) g)),
    ω.αRest, ω.αh0, ω.r1, ω.r2⟩

omit [DecidableEq F] in
theorem feistelFwd_keys (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    (feistelFwd circ C h0 adv x ω).keys h0 = ω.keys h0 := rfl

omit [DecidableEq F] in
theorem feistelFwd_r1 (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    (feistelFwd circ C h0 adv x ω).r1 = ω.r1 := rfl

omit [DecidableEq F] in
theorem feistelFwd_r2 (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    (feistelFwd circ C h0 adv x ω).r2 = ω.r2 := rfl

omit [DecidableEq F] in
theorem fwd_coupling (hh0 : h0 ∉ C) (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut)
    (w : Fin (numIn + numMul)) :
    Couple h0 (fieldRun circ C h0 adv x (feistelFwd circ C h0 adv x ω) w)
        (fieldRun circ C h0 adv (fun _ => 0) ω w) ∧
      (fieldRun circ C h0 adv x (feistelFwd circ C h0 adv x ω) w).1.secret =
        evalErrWires circ x (simErr circ C h0 adv ω) w ∧
      (fieldRun circ C h0 adv (fun _ => 0) ω w).1.secret =
        evalErrWires circ (fun _ => 0) (simErr circ C h0 adv ω) w :=
  run_coupling circ C h0 adv.mulMask hh0 (inp1 := x) (inp2 := fun _ => 0)
    (αs1 := ω.keys h0) (αs2 := ω.keys h0) (prep1 := (feistelFwd circ C h0 adv x ω).prep)
    (prep2 := ω.prep) (fun _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (fun _ => rfl) w

omit [DecidableEq F] in
theorem bwd_coupling (hh0 : h0 ∉ C) (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut)
    (w : Fin (numIn + numMul)) :
    Couple h0 (fieldRun circ C h0 adv (fun _ => 0) (feistelBwd circ C h0 adv x ω) w)
        (fieldRun circ C h0 adv x ω w) :=
  (run_coupling circ C h0 adv.mulMask hh0 (inp1 := fun _ => 0) (inp2 := x)
    (αs1 := ω.keys h0) (αs2 := ω.keys h0) (prep1 := (feistelBwd circ C h0 adv x ω).prep)
    (prep2 := ω.prep) (fun _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun g => by
      show ω.prep.a g + -(evalErrL circ x (realErr circ C h0 adv x ω) g -
        evalErrL circ (fun _ => 0) (realErr circ C h0 adv x ω) g) = _
      unfold realErr fieldRun; ring)
    (fun g => by
      show ω.prep.b g + -(evalErrR circ x (realErr circ C h0 adv x ω) g -
        evalErrR circ (fun _ => 0) (realErr circ C h0 adv x ω) g) = _
      unfold realErr fieldRun; ring) w).1

omit [DecidableEq F] in
theorem realErr_fwd (hh0 : h0 ∉ C) (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    realErr circ C h0 adv x (feistelFwd circ C h0 adv x ω) = simErr circ C h0 adv ω :=
  runErr_eq_of_couple fun w => (fwd_coupling circ C h0 adv hh0 x ω w).1

omit [DecidableEq F] in
theorem simErr_bwd (hh0 : h0 ∉ C) (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    simErr circ C h0 adv (feistelBwd circ C h0 adv x ω) = realErr circ C h0 adv x ω :=
  runErr_eq_of_couple fun w => bwd_coupling circ C h0 adv hh0 x ω w

/-- The **Feistel bijection** of the randomness space. -/
def feistel (hh0 : h0 ∉ C) (x : Fin numIn → F) :
    FieldRand F n numIn numMul numOut ≃ FieldRand F n numIn numMul numOut where
  toFun := feistelFwd circ C h0 adv x
  invFun := feistelBwd circ C h0 adv x
  left_inv ω := by
    have h := realErr_fwd circ C h0 adv hh0 x ω
    unfold feistelBwd
    rw [h]
    rcases ω with ⟨⟨inV, inM, a, b, aV, aM, bV, bM, cV, cM⟩, αR, αh, r1, r2⟩
    simp only [feistelFwd, shiftPrep, add_neg_cancel_right]
  right_inv ω := by
    have h := simErr_bwd circ C h0 adv hh0 x ω
    unfold feistelFwd
    rw [h]
    rcases ω with ⟨⟨inV, inM, a, b, aV, aM, bV, bM, cV, cM⟩, αR, αh, r1, r2⟩
    simp only [feistelBwd, shiftPrep, neg_add_cancel_right]

/-! ### Real and simulated views -/

/-- Real output sharings. -/
def realO (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    Fin numOut → AuthShare F n :=
  outputShares circ h0 (ω.keys h0) (fieldRun circ C h0 adv x ω)

def realSh (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    Fin numOut → Fin n → F :=
  fun l i => (realO circ C h0 adv x ω l).val i

def realσ2 (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    (Fin numOut → F) → Fin n → F :=
  fun y i => AuthShare.checkResidual (ω.keys h0) ω.r2 (realO circ C h0 adv x ω) y i

theorem spdz2Real_eq (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut) :
    spdz2Real circ C h0 x adv ω =
      ⟨corruptPrep C h0 (ω.keys h0) x ω.prep, fieldStage1 circ C h0 adv x ω,
        (fieldStage2 adv (corruptPrep C h0 (ω.keys h0) x ω.prep) (fieldStage1 circ C h0 adv x ω)
          ω.r2 (realSh circ C h0 adv x ω) (realσ2 circ C h0 adv x ω) (fun y => y)).1,
        (fieldStage2 adv (corruptPrep C h0 (ω.keys h0) x ω.prep) (fieldStage1 circ C h0 adv x ω)
          ω.r2 (realSh circ C h0 adv x ω) (realσ2 circ C h0 adv x ω) (fun y => y)).2⟩ := rfl

/-- Simulated output sharings (dummy inputs). -/
def simO (ω : FieldRand F n numIn numMul numOut) : Fin numOut → AuthShare F n :=
  outputShares circ h0 (ω.keys h0) (fieldRun circ C h0 adv (fun _ => 0) ω)

def simSh (idealOut : Fin numOut → F) (ω : FieldRand F n numIn numMul numOut) :
    Fin numOut → Fin n → F :=
  fun l i => if i = h0 then idealOut l - ∑ i' ∈ univ.erase h0, (simO circ C h0 adv ω l).val i'
    else (simO circ C h0 adv ω l).val i

def simσ2 (idealOut : Fin numOut → F) (ω : FieldRand F n numIn numMul numOut) :
    (Fin numOut → F) → Fin n → F :=
  fun y i => if i = h0 then
      globalKey (ω.keys h0) * ∑ l, ω.r2 l * (idealOut l - y l) -
        ∑ i' ∈ univ.erase h0, AuthShare.checkResidual (ω.keys h0) ω.r2 (simO circ C h0 adv ω) y i'
    else AuthShare.checkResidual (ω.keys h0) ω.r2 (simO circ C h0 adv ω) y i

theorem spdz2Sim_eq (idealOut : Fin numOut → F) (ω : FieldRand F n numIn numMul numOut) :
    spdz2Sim circ C h0 adv idealOut ω =
      ⟨corruptPrep C h0 (ω.keys h0) (fun _ => 0) ω.prep, fieldStage1 circ C h0 adv (fun _ => 0) ω,
        (fieldStage2 adv (corruptPrep C h0 (ω.keys h0) (fun _ => 0) ω.prep)
          (fieldStage1 circ C h0 adv (fun _ => 0) ω) ω.r2 (simSh circ C h0 adv idealOut ω)
          (simσ2 circ C h0 adv idealOut ω) (fun _ => idealOut)).1,
        (fieldStage2 adv (corruptPrep C h0 (ω.keys h0) (fun _ => 0) ω.prep)
          (fieldStage1 circ C h0 adv (fun _ => 0) ω) ω.r2 (simSh circ C h0 adv idealOut ω)
          (simσ2 circ C h0 adv idealOut ω) (fun _ => idealOut)).2⟩ := rfl

/-- Opened outputs in the simulation. -/
def simY (idealOut : Fin numOut → F) (ω : FieldRand F n numIn numMul numOut) : Fin numOut → F :=
  fun l => ∑ j : C, adv.stage2OutShift (corruptPrep C h0 (ω.keys h0) (fun _ => 0) ω.prep)
      (fieldStage1 circ C h0 adv (fun _ => 0) ω) (simSh circ C h0 adv idealOut ω) j l +
    ∑ i ∈ Cᶜ, simSh circ C h0 adv idealOut ω l i

/-- Stage-2 acceptance in the simulation. -/
def simAcc2 (idealOut : Fin numOut → F) (ω : FieldRand F n numIn numMul numOut) : Prop :=
  ∑ j : C, adv.stage2Commit (corruptPrep C h0 (ω.keys h0) (fun _ => 0) ω.prep)
      (fieldStage1 circ C h0 adv (fun _ => 0) ω) (simSh circ C h0 adv idealOut ω) ω.r2
      (fun j => simσ2 circ C h0 adv idealOut ω (simY circ C h0 adv idealOut ω) j) j +
    ∑ i ∈ Cᶜ, simσ2 circ C h0 adv idealOut ω (simY circ C h0 adv idealOut ω) i = 0

/-- The **bad event**: Stage 1 accepts although some opened mask is wrong, or Stage 2
accepts an output different from the ideal output. -/
def spdz2Bad (idealOut : Fin numOut → F) (ω : FieldRand F n numIn numMul numOut) : Prop :=
  (fieldStage1 circ C h0 adv (fun _ => 0) ω).acc1 = true ∧
    (simErr circ C h0 adv ω ≠ 0 ∨
      (simAcc2 circ C h0 adv idealOut ω ∧ simY circ C h0 adv idealOut ω ≠ idealOut))

instance (idealOut : Fin numOut → F) : DecidablePred (spdz2Bad circ C h0 adv idealOut) := by
  intro ω; unfold spdz2Bad simAcc2; infer_instance

theorem fieldStage2_not_acc1 {cp : C → PartyPrep F numIn numMul} {st1 : Stage1View F n numMul}
    (h : st1.acc1 = false) (r2 : Fin numOut → F) (sh : Fin numOut → Fin n → F)
    (σ2of : (Fin numOut → F) → Fin n → F) (outOf : (Fin numOut → F) → Fin numOut → F) :
    fieldStage2 adv cp st1 r2 sh σ2of outOf = (none, none) := by
  unfold fieldStage2; simp [h]

theorem fieldStage2_out_congr (cp : C → PartyPrep F numIn numMul) (st1 : Stage1View F n numMul)
    (r2 : Fin numOut → F) (sh : Fin numOut → Fin n → F) (σ2of : (Fin numOut → F) → Fin n → F)
    (outOf1 outOf2 : (Fin numOut → F) → Fin numOut → F)
    (h : st1.acc1 = true →
      (∑ j : C, adv.stage2Commit cp st1 sh r2
          (fun j => σ2of (fun l => ∑ j : C, adv.stage2OutShift cp st1 sh j l + ∑ i ∈ Cᶜ, sh l i) j) j +
        ∑ i ∈ Cᶜ, σ2of (fun l => ∑ j : C, adv.stage2OutShift cp st1 sh j l + ∑ i ∈ Cᶜ, sh l i) i
          = 0) →
      outOf1 (fun l => ∑ j : C, adv.stage2OutShift cp st1 sh j l + ∑ i ∈ Cᶜ, sh l i) =
        outOf2 (fun l => ∑ j : C, adv.stage2OutShift cp st1 sh j l + ∑ i ∈ Cᶜ, sh l i)) :
    fieldStage2 adv cp st1 r2 sh σ2of outOf1 = fieldStage2 adv cp st1 r2 sh σ2of outOf2 := by
  unfold fieldStage2
  by_cases h1 : st1.acc1 = true
  · simp only [h1, ite_true]
    by_cases h2 : ∑ j : C, adv.stage2Commit cp st1 sh r2
          (fun j => σ2of (fun l => ∑ j : C, adv.stage2OutShift cp st1 sh j l +
            ∑ i ∈ Cᶜ, sh l i) j) j +
        ∑ i ∈ Cᶜ, σ2of (fun l => ∑ j : C, adv.stage2OutShift cp st1 sh j l +
          ∑ i ∈ Cᶜ, sh l i) i = 0
    · simp only [h2, decide_true, ite_true, h h1 h2]
    · simp only [h2, decide_false]
      rfl
  · simp [h1]

/-- **Pointwise coupling outside `Bad`.** -/
theorem spdz2_coupling (hh0 : h0 ∉ C) (x : Fin numIn → F) (ω : FieldRand F n numIn numMul numOut)
    (hbad : ¬ spdz2Bad circ C h0 adv (circ.eval x) ω) :
    spdz2Real circ C h0 x adv (feistel circ C h0 adv hh0 x ω) =
      spdz2Sim circ C h0 adv (circ.eval x) ω := by
  have hc := fun w => fwd_coupling circ C h0 adv hh0 x ω w
  have hcp : corruptPrep C h0 ((feistelFwd circ C h0 adv x ω).keys h0) x
      (feistelFwd circ C h0 adv x ω).prep = corruptPrep C h0 (ω.keys h0) (fun _ => 0) ω.prep :=
    corruptPrep_eq hh0 (fun _ _ => rfl) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hst1 : fieldStage1 circ C h0 adv x (feistelFwd circ C h0 adv x ω) =
      fieldStage1 circ C h0 adv (fun _ => 0) ω := by
    rw [fieldStage1_eq, fieldStage1_eq, hcp]
    exact stage1Of_congr adv (fun w => (hc w).1) _
      (stage1Shares_valid circ C h0 adv.mulMask x (ω.keys h0) _)
      (stage1Shares_valid circ C h0 adv.mulMask _ (ω.keys h0) _) ω.r1
  show spdz2Real circ C h0 x adv (feistelFwd circ C h0 adv x ω) = _
  rw [spdz2Real_eq, spdz2Sim_eq, hcp, hst1]
  by_cases hacc : (fieldStage1 circ C h0 adv (fun _ => 0) ω).acc1 = true
  · have herr : simErr circ C h0 adv ω = 0 := by
      by_contra h; exact hbad ⟨hacc, Or.inl h⟩
    -- real output sharings carry the ideal outputs
    have hOagree : ∀ l, ShareAgree h0 (realO circ C h0 adv x (feistelFwd circ C h0 adv x ω) l)
        (simO circ C h0 adv ω l) := fun l =>
      shareAgree_evalLinComb _ (fun _ _ => rfl) _ fun w => (hc w).1.1
    have hOsec : ∀ l, (realO circ C h0 adv x (feistelFwd circ C h0 adv x ω) l).secret =
        circ.eval x l := by
      intro l
      unfold realO outputShares
      rw [AuthShare.secret_evalLinComb]
      simp only [fun w => (hc w).2.1, herr, evalErrWires_zero]
      rfl
    have hOvalid : ∀ l, (realO circ C h0 adv x (feistelFwd circ C h0 adv x ω) l).Valid
        (globalKey (ω.keys h0)) := fun l => outputShares_valid circ C h0 adv.mulMask x _ _ l
    have hsh : realSh circ C h0 adv x (feistelFwd circ C h0 adv x ω) =
        simSh circ C h0 adv (circ.eval x) ω := by
      funext l i
      unfold realSh simSh
      by_cases hi : i = h0
      · subst hi
        rw [ite_eq_left rfl, ← hOsec l, AuthShare.secret,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [Finset.sum_congr rfl fun j hj => (hOagree l).val j (Finset.ne_of_mem_erase hj)]
        ring
      · rw [ite_eq_right hi]; exact (hOagree l).val i hi
    have hσ : realσ2 circ C h0 adv x (feistelFwd circ C h0 adv x ω) =
        simσ2 circ C h0 adv (circ.eval x) ω := by
      funext y i
      unfold realσ2 simσ2
      by_cases hi : i = h0
      · subst hi
        rw [ite_eq_left rfl, feistelFwd_keys, feistelFwd_r2,
          AuthShare.checkResidual_h0_eq _ _ _ _ hOvalid]
        simp only [hOsec]
        rw [Finset.sum_congr rfl fun j hj => checkResidual_eq_of_agree hOagree _ y
          (Finset.ne_of_mem_erase hj) rfl]
        have : ∀ l, ω.r2 l * (y l - circ.eval x l) = -(ω.r2 l * (circ.eval x l - y l)) :=
          fun l => by ring
        simp only [this, Finset.sum_neg_distrib]
        ring
      · rw [ite_eq_right hi, feistelFwd_r2]; exact checkResidual_eq_of_agree hOagree _ y hi rfl
    show (⟨_, _, _, _⟩ : SPDZ2View F n C numIn numMul numOut) = ⟨_, _, _, _⟩
    rw [hsh, hσ, feistelFwd_r2, fieldStage2_out_congr circ C adv _ _ _ _ _ (fun y => y) (fun _ => circ.eval x)]
    intro _ h2
    by_contra hne
    exact hbad ⟨hacc, Or.inr ⟨h2, hne⟩⟩
  · have hf : (fieldStage1 circ C h0 adv (fun _ => 0) ω).acc1 = false := by simpa using hacc
    rw [fieldStage2_not_acc1 circ C adv hf, fieldStage2_not_acc1 circ C adv hf]

/-! ### Honest completeness -/

omit [DecidableEq F] in
theorem run_secret_eq (hh0 : h0 ∉ C) (mulMask : MulMaskStrategy F n C numIn numMul)
    (inp : Fin numIn → F) (αs : Fin n → F) (p : Prep F n numIn numMul) (w : Fin (numIn + numMul)) :
    (onlineRun circ C h0 mulMask inp αs p w).1.secret =
      evalErrWires circ inp (runErr (onlineRun circ C h0 mulMask inp αs p)) w :=
  (run_coupling circ C h0 mulMask hh0 (inp1 := inp) (inp2 := inp) (αs1 := αs) (αs2 := αs)
    (prep1 := p) (prep2 := p) (fun _ _ => rfl) (PrepAgree.refl p) (fun _ => by simp)
    (fun _ => by simp) w).2.1

/-- Exact honest completeness: with honest behaviour of the corrupt parties, the honest
parties output `circ.eval x` for every random tape. -/
theorem spdz2_honest_output (hh0 : h0 ∉ C) (x : Fin numIn → F)
    (ω : FieldRand F n numIn numMul numOut) :
    (spdz2Real circ C h0 x (AdaptiveSPDZAdversary.honest F n C circ) ω).output =
      some (circ.eval x) := by
  set adv0 := AdaptiveSPDZAdversary.honest F n C circ
  have hc1 : ∀ cp ov r σ, adv0.stage1Commit cp ov r σ = σ := fun _ _ _ _ => rfl
  have hos : ∀ cp st (sh : Fin numOut → Fin n → F) j l, adv0.stage2OutShift cp st sh j l = sh l j :=
    fun _ _ _ _ _ => rfl
  have hc2 : ∀ cp st sh r σ, adv0.stage2Commit cp st sh r σ = σ := fun _ _ _ _ _ => rfl
  have herr : realErr circ C h0 adv0 x ω = 0 :=
    runErr_of_honest circ C h0 adv0.mulMask (fun _ _ _ _ => rfl) _ _ _
  have hsec : ∀ w, (fieldRun circ C h0 adv0 x ω w).1.secret = circ.evalWires x w := by
    intro w
    rw [fieldRun, run_secret_eq circ C h0 hh0]
    have : runErr (onlineRun circ C h0 adv0.mulMask x (ω.keys h0) ω.prep) = 0 := herr
    rw [this, evalErrWires_zero]
  have hOsec : ∀ l, (realO circ C h0 adv0 x ω l).secret = circ.eval x l := by
    intro l
    unfold realO outputShares
    rw [AuthShare.secret_evalLinComb]
    simp only [hsec]
    rfl
  have hacc1 : (fieldStage1 circ C h0 adv0 x ω).acc1 = true := by
    rw [fieldStage1_eq, stage1Of_acc1_iff adv0 (fieldRun circ C h0 adv0 x ω) _ _ _
      (stage1Shares_valid circ C h0 adv0.mulMask x (ω.keys h0) ω.prep)]
    have h1 : stage1Err (fieldRun circ C h0 adv0 x ω) = 0 := stage1Err_eq_zero herr
    rw [h1]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hc1]
    rw [Finset.sum_coe_sort C (fun j => AuthShare.checkResidual (ω.keys h0) ω.r1
      (stage1Shares (fieldRun circ C h0 adv0 x ω)) (stage1Opened (fieldRun circ C h0 adv0 x ω)) j)]
    ring
  have hy : (fun l => ∑ j : C, adv0.stage2OutShift (corruptPrep C h0 (ω.keys h0) x ω.prep)
      (fieldStage1 circ C h0 adv0 x ω) (realSh circ C h0 adv0 x ω) j l +
      ∑ i ∈ Cᶜ, realSh circ C h0 adv0 x ω l i) = circ.eval x := by
    funext l
    simp only [hos]
    rw [Finset.sum_coe_sort C (fun j => realSh circ C h0 adv0 x ω l j), Finset.sum_add_sum_compl]
    exact hOsec l
  rw [spdz2Real_eq]
  show (fieldStage2 adv0 _ _ _ _ _ _).2 = _
  unfold fieldStage2
  rw [ite_eq_left hacc1]
  simp only [hy]
  rw [ite_eq_left]
  rw [decide_eq_true_eq]
  simp only [hc2]
  rw [Finset.sum_coe_sort C (fun j => realσ2 circ C h0 adv0 x ω (circ.eval x) j),
    Finset.sum_add_sum_compl]
  unfold realσ2
  rw [AuthShare.sum_checkResidual (ω.keys h0) ω.r2 (realO circ C h0 adv0 x ω) (circ.eval x)
    (outputShares_valid circ C h0 adv0.mulMask x (ω.keys h0) ω.prep)]
  simp [hOsec]

/-! ### The probability of the bad event -/

section Bound

variable [Fintype F]

/-- Splitting of the randomness into "rest" and the three key coordinates `(α_h0, r1, r2)`. -/
def randEquiv : (Prep F n numIn numMul × (Fin n → F)) ×
    (F × (Fin (2 * numMul) → F) × (Fin numOut → F)) ≃ FieldRand F n numIn numMul numOut where
  toFun q := ⟨q.1.1, q.1.2, q.2.1, q.2.2.1, q.2.2.2⟩
  invFun ω := ((ω.prep, ω.αRest), (ω.αh0, ω.r1, ω.r2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The MAC key shares with `α_h0 = a`. -/
def keysOf (αR : Fin n → F) (a : F) : Fin n → F := fun i => if i = h0 then a else αR i

omit [DecidableEq F] [Fintype F] in
theorem globalKey_keysOf (αR : Fin n → F) (a : F) :
    globalKey (keysOf h0 αR a) = a + ∑ i ∈ univ.erase h0, αR i := by
  unfold globalKey keysOf
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h0), ite_eq_left rfl]
  congr 1
  exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)

omit [DecidableEq F] in
theorem eps_nonneg : (0 : ℚ) ≤ (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 := by
  have : (1 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  apply div_nonneg <;> nlinarith

/-- Conditional bound: for every fixed value of all coordinates except
`(α_h0, r1, r2)`, the bad event has probability at most `(2q - 1) / q^2`. -/
theorem bad_section_bound (hh0 : h0 ∉ C) (idealOut : Fin numOut → F)
    (p : Prep F n numIn numMul) (αR : Fin n → F) :
    FinProb.prob (fun k : F × (Fin (2 * numMul) → F) × (Fin numOut → F) =>
        spdz2Bad circ C h0 adv idealOut (randEquiv ((p, αR), k))) ≤
      (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 := by
  set A := ∑ i ∈ univ.erase h0, αR i
  let run : F → Fin (numIn + numMul) → AuthShare F n × GateRec F n := fun a =>
    onlineRun circ C h0 adv.mulMask (fun _ => 0) (keysOf h0 αR a) p
  have hα : ∀ a, ∀ i, i ≠ h0 → keysOf h0 αR a i = keysOf h0 αR 0 i := by
    intro a i hi; simp [keysOf, hi]
  have hcpl : ∀ a w, Couple h0 (run a w) (run 0 w) := fun a w =>
    (run_coupling circ C h0 adv.mulMask hh0 (inp1 := fun _ => 0) (inp2 := fun _ => 0)
      (αs1 := keysOf h0 αR a) (αs2 := keysOf h0 αR 0) (prep1 := p) (prep2 := p) (hα a)
      (PrepAgree.refl p) (fun _ => by simp) (fun _ => by simp) w).1
  have hcp : ∀ a, corruptPrep C h0 (keysOf h0 αR a) (fun _ => 0) p =
      corruptPrep C h0 (keysOf h0 αR 0) (fun _ => 0) p := fun a =>
    corruptPrep_eq hh0 (hα a) _ _ (PrepAgree.refl p)
  have hv : ∀ a k, (stage1Shares (run a) k).Valid (globalKey (keysOf h0 αR a)) := fun a =>
    stage1Shares_valid circ C h0 adv.mulMask _ _ p
  -- the view as a function of the key coordinates
  have hst1 : ∀ k : F × (Fin (2 * numMul) → F) × (Fin numOut → F),
      fieldStage1 circ C h0 adv (fun _ => 0) (randEquiv ((p, αR), k)) =
        stage1Of adv (run k.1) (corruptPrep C h0 (keysOf h0 αR 0) (fun _ => 0) p)
          (keysOf h0 αR k.1) k.2.1 := fun k => by
    rw [fieldStage1_eq, ← hcp k.1]; rfl
  by_cases hδ : runErr (run 0) = 0
  · -- Stage 1 openings are correct; Stage 2 has to be forged
    have herr0 : stage1Err (run 0) = 0 := stage1Err_eq_zero hδ
    let cp0 := corruptPrep C h0 (keysOf h0 αR 0) (fun _ => 0) p
    let S1 : (Fin (2 * numMul) → F) → Stage1View F n numMul := fun r1 =>
      stage1Of adv (run 0) cp0 (keysOf h0 αR 0) r1
    have hS1 : ∀ k : F × (Fin (2 * numMul) → F) × (Fin numOut → F),
        fieldStage1 circ C h0 adv (fun _ => 0) (randEquiv ((p, αR), k)) = S1 k.2.1 := by
      intro k
      rw [hst1]
      exact stage1Of_congr_of_correct adv (hcpl k.1) _ (hα k.1) (hv k.1) (hv 0) herr0 _
    let O : F → Fin numOut → AuthShare F n := fun a => outputShares circ h0 (keysOf h0 αR a) (run a)
    have hOag : ∀ a l, ShareAgree h0 (O a l) (O 0 l) := fun a l =>
      shareAgree_evalLinComb _ (hα a) _ fun w => (hcpl a w).1
    let sh0 : Fin numOut → Fin n → F := fun l i =>
      if i = h0 then idealOut l - ∑ i' ∈ univ.erase h0, (O 0 l).val i' else (O 0 l).val i
    have hsh : ∀ k : F × (Fin (2 * numMul) → F) × (Fin numOut → F),
        simSh circ C h0 adv idealOut (randEquiv ((p, αR), k)) = sh0 := by
      intro k
      funext l i
      show (if i = h0 then idealOut l - ∑ i' ∈ univ.erase h0, (O k.1 l).val i'
        else (O k.1 l).val i) = sh0 l i
      simp only [sh0]
      split_ifs with hi
      · congr 1
        exact Finset.sum_congr rfl fun j hj => (hOag k.1 l).val j (Finset.ne_of_mem_erase hj)
      · exact (hOag k.1 l).val i hi
    let Y0 : (Fin (2 * numMul) → F) → Fin numOut → F := fun r1 l =>
      ∑ j : C, adv.stage2OutShift cp0 (S1 r1) sh0 j l + ∑ i ∈ Cᶜ, sh0 l i
    have hY : ∀ k : F × (Fin (2 * numMul) → F) × (Fin numOut → F),
        simY circ C h0 adv idealOut (randEquiv ((p, αR), k)) = Y0 k.2.1 := by
      intro k
      unfold simY
      rw [hsh, hS1]
      show (fun l => ∑ j : C, adv.stage2OutShift (corruptPrep C h0 (keysOf h0 αR k.1)
        (fun _ => 0) p) (S1 k.2.1) sh0 j l + ∑ i ∈ Cᶜ, sh0 l i) = _
      rw [hcp]
    let σ20 : (Fin (2 * numMul) → F) → (Fin numOut → F) → Fin n → F := fun r1 r2 i =>
      AuthShare.checkResidual (keysOf h0 αR 0) r2 (O 0) (Y0 r1) i
    let G : (Fin (2 * numMul) → F) → (Fin numOut → F) → F := fun r1 r2 =>
      ∑ j : C, adv.stage2Commit cp0 (S1 r1) sh0 r2 (fun j => σ20 r1 r2 j) j -
        ∑ j ∈ C, σ20 r1 r2 j
    have hacc2 : ∀ k : F × (Fin (2 * numMul) → F) × (Fin numOut → F),
        simAcc2 circ C h0 adv idealOut (randEquiv ((p, αR), k)) →
          (k.1 + A) * ∑ l, k.2.2 l * (idealOut l - Y0 k.2.1 l) + G k.2.1 k.2.2 = 0 := by
      intro k hk
      obtain ⟨a, r1, r2⟩ := k
      have hσne : ∀ i, i ≠ h0 → simσ2 circ C h0 adv idealOut (randEquiv ((p, αR), (a, r1, r2)))
          (Y0 r1) i = σ20 r1 r2 i := by
        intro i hi
        show (if i = h0 then _ else AuthShare.checkResidual (keysOf h0 αR a) r2 (O a) (Y0 r1) i)
          = _
        rw [ite_eq_right hi]
        exact checkResidual_eq_of_agree (hOag a) r2 _ hi (hα a i hi)
      have hσh0 : simσ2 circ C h0 adv idealOut (randEquiv ((p, αR), (a, r1, r2))) (Y0 r1) h0 =
          (a + A) * ∑ l, r2 l * (idealOut l - Y0 r1 l) -
            ∑ i' ∈ univ.erase h0, σ20 r1 r2 i' := by
        show (if h0 = h0 then globalKey (keysOf h0 αR a) * ∑ l, r2 l * (idealOut l - Y0 r1 l) -
          ∑ i' ∈ univ.erase h0, AuthShare.checkResidual (keysOf h0 αR a) r2 (O a) (Y0 r1) i'
          else _) = _
        rw [ite_eq_left rfl, globalKey_keysOf]
        congr 1
        exact Finset.sum_congr rfl fun j hj =>
          checkResidual_eq_of_agree (hOag a) r2 _ (Finset.ne_of_mem_erase hj)
            (hα a j (Finset.ne_of_mem_erase hj))
      unfold simAcc2 at hk
      rw [hY, hsh, hS1] at hk
      have hfun : (fun j : C => simσ2 circ C h0 adv idealOut (randEquiv ((p, αR), (a, r1, r2)))
          (Y0 r1) j) = fun j : C => σ20 r1 r2 j :=
        funext fun (j : C) => hσne j (ne_h0_of_mem hh0 j.2)
      rw [hfun, sum_compl_eq_h0 (h0 := h0), hσh0,
        Finset.sum_congr rfl fun j hj => hσne j (Finset.ne_of_mem_erase hj),
        Finset.sum_congr rfl fun j hj => hσne j (ne_h0_of_mem hh0 hj)] at hk
      have hcpa : corruptPrep C h0 ((randEquiv ((p, αR), (a, r1, r2))).keys h0) (fun _ => 0)
          (randEquiv ((p, αR), (a, r1, r2))).prep = cp0 := hcp a
      rw [hcpa] at hk
      dsimp only [randEquiv, Equiv.coe_fn_mk] at hk
      simp only [G]
      linear_combination hk
    -- regroup the coordinates as `r1 × (α_h0 × r2)`
    let e : (Fin (2 * numMul) → F) × (F × (Fin numOut → F)) ≃
        F × (Fin (2 * numMul) → F) × (Fin numOut → F) :=
      { toFun := fun q => (q.2.1, q.1, q.2.2), invFun := fun k => (k.2.1, (k.1, k.2.2)),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← FinProb.prob_congr_equiv e]
    apply FinProb.prob_prod_le
    intro r1
    by_cases hY0 : Y0 r1 = idealOut
    · rw [FinProb.prob_eq_zero_of]
      · exact eps_nonneg
      · rintro ⟨a, r2⟩ hbad
        obtain ⟨-, hb⟩ := hbad
        rcases hb with hb | hb
        · apply hb
          show runErr (run a) = 0
          rw [runErr_eq_of_couple (hcpl a), hδ]
        · exact hb.2 ((hY (a, r1, r2)).trans hY0)
    · have hεv : (fun l => idealOut l - Y0 r1 l) ≠ 0 := by
        intro h; apply hY0; funext l; exact (sub_eq_zero.mp (congrFun h l)).symm
      calc FinProb.prob (fun q : F × (Fin numOut → F) =>
            spdz2Bad circ C h0 adv idealOut (randEquiv ((p, αR), e (r1, q))))
          ≤ FinProb.prob (fun q : F × (Fin numOut → F) =>
            (q.1 + A) * ∑ l, q.2 l * (fun l => idealOut l - Y0 r1 l) l + G r1 q.2 = 0) := by
            apply FinProb.prob_mono
            rintro ⟨a, r2⟩ hbad
            obtain ⟨-, hb⟩ := hbad
            rcases hb with hb | hb
            · exact absurd (by show runErr (run a) = 0; rw [runErr_eq_of_couple (hcpl a), hδ]) hb
            · exact hacc2 (a, r1, r2) hb.1
        _ ≤ _ := field_batch_mac_soundness A _ hεv (G r1)
  · -- some Stage-1 opening is wrong: Stage 1 has to be forged
    have hδv : stage1Err (run 0) ≠ 0 := stage1Err_ne_zero hδ
    let σ0 : (Fin (2 * numMul) → F) → Fin n → F := fun r1 j =>
      AuthShare.checkResidual (keysOf h0 αR 0) r1 (stage1Shares (run 0)) (stage1Opened (run 0)) j
    let f : (Fin (2 * numMul) → F) → F := fun r1 =>
      ∑ j ∈ C, σ0 r1 j - ∑ j : C, adv.stage1Commit (corruptPrep C h0 (keysOf h0 αR 0) (fun _ => 0) p)
        (onlineView (run 0)) r1 (fun j => σ0 r1 j) j
    have hacc : ∀ k : F × (Fin (2 * numMul) → F) × (Fin numOut → F),
        spdz2Bad circ C h0 adv idealOut (randEquiv ((p, αR), k)) →
          (k.1 + A) * ∑ m, k.2.1 m * stage1Err (run 0) m + f k.2.1 = 0 := by
      rintro ⟨a, r1, r2⟩ ⟨hacc1, -⟩
      rw [hst1, stage1Of_acc1_iff adv _ _ _ _ (hv a), globalKey_keysOf,
        stage1Err_eq_of_couple (hcpl a), onlineView_eq_of_couple (hcpl a)] at hacc1
      have hσ : ∀ j, j ≠ h0 → AuthShare.checkResidual (keysOf h0 αR a) r1 (stage1Shares (run a))
          (stage1Opened (run a)) j = σ0 r1 j := by
        intro j hj
        rw [stage1Opened_eq_of_couple (hcpl a)]
        exact checkResidual_eq_of_agree (stage1Shares_agree_of_couple (hcpl a)) r1 _ hj
          (hα a j hj)
      have hfun : (fun j : C => AuthShare.checkResidual (keysOf h0 αR a) r1 (stage1Shares (run a))
          (stage1Opened (run a)) j) = fun j : C => σ0 r1 j :=
        funext fun (j : C) => hσ j (ne_h0_of_mem hh0 j.2)
      rw [hfun, Finset.sum_congr rfl fun j hj => hσ j (ne_h0_of_mem hh0 hj)] at hacc1
      exact hacc1
    calc FinProb.prob (fun k : F × (Fin (2 * numMul) → F) × (Fin numOut → F) =>
          spdz2Bad circ C h0 adv idealOut (randEquiv ((p, αR), k)))
        ≤ FinProb.prob (fun k : F × (Fin (2 * numMul) → F) × (Fin numOut → F) =>
          (k.1 + A) * ∑ m, k.2.1 m * stage1Err (run 0) m + f k.2.1 = 0) :=
          FinProb.prob_mono hacc
      _ = FinProb.prob (fun q : (F × (Fin (2 * numMul) → F)) × (Fin numOut → F) =>
          (q.1.1 + A) * ∑ m, q.1.2 m * stage1Err (run 0) m + f q.1.2 = 0) :=
          (FinProb.prob_congr_equiv (Equiv.prodAssoc _ _ _) _).symm
      _ = FinProb.prob (fun q : F × (Fin (2 * numMul) → F) =>
          (q.1 + A) * ∑ m, q.2 m * stage1Err (run 0) m + f q.2 = 0) :=
          FinProb.prob_fst (fun q : F × (Fin (2 * numMul) → F) =>
            (q.1 + A) * ∑ m, q.2 m * stage1Err (run 0) m + f q.2 = 0)
      _ ≤ _ := field_batch_mac_soundness A _ hδv f

/-- **Bad-event bound** `Pr[Bad] ≤ (2q - 1) / q^2`. -/
theorem spdz2_bad_bound (hh0 : h0 ∉ C) (idealOut : Fin numOut → F) :
    FinProb.prob (spdz2Bad circ C h0 adv idealOut) ≤
      (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 := by
  rw [← FinProb.prob_congr_equiv randEquiv]
  exact FinProb.prob_prod_le _ _ fun q => bad_section_bound circ C h0 adv hh0 idealOut q.1 q.2

/-- Statistical simulation-with-abort: total variation distance between the real and the
simulated joint views. -/
theorem spdz2_tvDist_le (hh0 : h0 ∉ C) (x : Fin numIn → F) :
    FinProb.tvDist (spdz2Real circ C h0 x adv) (spdz2Sim circ C h0 adv (circ.eval x)) ≤
      (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 := by
  rw [← FinProb.tvDist_congr_left (feistel circ C h0 adv hh0 x)]
  refine (FinProb.tvDist_le_prob_ne _ _).trans ((FinProb.prob_mono ?_).trans
    (spdz2_bad_bound circ C h0 adv hh0 (circ.eval x)))
  intro ω hne
  by_contra hb
  exact hne (spdz2_coupling circ C h0 adv hh0 x ω hb)

/-! ### Tightness -/

/-- A forging adversary: corrupt party `j0` adds `1` to its `d`-broadcast at every gate
and otherwise behaves honestly (it commits its correct residuals). -/
def forgeAdv (j0 : Fin n) : AdaptiveSPDZAdversary F n C circ where
  mulMask g _ hist j := ((hist g j).1 + if (j : Fin n) = j0 then 1 else 0, (hist g j).2)
  stage1Commit _ _ _ σ := σ
  stage2OutShift _ _ sh j l := sh l j
  stage2Commit _ _ _ _ σ := σ

omit [Fintype F] [DecidableEq F] in
theorem forge_runErr {j0 : Fin n} (hj0 : j0 ∈ C) (inp : Fin numIn → F) (αs : Fin n → F)
    (prep : Prep F n numIn numMul) :
    runErr (onlineRun circ C h0 (forgeAdv circ C j0).mulMask inp αs prep) = fun _ => (1, 0) := by
  funext g
  rw [runErr_of_echo circ C h0 _ (fun j => (if (j : Fin n) = j0 then 1 else 0, 0))
    (fun _ _ _ _ => by simp [forgeAdv]) inp αs prep g]
  rw [Finset.sum_coe_sort C (fun j => (if j = j0 then (1 : F) else 0, (0 : F)).1)]
  simp [Finset.sum_ite_eq', hj0]

/-- Indicator of the `d`-masks among the `2 * numMul` Stage-1 openings. -/
def maskInd (F : Type*) [Field F] (numMul : ℕ) : Fin (2 * numMul) → F :=
  fun k => if (maskIdx k).1 = 0 then 1 else 0

omit [DecidableEq F] [Fintype F] in
theorem maskInd_ne_zero (g0 : Fin numMul) : maskInd F numMul ≠ 0 := by
  intro h
  have := congrFun h (finProdFinEquiv (0, g0))
  simp only [maskInd, maskIdx, Pi.zero_apply] at this
  simp only [Equiv.symm_apply_apply] at this
  simp at this

omit [DecidableEq F] [Fintype F] in
theorem stage1Err_of_shift {run : Fin (numIn + numMul) → AuthShare F n × GateRec F n}
    (h : runErr run = fun _ => (1, 0)) : stage1Err run = maskInd F numMul := by
  funext k
  simp only [stage1Err_eq, h, maskInd]

/-- Exact forgery probability of a fixed nonzero Stage-1 error vector over the key
coordinates `(α_h0, r1)`. -/
theorem prob_key_forgery (δv : Fin (2 * numMul) → F) (hδv : δv ≠ 0) :
    FinProb.prob (fun ω : FieldRand F n numIn numMul numOut =>
        (ω.αh0 + ∑ i ∈ univ.erase h0, ω.αRest i) * ∑ k, ω.r1 k * δv k = 0) =
      (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 := by
  rw [← FinProb.prob_congr_equiv randEquiv]
  apply FinProb.prob_prod_eq
  intro q
  calc FinProb.prob (fun k : F × (Fin (2 * numMul) → F) × (Fin numOut → F) =>
        ((randEquiv (q, k)).αh0 + ∑ i ∈ univ.erase h0, (randEquiv (q, k)).αRest i) *
          ∑ m, (randEquiv (q, k)).r1 m * δv m = 0)
      = FinProb.prob (fun r : (F × (Fin (2 * numMul) → F)) × (Fin numOut → F) =>
        (r.1.1 + ∑ i ∈ univ.erase h0, q.2 i) * ∑ m, r.1.2 m * δv m = 0) :=
        (FinProb.prob_congr_equiv (Equiv.prodAssoc _ _ _) _).symm
    _ = FinProb.prob (fun r : F × (Fin (2 * numMul) → F) =>
        (r.1 + ∑ i ∈ univ.erase h0, q.2 i) * ∑ m, r.2 m * δv m = 0) :=
        FinProb.prob_fst (fun r : F × (Fin (2 * numMul) → F) =>
          (r.1 + ∑ i ∈ univ.erase h0, q.2 i) * ∑ m, r.2 m * δv m = 0)
    _ = _ := field_batch_mac_tightness _ δv hδv

/-- **Tightness of the bound**: against `forgeAdv`, the bad event has probability exactly
`(2q - 1) / q^2` (for any circuit with at least one multiplication gate). -/
theorem spdz2_bad_tight {j0 : Fin n} (hj0 : j0 ∈ C) (g0 : Fin numMul)
    (idealOut : Fin numOut → F) :
    FinProb.prob (spdz2Bad circ C h0 (forgeAdv circ C j0) idealOut) =
      (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 := by
  set adv1 := forgeAdv circ C j0
  have herr : ∀ ω : FieldRand F n numIn numMul numOut,
      simErr circ C h0 adv1 ω = fun _ => (1, 0) := fun ω => forge_runErr circ C h0 hj0 _ _ _
  have hbad : ∀ ω : FieldRand F n numIn numMul numOut,
      spdz2Bad circ C h0 adv1 idealOut ω ↔
        (ω.αh0 + ∑ i ∈ univ.erase h0, ω.αRest i) * ∑ k, ω.r1 k * maskInd F numMul k = 0 := by
    intro ω
    have hne : simErr circ C h0 adv1 ω ≠ 0 := by
      rw [herr]; intro h; have := congrFun h g0; simp at this
    have hS : stage1Err (fieldRun circ C h0 adv1 (fun _ => 0) ω) = maskInd F numMul :=
      stage1Err_of_shift (herr ω)
    have hkeys : ω.keys h0 = keysOf h0 ω.αRest ω.αh0 := rfl
    unfold spdz2Bad
    have hc1 : ∀ cp ov r σ, adv1.stage1Commit cp ov r σ = σ := fun _ _ _ _ => rfl
    rw [fieldStage1_eq, stage1Of_acc1_iff adv1 (fieldRun circ C h0 adv1 (fun _ => 0) ω) _ _ _
      (stage1Shares_valid circ C h0 adv1.mulMask _ _ _), hS, hkeys,
      globalKey_keysOf]
    simp only [hc1]
    rw [Finset.sum_coe_sort C (fun j => AuthShare.checkResidual (keysOf h0 ω.αRest ω.αh0) ω.r1
      (stage1Shares (fieldRun circ C h0 adv1 (fun _ => 0) ω))
      (stage1Opened (fieldRun circ C h0 adv1 (fun _ => 0) ω)) j)]
    simp only [sub_self, add_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hne⟩⟩
  rw [FinProb.prob_congr (fun ω => hbad ω)]
  exact prob_key_forgery h0 _ (maskInd_ne_zero g0)

end Bound

end Field

/-! ## 8. Pillar 1 -/

/-- **Pillar 1: two-stage adaptive active security of SPDZ2.**

For an arbitrary finite field `F`, any number of parties, any corrupt coalition `C`
missing at least the honest party `h0`, any arithmetic circuit `circ`, any honest inputs
`x` and any two-stage gate-by-gate adaptive rushing active adversary `adv`:

1. (exact honest completeness) with honest corrupt parties the output is `circ.eval x`
   for every random tape, hence with probability `1`;
2. (Feistel coupling) the Feistel bijection maps the real execution onto the simulation
   pointwise outside the bad event;
3. (bad event) `Pr[Bad] ≤ (2q - 1) / q^2`;
4. (simulation with abort) the real and simulated joint views are at total variation
   distance at most `(2q - 1) / q^2`, and so is the advantage of every distinguisher;
5. (tightness) for every corrupt `j0 ∈ C` and gate `g0`, the forging adversary
   `forgeAdv` makes the bad event happen with probability exactly `(2q - 1) / q^2`. -/
theorem spdz2_pillar1 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n numIn numMul numOut : ℕ} (circ : ArithCircuit F numIn numMul numOut)
    (C : Finset (Fin n)) (h0 : Fin n) (hh0 : h0 ∉ C) (x : Fin numIn → F)
    (adv : AdaptiveSPDZAdversary F n C circ) :
    (∀ ω, (spdz2Real circ C h0 x (AdaptiveSPDZAdversary.honest F n C circ) ω).output =
        some (circ.eval x)) ∧
    FinProb.prob (fun ω => (spdz2Real circ C h0 x (AdaptiveSPDZAdversary.honest F n C circ)
        ω).output = some (circ.eval x)) = 1 ∧
    (∀ ω, ¬ spdz2Bad circ C h0 adv (circ.eval x) ω →
        spdz2Real circ C h0 x adv (feistel circ C h0 adv hh0 x ω) =
          spdz2Sim circ C h0 adv (circ.eval x) ω) ∧
    FinProb.prob (spdz2Bad circ C h0 adv (circ.eval x)) ≤
        (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 ∧
    FinProb.tvDist (spdz2Real circ C h0 x adv) (spdz2Sim circ C h0 adv (circ.eval x)) ≤
        (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 ∧
    (∀ D : SPDZ2View F n C numIn numMul numOut → Bool,
      |FinProb.prob (fun ω => D (spdz2Real circ C h0 x adv ω) = true) -
          FinProb.prob (fun ω => D (spdz2Sim circ C h0 adv (circ.eval x) ω) = true)| ≤
        (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2) ∧
    (∀ j0 ∈ C, ∀ _g0 : Fin numMul,
      FinProb.prob (spdz2Bad circ C h0 (forgeAdv circ C j0) (circ.eval x)) =
        (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2) := by
  have hcompl := fun ω => spdz2_honest_output circ C h0 hh0 x ω
  refine ⟨hcompl, ?_, fun ω hb => spdz2_coupling circ C h0 adv hh0 x ω hb,
    spdz2_bad_bound circ C h0 adv hh0 _, spdz2_tvDist_le circ C h0 adv hh0 x,
    fun D => (FinProb.abs_prob_distinguish_le_tvDist D _ _).trans
      (spdz2_tvDist_le circ C h0 adv hh0 x),
    fun j0 hj0 g0 => spdz2_bad_tight circ C h0 hj0 g0 _⟩
  rw [FinProb.prob_congr (fun ω => iff_true_intro (hcompl ω))]
  exact FinProb.prob_true

/-- Explicit tightness witness on the one-gate circuit `x_0 * x_1` with two parties. -/
theorem spdz2_tightness_witness (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ (C : Finset (Fin 2)) (h0 : Fin 2) (_ : h0 ∉ C) (adv : AdaptiveSPDZAdversary F 2 C (mulCircuit F)),
      FinProb.prob (spdz2Bad (mulCircuit F) C h0 adv ((mulCircuit F).eval ![0, 0])) =
        (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 :=
  ⟨{0}, 1, by decide, forgeAdv (mulCircuit F) {0} 0,
    spdz2_bad_tight (mulCircuit F) {0} 1 (Finset.mem_singleton_self 0) 0 _⟩

end SPDZ
