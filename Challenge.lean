/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Track DK14 challenge: Aarhus SPDZ2 and SPDℤ2k active security

This file is self-contained: it imports only the Mathlib modules imported by
`SPDZ/Defs.lean` and repeats the definitions of `SPDZ/Defs.lean` verbatim (from
`@[expose] public section` up to the closing `end SPDZ`).  It then states the three
flagship theorems with `sorry`.  The proofs are in `Solution.lean`.
-/

@[expose] public section

namespace SPDZ

open Finset

/-! ## Finite probability -/

namespace FinProb

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Probability of an event under the uniform distribution on the finite space `Ω`. -/
def prob (P : Ω → Prop) [DecidablePred P] : ℚ :=
  ((univ.filter P).card : ℚ) / (Fintype.card Ω : ℚ)

/-- Probability mass function of the push-forward of the uniform distribution along `f`. -/
def pmf {V : Type*} [DecidableEq V] (f : Ω → V) (v : V) : ℚ :=
  prob (fun ω => f ω = v)

/-- Total variation distance between the push-forwards of two uniform distributions. -/
def tvDist {Ω₁ Ω₂ V : Type*} [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    [Fintype V] [DecidableEq V] (f : Ω₁ → V) (g : Ω₂ → V) : ℚ :=
  (1 / 2 : ℚ) * ∑ v : V, |pmf f v - pmf g v|

end FinProb

/-! ## Arithmetic circuits -/

/-- An affine combination `const + ∑ j, coeff j * w j` of `k` wires. -/
structure LinComb (R : Type*) (k : ℕ) where
  const : R
  coeff : Fin k → R

namespace LinComb

variable {R : Type*} {k : ℕ}

/-- Evaluate an affine combination on wire values. -/
def eval [CommRing R] (L : LinComb R k) (w : Fin k → R) : R :=
  L.const + ∑ j, L.coeff j * w j

/-- Transport the coefficients of an affine combination along a map. -/
def map {S : Type*} (f : R → S) (L : LinComb R k) : LinComb S k :=
  ⟨f L.const, fun j => f (L.coeff j)⟩

end LinComb

/-- An arithmetic circuit with `numIn` input wires, `numMul` multiplication gates (in
topological order: gate `g` reads only the `numIn` inputs and the outputs of gates `< g`)
and `numOut` affine output wires.  Wire `numIn + g` is the output of gate `g`. -/
structure ArithCircuit (R : Type*) (numIn numMul numOut : ℕ) where
  left : (g : Fin numMul) → LinComb R (numIn + g)
  right : (g : Fin numMul) → LinComb R (numIn + g)
  out : Fin numOut → LinComb R (numIn + numMul)

/-- Generic topological evaluation of the first `numIn + m` wires: inputs are given by
`init`, and the output of gate `g` is computed by `step g` from all earlier wires. -/
def wiresUpTo {X : Sort*} {numIn numMul : ℕ} (init : Fin numIn → X)
    (step : (g : Fin numMul) → (Fin (numIn + g) → X) → X) :
    (m : ℕ) → m ≤ numMul → Fin (numIn + m) → X
  | 0, _ => init
  | m + 1, h => Fin.snoc (α := fun _ => X) (wiresUpTo init step m (Nat.le_of_succ_le h))
      (step ⟨m, h⟩ (wiresUpTo init step m (Nat.le_of_succ_le h)))

/-- All `numIn + numMul` wires of a topological evaluation. -/
def wires {X : Sort*} {numIn numMul : ℕ} (init : Fin numIn → X)
    (step : (g : Fin numMul) → (Fin (numIn + g) → X) → X) : Fin (numIn + numMul) → X :=
  wiresUpTo init step numMul le_rfl

namespace ArithCircuit

variable {R : Type*} [CommRing R] {numIn numMul numOut : ℕ}

/-- Values of all wires of the circuit on input `x`. -/
def evalWires (circ : ArithCircuit R numIn numMul numOut) (x : Fin numIn → R) :
    Fin (numIn + numMul) → R :=
  wires x (fun g w => (circ.left g).eval w * (circ.right g).eval w)

/-- The function computed by the circuit. -/
def eval (circ : ArithCircuit R numIn numMul numOut) (x : Fin numIn → R) :
    Fin numOut → R :=
  fun l => (circ.out l).eval (circ.evalWires x)

end ArithCircuit

/-- Lift a plaintext element of `ZMod (2^k)` to its canonical representative in
`ZMod (2^(k+s))`. -/
def liftZMod (k s : ℕ) (a : ZMod (2 ^ k)) : ZMod (2 ^ (k + s)) :=
  (a.val : ZMod (2 ^ (k + s)))

/-- Lift a circuit over `ZMod (2^k)` to `ZMod (2^(k+s))` by lifting every coefficient. -/
def liftCircuit (k s : ℕ) {numIn numMul numOut : ℕ}
    (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut) :
    ArithCircuit (ZMod (2 ^ (k + s))) numIn numMul numOut where
  left g := (circ.left g).map (liftZMod k s)
  right g := (circ.right g).map (liftZMod k s)
  out l := (circ.out l).map (liftZMod k s)

/-! ## Authenticated shares -/

/-- Additive shares with SPDZ MAC shares, one entry per party. -/
structure AuthShare (R : Type*) (n : ℕ) where
  val : Fin n → R
  mac : Fin n → R

/-- An authenticated Beaver triple. -/
structure AuthTriple (R : Type*) (n : ℕ) where
  a : AuthShare R n
  b : AuthShare R n
  c : AuthShare R n

namespace AuthShare

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The shared secret. -/
def secret (x : AuthShare R n) : R := ∑ i, x.val i

/-- The MAC relation for the global key `α`: `∑ mac = α * ∑ val`. -/
def Valid (α : R) (x : AuthShare R n) : Prop := ∑ i, x.mac i = α * x.secret

/-- Local addition. -/
def add (x y : AuthShare R n) : AuthShare R n :=
  ⟨fun i => x.val i + y.val i, fun i => x.mac i + y.mac i⟩

/-- Local negation. -/
def neg (x : AuthShare R n) : AuthShare R n :=
  ⟨fun i => -x.val i, fun i => -x.mac i⟩

/-- Local subtraction. -/
def sub (x y : AuthShare R n) : AuthShare R n :=
  ⟨fun i => x.val i - y.val i, fun i => x.mac i - y.mac i⟩

/-- Local multiplication by a public constant. -/
def smul (c : R) (x : AuthShare R n) : AuthShare R n :=
  ⟨fun i => c * x.val i, fun i => c * x.mac i⟩

/-- Addition of a public constant: party `lead` adds `c` to its value share, every
party `i` adds `αs i * c` to its MAC share. -/
def addConst (lead : Fin n) (αs : Fin n → R) (c : R) (x : AuthShare R n) : AuthShare R n :=
  ⟨fun i => x.val i + if i = lead then c else 0, fun i => x.mac i + αs i * c⟩

/-- Local evaluation of an affine combination of authenticated wires. -/
def evalLinComb {k : ℕ} (lead : Fin n) (αs : Fin n → R) (L : LinComb R k)
    (S : Fin k → AuthShare R n) : AuthShare R n :=
  ⟨fun i => (if i = lead then L.const else 0) + ∑ j, L.coeff j * (S j).val i,
   fun i => αs i * L.const + ∑ j, L.coeff j * (S j).mac i⟩

/-- Beaver multiplication from the (possibly corrupted) opened masks
`dHat ≈ x - a`, `eHat ≈ y - b`: `z = c + dHat • b + eHat • a + dHat * eHat`. -/
def beaverMul (lead : Fin n) (αs : Fin n → R) (t : AuthTriple R n) (dHat eHat : R) :
    AuthShare R n :=
  addConst lead αs (dHat * eHat)
    ⟨fun i => t.c.val i + dHat * t.b.val i + eHat * t.a.val i,
     fun i => t.c.mac i + dHat * t.b.mac i + eHat * t.a.mac i⟩

/-- MAC-check residual of party `i` for the batch of opened values `o` of the shares `S`
with public weights `r`: `σ_i = ∑ k, r k * (mac_{k,i} - α_i * o k)`. -/
def checkResidual {m : ℕ} (αs : Fin n → R) (r : Fin m → R) (S : Fin m → AuthShare R n)
    (o : Fin m → R) (i : Fin n) : R :=
  ∑ k, r k * ((S k).mac i - αs i * o k)

end AuthShare

/-- A valid authenticated triple: all three sharings are valid and `c = a * b`. -/
def AuthTriple.Valid {R : Type*} [CommRing R] {n : ℕ} (α : R) (t : AuthTriple R n) : Prop :=
  t.a.Valid α ∧ t.b.Valid α ∧ t.c.Valid α ∧ t.c.secret = t.a.secret * t.b.secret

/-! ## Dealer and the generic gate-by-gate online phase -/

section Online

variable {R : Type*} [CommRing R] {n numIn numMul numOut : ℕ}

/-- The share vector of `s` in which every party `i ≠ h0` holds `v i` and `h0` holds the
reconstruction remainder. -/
def dealShare (h0 : Fin n) (s : R) (v : Fin n → R) : Fin n → R :=
  fun i => if i = h0 then s - ∑ j ∈ univ.erase h0, v j else v i

/-- Dealer's authenticated sharing of `s` under the global key `α`. -/
def dealAuth (h0 : Fin n) (α s : R) (v m : Fin n → R) : AuthShare R n :=
  ⟨dealShare h0 s v, dealShare h0 (α * s) m⟩

/-- Preprocessing data held by one party. -/
structure PartyPrep (R : Type*) (numIn numMul : ℕ) where
  inV : Fin numIn → R
  inM : Fin numIn → R
  aV : Fin numMul → R
  aM : Fin numMul → R
  bV : Fin numMul → R
  bM : Fin numMul → R
  cV : Fin numMul → R
  cM : Fin numMul → R
  key : R
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {R : Type*} [Fintype R] [DecidableEq R] {numIn numMul : ℕ} :
    Fintype (PartyPrep R numIn numMul) := derive_fintype% _

/-- Randomness of the dealer for inputs and Beaver triples: the triple secrets `a g`,
`b g`, and the share coordinates of all parties `i ≠ h0`. -/
structure Prep (R : Type*) (n numIn numMul : ℕ) where
  inV : Fin numIn → Fin n → R
  inM : Fin numIn → Fin n → R
  a : Fin numMul → R
  b : Fin numMul → R
  aV : Fin numMul → Fin n → R
  aM : Fin numMul → Fin n → R
  bV : Fin numMul → Fin n → R
  bM : Fin numMul → Fin n → R
  cV : Fin numMul → Fin n → R
  cM : Fin numMul → Fin n → R
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {R : Type*} [Fintype R] [DecidableEq R] {n numIn numMul : ℕ} :
    Fintype (Prep R n numIn numMul) := derive_fintype% _

/-- Transcript record of one multiplication gate: the authenticated masks
`D = x - a`, `E = y - b` and the opened values `(dHat, eHat)`. -/
structure GateRec (R : Type*) (n : ℕ) where
  D : AuthShare R n
  E : AuthShare R n
  dHat : R
  eHat : R

/-- Record used for input wires. -/
def GateRec.zero : GateRec R n := ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, 0⟩

/-- Online part of the joint view: the share matrix of every opened mask (honest
broadcasts and corrupt correct shares) and the opened values. -/
structure OnlineView (R : Type*) (n numMul : ℕ) where
  shares : Fin numMul → Fin n → R × R
  opened : Fin numMul → R × R
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {R : Type*} [Fintype R] [DecidableEq R] {n numMul : ℕ} :
    Fintype (OnlineView R n numMul) := derive_fintype% _

/-- Type of a gate-by-gate rushing adversary for the online phase: at gate `g` it sees
the corrupt preprocessing and the full share matrix of all gates `≤ g` (later rows are
zero), and outputs the corrupt broadcasts `(dHat_j, eHat_j)_{j ∈ C}`. -/
abbrev MulMaskStrategy (R : Type*) (n : ℕ) (C : Finset (Fin n)) (numIn numMul : ℕ) :=
  (g : Fin numMul) → (C → PartyPrep R numIn numMul) → (Fin numMul → Fin n → R × R) →
    C → R × R

/-- Party `0`, which adds public constants. -/
def leadParty (h0 : Fin n) : Fin n := ⟨0, h0.pos⟩

/-- The global MAC key. -/
def globalKey (αs : Fin n → R) : R := ∑ i, αs i

/-- Dealt authenticated input sharing of wire `l`. -/
def inputShare (h0 : Fin n) (αs : Fin n → R) (inp : Fin numIn → R)
    (prep : Prep R n numIn numMul) (l : Fin numIn) : AuthShare R n :=
  dealAuth h0 (globalKey αs) (inp l) (prep.inV l) (prep.inM l)

/-- Dealt authenticated Beaver triple of gate `g`. -/
def tripleShare (h0 : Fin n) (αs : Fin n → R) (prep : Prep R n numIn numMul)
    (g : Fin numMul) : AuthTriple R n :=
  ⟨dealAuth h0 (globalKey αs) (prep.a g) (prep.aV g) (prep.aM g),
   dealAuth h0 (globalKey αs) (prep.b g) (prep.bV g) (prep.bM g),
   dealAuth h0 (globalKey αs) (prep.a g * prep.b g) (prep.cV g) (prep.cM g)⟩

/-- Preprocessing of party `i`. -/
def partyPrep (h0 : Fin n) (αs : Fin n → R) (inp : Fin numIn → R)
    (prep : Prep R n numIn numMul) (i : Fin n) : PartyPrep R numIn numMul :=
  ⟨fun l => (inputShare h0 αs inp prep l).val i, fun l => (inputShare h0 αs inp prep l).mac i,
   fun g => (tripleShare h0 αs prep g).a.val i, fun g => (tripleShare h0 αs prep g).a.mac i,
   fun g => (tripleShare h0 αs prep g).b.val i, fun g => (tripleShare h0 αs prep g).b.mac i,
   fun g => (tripleShare h0 αs prep g).c.val i, fun g => (tripleShare h0 αs prep g).c.mac i,
   αs i⟩

/-- Preprocessing of the corrupt coalition. -/
def corruptPrep (C : Finset (Fin n)) (h0 : Fin n) (αs : Fin n → R) (inp : Fin numIn → R)
    (prep : Prep R n numIn numMul) : C → PartyPrep R numIn numMul :=
  fun j => partyPrep h0 αs inp prep j

/-- Rows `≤ g` of the share matrix, built from the records of earlier gates and the
current row `cur`. -/
def maskHistory {numIn : ℕ} (g : Fin numMul) (prev : Fin (numIn + g) → AuthShare R n × GateRec R n)
    (cur : Fin n → R × R) : Fin numMul → Fin n → R × R :=
  fun g' =>
    if h : g'.val < g.val then
      fun i => ((prev ⟨numIn + g'.val, Nat.add_lt_add_left h numIn⟩).2.D.val i,
                (prev ⟨numIn + g'.val, Nat.add_lt_add_left h numIn⟩).2.E.val i)
    else if g' = g then cur else fun _ => (0, 0)

/-- One multiplication gate of the online phase with a rushing adversary. -/
def onlineStep (circ : ArithCircuit R numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)
    (mulMask : MulMaskStrategy R n C numIn numMul) (inp : Fin numIn → R) (αs : Fin n → R)
    (prep : Prep R n numIn numMul) (g : Fin numMul)
    (prev : Fin (numIn + g) → AuthShare R n × GateRec R n) : AuthShare R n × GateRec R n :=
  let L := AuthShare.evalLinComb (leadParty h0) αs (circ.left g) (fun w => (prev w).1)
  let Rt := AuthShare.evalLinComb (leadParty h0) αs (circ.right g) (fun w => (prev w).1)
  let t := tripleShare h0 αs prep g
  let D := AuthShare.sub L t.a
  let E := AuthShare.sub Rt t.b
  let bc := mulMask g (corruptPrep C h0 αs inp prep)
    (maskHistory g prev (fun i => (D.val i, E.val i)))
  let dHat := ∑ j : C, (bc j).1 + ∑ i ∈ Cᶜ, D.val i
  let eHat := ∑ j : C, (bc j).2 + ∑ i ∈ Cᶜ, E.val i
  (AuthShare.beaverMul (leadParty h0) αs t dHat eHat, ⟨D, E, dHat, eHat⟩)

/-- The full online phase: authenticated shares of every wire and gate records. -/
def onlineRun (circ : ArithCircuit R numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)
    (mulMask : MulMaskStrategy R n C numIn numMul) (inp : Fin numIn → R) (αs : Fin n → R)
    (prep : Prep R n numIn numMul) : Fin (numIn + numMul) → AuthShare R n × GateRec R n :=
  wires (fun l => (inputShare h0 αs inp prep l, GateRec.zero))
    (onlineStep circ C h0 mulMask inp αs prep)

/-- Wire index of the output of gate `g`. -/
def gateWire (g : Fin numMul) : Fin (numIn + numMul) := ⟨numIn + g.val, Nat.add_lt_add_left g.isLt numIn⟩

/-- Gate records of an online run. -/
def gateRecs (run : Fin (numIn + numMul) → AuthShare R n × GateRec R n) (g : Fin numMul) :
    GateRec R n :=
  (run (gateWire g)).2

/-- Public online view of a run. -/
def onlineView (run : Fin (numIn + numMul) → AuthShare R n × GateRec R n) :
    OnlineView R n numMul :=
  ⟨fun g i => ((gateRecs run g).D.val i, (gateRecs run g).E.val i),
   fun g => ((gateRecs run g).dHat, (gateRecs run g).eHat)⟩

/-- Index of the `2 * numMul` opened masks: `(0, g) ↦ dHat_g`, `(1, g) ↦ eHat_g`. -/
def maskIdx (k : Fin (2 * numMul)) : Fin 2 × Fin numMul := finProdFinEquiv.symm k

/-- Authenticated masks checked in Stage 1. -/
def stage1Shares (run : Fin (numIn + numMul) → AuthShare R n × GateRec R n)
    (k : Fin (2 * numMul)) : AuthShare R n :=
  if (maskIdx k).1 = 0 then (gateRecs run (maskIdx k).2).D else (gateRecs run (maskIdx k).2).E

/-- Opened masks checked in Stage 1. -/
def stage1Opened (run : Fin (numIn + numMul) → AuthShare R n × GateRec R n)
    (k : Fin (2 * numMul)) : R :=
  if (maskIdx k).1 = 0 then (gateRecs run (maskIdx k).2).dHat
  else (gateRecs run (maskIdx k).2).eHat

/-- Authenticated output wires. -/
def outputShares (circ : ArithCircuit R numIn numMul numOut) (h0 : Fin n) (αs : Fin n → R)
    (run : Fin (numIn + numMul) → AuthShare R n × GateRec R n) (l : Fin numOut) :
    AuthShare R n :=
  AuthShare.evalLinComb (leadParty h0) αs (circ.out l) (fun w => (run w).1)

end Online

/-! ## SPDZ2 over a finite field: two-stage adaptive rushing protocol -/

section Field

variable {F : Type*} [Field F] [DecidableEq F] {n numIn numMul numOut : ℕ}

/-- Randomness of the SPDZ2 execution: dealer randomness, MAC key shares of parties
`i ≠ h0`, and the three separate coordinates `α_h0`, `r1`, `r2`. -/
structure FieldRand (F : Type*) (n numIn numMul numOut : ℕ) where
  prep : Prep F n numIn numMul
  αRest : Fin n → F
  αh0 : F
  r1 : Fin (2 * numMul) → F
  r2 : Fin numOut → F
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {F : Type*} [Fintype F] [DecidableEq F] {n numIn numMul numOut : ℕ} :
    Fintype (FieldRand F n numIn numMul numOut) := derive_fintype% _

/-- MAC key shares: `α_h0` for the honest party `h0`, `αRest i` otherwise. -/
def FieldRand.keys (h0 : Fin n) (ω : FieldRand F n numIn numMul numOut) : Fin n → F :=
  fun i => if i = h0 then ω.αh0 else ω.αRest i

/-- Stage-1 part of the joint view. -/
structure Stage1View (R : Type*) (n numMul : ℕ) where
  online : OnlineView R n numMul
  r1 : Fin (2 * numMul) → R
  σ1 : Fin n → R
  acc1 : Bool
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {R : Type*} [Fintype R] [DecidableEq R] {n numMul : ℕ} :
    Fintype (Stage1View R n numMul) := derive_fintype% _

/-- Stage-2 part of the joint view. -/
structure Stage2View (R : Type*) (n numOut : ℕ) where
  outShares : Fin numOut → Fin n → R
  r2 : Fin numOut → R
  σ2 : Fin n → R
  acc2 : Bool
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {R : Type*} [Fintype R] [DecidableEq R] {n numOut : ℕ} :
    Fintype (Stage2View R n numOut) := derive_fintype% _

/-- Complete joint view: adversary's view together with the honest parties' output. -/
structure SPDZ2View (F : Type*) (n : ℕ) (C : Finset (Fin n)) (numIn numMul numOut : ℕ) where
  corrupt : C → PartyPrep F numIn numMul
  stage1 : Stage1View F n numMul
  stage2 : Option (Stage2View F n numOut)
  output : Option (Fin numOut → F)
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} {C : Finset (Fin n)}
    {numIn numMul numOut : ℕ} : Fintype (SPDZ2View F n C numIn numMul numOut) := derive_fintype% _

/-- A two-stage adaptive rushing active adversary for SPDZ2, outputting literal
party-by-party corrupt broadcasts. -/
structure AdaptiveSPDZAdversary (F : Type*) (n : ℕ) (C : Finset (Fin n))
    {numIn numMul numOut : ℕ} (circ : ArithCircuit F numIn numMul numOut) where
  /-- Corrupt mask broadcasts at gate `g` (rushing). -/
  mulMask : MulMaskStrategy F n C numIn numMul
  /-- Stage-1 committed corrupt residuals, chosen from the online view, the weights `r1`
  and the corrupt parties' correct residuals, before honest residuals are opened. -/
  stage1Commit : (C → PartyPrep F numIn numMul) → OnlineView F n numMul →
    (Fin (2 * numMul) → F) → (C → F) → C → F
  /-- Corrupt output broadcasts, chosen after seeing the full Stage-1 transcript and the
  honest output shares (rushing). -/
  stage2OutShift : (C → PartyPrep F numIn numMul) → Stage1View F n numMul →
    (Fin numOut → Fin n → F) → C → Fin numOut → F
  /-- Stage-2 committed corrupt residuals. -/
  stage2Commit : (C → PartyPrep F numIn numMul) → Stage1View F n numMul →
    (Fin numOut → Fin n → F) → (Fin numOut → F) → (C → F) → C → F

/-- The honest (passive) behaviour: corrupt parties broadcast their correct values. -/
def AdaptiveSPDZAdversary.honest (F : Type*) (n : ℕ) (C : Finset (Fin n))
    {numIn numMul numOut : ℕ} (circ : ArithCircuit F numIn numMul numOut) :
    AdaptiveSPDZAdversary F n C circ where
  mulMask g _ hist j := hist g j
  stage1Commit _ _ _ σ := σ
  stage2OutShift _ _ sh j l := sh l j
  stage2Commit _ _ _ _ σ := σ

/-- Online run of the field protocol on inputs `inp`. -/
def fieldRun (circ : ArithCircuit F numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)
    (adv : AdaptiveSPDZAdversary F n C circ) (inp : Fin numIn → F)
    (ω : FieldRand F n numIn numMul numOut) :
    Fin (numIn + numMul) → AuthShare F n × GateRec F n :=
  onlineRun circ C h0 adv.mulMask inp (ω.keys h0) ω.prep

/-- Stage 1 (gate-by-gate online phase followed by a commit-and-open batch `MACCheck`
on all `2 * numMul` opened masks). -/
def fieldStage1 (circ : ArithCircuit F numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)
    (adv : AdaptiveSPDZAdversary F n C circ) (inp : Fin numIn → F)
    (ω : FieldRand F n numIn numMul numOut) : Stage1View F n numMul :=
  let run := fieldRun circ C h0 adv inp ω
  let cp := corruptPrep C h0 (ω.keys h0) inp ω.prep
  let σ1 : Fin n → F := fun i =>
    AuthShare.checkResidual (ω.keys h0) ω.r1 (stage1Shares run) (stage1Opened run) i
  let σHat := adv.stage1Commit cp (onlineView run) ω.r1 (fun j => σ1 j)
  ⟨onlineView run, ω.r1, σ1, decide (∑ j : C, σHat j + ∑ i ∈ Cᶜ, σ1 i = 0)⟩

/-- Stage 2 (output opening with rushing corrupt output broadcasts, followed by a fresh
commit-and-open batch `MACCheck`), given the honest output shares, the honest residual
function and the honest output function. -/
def fieldStage2 {circ : ArithCircuit F numIn numMul numOut} {C : Finset (Fin n)}
    (adv : AdaptiveSPDZAdversary F n C circ) (cp : C → PartyPrep F numIn numMul)
    (st1 : Stage1View F n numMul) (r2 : Fin numOut → F) (sh : Fin numOut → Fin n → F)
    (σ2of : (Fin numOut → F) → Fin n → F) (outOf : (Fin numOut → F) → Fin numOut → F) :
    Option (Stage2View F n numOut) × Option (Fin numOut → F) :=
  if st1.acc1 then
    let yHat := adv.stage2OutShift cp st1 sh
    let y : Fin numOut → F := fun l => ∑ j : C, yHat j l + ∑ i ∈ Cᶜ, sh l i
    let σ2 := σ2of y
    let σHat := adv.stage2Commit cp st1 sh r2 (fun j => σ2 j)
    let acc2 := decide (∑ j : C, σHat j + ∑ i ∈ Cᶜ, σ2 i = 0)
    (some ⟨sh, r2, σ2, acc2⟩, if acc2 then some (outOf y) else none)
  else (none, none)

/-- Real execution of the two-stage SPDZ2 protocol on honest inputs `x`. -/
def spdz2Real (circ : ArithCircuit F numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)
    (x : Fin numIn → F) (adv : AdaptiveSPDZAdversary F n C circ)
    (ω : FieldRand F n numIn numMul numOut) : SPDZ2View F n C numIn numMul numOut :=
  let run := fieldRun circ C h0 adv x ω
  let cp := corruptPrep C h0 (ω.keys h0) x ω.prep
  let O := outputShares circ h0 (ω.keys h0) run
  let res := fieldStage2 adv cp (fieldStage1 circ C h0 adv x ω) ω.r2
    (fun l i => (O l).val i) (fun y i => AuthShare.checkResidual (ω.keys h0) ω.r2 O y i)
    (fun y => y)
  ⟨cp, fieldStage1 circ C h0 adv x ω, res.1, res.2⟩

/-- The simulator.  It receives only the ideal output `idealOut` (never the honest
inputs): it runs the protocol on dummy inputs `0`, and in Stage 2 programs the output
share and residual of `h0` to match `idealOut`. -/
def spdz2Sim (circ : ArithCircuit F numIn numMul numOut) (C : Finset (Fin n)) (h0 : Fin n)
    (adv : AdaptiveSPDZAdversary F n C circ) (idealOut : Fin numOut → F)
    (ω : FieldRand F n numIn numMul numOut) : SPDZ2View F n C numIn numMul numOut :=
  let run := fieldRun circ C h0 adv (fun _ => 0) ω
  let cp := corruptPrep C h0 (ω.keys h0) (fun _ => 0) ω.prep
  let O := outputShares circ h0 (ω.keys h0) run
  let sh : Fin numOut → Fin n → F := fun l i =>
    if i = h0 then idealOut l - ∑ i' ∈ univ.erase h0, (O l).val i' else (O l).val i
  let σ2of : (Fin numOut → F) → Fin n → F := fun y i =>
    if i = h0 then
      globalKey (ω.keys h0) * ∑ l, ω.r2 l * (idealOut l - y l) -
        ∑ i' ∈ univ.erase h0, AuthShare.checkResidual (ω.keys h0) ω.r2 O y i'
    else AuthShare.checkResidual (ω.keys h0) ω.r2 O y i
  let res := fieldStage2 adv cp (fieldStage1 circ C h0 adv (fun _ => 0) ω) ω.r2 sh σ2of
    (fun _ => idealOut)
  ⟨cp, fieldStage1 circ C h0 adv (fun _ => 0) ω, res.1, res.2⟩

/-! ### Single-batch variant (outputs opened before any MAC check) -/

/-- The circuit `(x_0, x_1) ↦ x_0 * x_1` with one multiplication gate. -/
def mulCircuit (F : Type*) [Field F] : ArithCircuit F 2 1 1 where
  left _ := ⟨0, fun j => if j.val = 0 then 1 else 0⟩
  right _ := ⟨0, fun j => if j.val = 1 then 1 else 0⟩
  out _ := ⟨0, fun j => if j.val = 2 then 1 else 0⟩

/-- Adversary of the single-batch protocol. -/
structure SingleBatchAdversary (F : Type*) (n : ℕ) (C : Finset (Fin n))
    {numIn numMul numOut : ℕ} (circ : ArithCircuit F numIn numMul numOut) where
  mulMask : MulMaskStrategy F n C numIn numMul
  outShift : (C → PartyPrep F numIn numMul) → OnlineView F n numMul →
    (Fin numOut → Fin n → F) → C → Fin numOut → F
  commit : (C → PartyPrep F numIn numMul) → OnlineView F n numMul →
    (Fin numOut → Fin n → F) → (Fin (2 * numMul) → F) → (Fin numOut → F) → (C → F) → C → F

/-- Joint view of the single-batch protocol. -/
structure SingleBatchView (F : Type*) (n : ℕ) (C : Finset (Fin n)) (numIn numMul numOut : ℕ) where
  corrupt : C → PartyPrep F numIn numMul
  online : OnlineView F n numMul
  outShares : Fin numOut → Fin n → F
  opened : Fin numOut → F
  r1 : Fin (2 * numMul) → F
  r2 : Fin numOut → F
  σ : Fin n → F
  acc : Bool
  output : Option (Fin numOut → F)
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} {C : Finset (Fin n)}
    {numIn numMul numOut : ℕ} : Fintype (SingleBatchView F n C numIn numMul numOut) :=
  derive_fintype% _

/-- Single-batch SPDZ: the output shares are opened *before* the (single, combined)
`MACCheck` on all opened masks and outputs. -/
def singleBatchReal (circ : ArithCircuit F numIn numMul numOut) (C : Finset (Fin n))
    (h0 : Fin n) (x : Fin numIn → F) (adv : SingleBatchAdversary F n C circ)
    (ω : FieldRand F n numIn numMul numOut) : SingleBatchView F n C numIn numMul numOut :=
  let αs := ω.keys h0
  let run := onlineRun circ C h0 adv.mulMask x αs ω.prep
  let cp := corruptPrep C h0 αs x ω.prep
  let O := outputShares circ h0 αs run
  let sh : Fin numOut → Fin n → F := fun l i => (O l).val i
  let yHat := adv.outShift cp (onlineView run) sh
  let y : Fin numOut → F := fun l => ∑ j : C, yHat j l + ∑ i ∈ Cᶜ, sh l i
  let σ : Fin n → F := fun i =>
    AuthShare.checkResidual αs ω.r1 (stage1Shares run) (stage1Opened run) i +
      AuthShare.checkResidual αs ω.r2 O y i
  let σHat := adv.commit cp (onlineView run) sh ω.r1 ω.r2 (fun j => σ j)
  let acc := decide (∑ j : C, σHat j + ∑ i ∈ Cᶜ, σ i = 0)
  ⟨cp, onlineView run, sh, y, ω.r1, ω.r2, σ, acc, if acc then some y else none⟩

/-- Selective-failure adversary: corrupt party `j0` adds `+1` to its `d`-broadcast at
every gate; otherwise all corrupt parties behave honestly. -/
def selectiveFailureAdv (F : Type*) [Field F] (n : ℕ) (C : Finset (Fin n)) (j0 : Fin n)
    {numIn numMul numOut : ℕ} (circ : ArithCircuit F numIn numMul numOut) :
    SingleBatchAdversary F n C circ where
  mulMask g _ hist j := ((hist g j).1 + if (j : Fin n) = j0 then 1 else 0, (hist g j).2)
  outShift _ _ sh j l := sh l j
  commit _ _ _ _ _ σ := σ

end Field

/-! ## SPDℤ2k over `ZMod (2^(k+s))`: two-stage adaptive rushing protocol -/

section Ring

variable {k s n numIn numMul numOut : ℕ}

/-- Reduction modulo `2^k` of the share ring. -/
def plaintextHom (k s : ℕ) : ZMod (2 ^ (k + s)) →+* ZMod (2 ^ k) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right k s)) (ZMod (2 ^ k))

/-- Lift of MAC keys / check weights from `ZMod (2^s)` into the share ring. -/
def liftKey (k s : ℕ) (a : ZMod (2 ^ s)) : ZMod (2 ^ (k + s)) := (a.val : ZMod (2 ^ (k + s)))

/-- Randomness of the SPDℤ2k execution: dealer randomness over `ZMod (2^(k+s))`, output
carry masks `r_l : ZMod (2^s)` with share coordinates of `[2^k · r_l]`, MAC key shares
`α_i : ZMod (2^s)` (with `α_h0` separate) and check weights `χ1`, `χ2`. -/
structure RingRand (k s n numIn numMul numOut : ℕ) where
  prep : Prep (ZMod (2 ^ (k + s))) n numIn numMul
  carry : Fin numOut → ZMod (2 ^ s)
  carryV : Fin numOut → Fin n → ZMod (2 ^ (k + s))
  carryM : Fin numOut → Fin n → ZMod (2 ^ (k + s))
  αRest : Fin n → ZMod (2 ^ s)
  αh0 : ZMod (2 ^ s)
  χ1 : Fin (2 * numMul) → ZMod (2 ^ s)
  χ2 : Fin numOut → ZMod (2 ^ s)
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {k s n numIn numMul numOut : ℕ} : Fintype (RingRand k s n numIn numMul numOut) :=
  derive_fintype% _

/-- MAC key shares lifted into the share ring. -/
def RingRand.keys (h0 : Fin n) (ω : RingRand k s n numIn numMul numOut) :
    Fin n → ZMod (2 ^ (k + s)) :=
  fun i => liftKey k s (if i = h0 then ω.αh0 else ω.αRest i)

/-- Corrupt data in SPDℤ2k: triple/input preprocessing and shares of the carry masks. -/
structure RingCorrupt (k s numIn numMul numOut : ℕ) where
  prep : PartyPrep (ZMod (2 ^ (k + s))) numIn numMul
  carryVal : Fin numOut → ZMod (2 ^ (k + s))
  carryMac : Fin numOut → ZMod (2 ^ (k + s))
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {k s numIn numMul numOut : ℕ} : Fintype (RingCorrupt k s numIn numMul numOut) :=
  derive_fintype% _

/-- Stage-1 part of the SPDℤ2k view. -/
structure RingStage1View (k s n numMul : ℕ) where
  online : OnlineView (ZMod (2 ^ (k + s))) n numMul
  χ1 : Fin (2 * numMul) → ZMod (2 ^ s)
  σ1 : Fin n → ZMod (2 ^ (k + s))
  acc1 : Bool
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {k s n numMul : ℕ} : Fintype (RingStage1View k s n numMul) := derive_fintype% _

/-- Stage-2 part of the SPDℤ2k view (masked output shares `y + 2^k r`). -/
structure RingStage2View (k s n numOut : ℕ) where
  outShares : Fin numOut → Fin n → ZMod (2 ^ (k + s))
  χ2 : Fin numOut → ZMod (2 ^ s)
  σ2 : Fin n → ZMod (2 ^ (k + s))
  acc2 : Bool
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {k s n numOut : ℕ} : Fintype (RingStage2View k s n numOut) := derive_fintype% _

/-- Complete joint view of SPDℤ2k. -/
structure SPDZ2kView (k s n : ℕ) (C : Finset (Fin n)) (numIn numMul numOut : ℕ) where
  corrupt : C → RingCorrupt k s numIn numMul numOut
  stage1 : RingStage1View k s n numMul
  stage2 : Option (RingStage2View k s n numOut)
  output : Option (Fin numOut → ZMod (2 ^ k))
deriving DecidableEq, Nonempty

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {k s n : ℕ} {C : Finset (Fin n)} {numIn numMul numOut : ℕ} :
    Fintype (SPDZ2kView k s n C numIn numMul numOut) := derive_fintype% _

/-- Rushing mask-broadcast strategy of the SPDℤ2k corrupt coalition at gate `g`: it sees
the coalition's *full* corrupt preprocessing (triple/input shares **and** the carry-mask
shares `carryVal`, `carryMac`) from gate `0` on, and the shares of rows `≤ g`. -/
abbrev RingMulMaskStrategy (k s n : ℕ) (C : Finset (Fin n)) (numIn numMul numOut : ℕ) :=
  (g : Fin numMul) → (C → RingCorrupt k s numIn numMul numOut) →
    (Fin numMul → Fin n → ZMod (2 ^ (k + s)) × ZMod (2 ^ (k + s))) →
    C → ZMod (2 ^ (k + s)) × ZMod (2 ^ (k + s))

/-- A two-stage adaptive rushing active adversary for SPDℤ2k. -/
structure AdaptiveSPDZ2kAdversary (k s n : ℕ) (C : Finset (Fin n))
    {numIn numMul numOut : ℕ} (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut) where
  mulMask : RingMulMaskStrategy k s n C numIn numMul numOut
  stage1Commit : (C → RingCorrupt k s numIn numMul numOut) →
    OnlineView (ZMod (2 ^ (k + s))) n numMul → (Fin (2 * numMul) → ZMod (2 ^ s)) →
    (C → ZMod (2 ^ (k + s))) → C → ZMod (2 ^ (k + s))
  stage2OutShift : (C → RingCorrupt k s numIn numMul numOut) → RingStage1View k s n numMul →
    (Fin numOut → Fin n → ZMod (2 ^ (k + s))) → C → Fin numOut → ZMod (2 ^ (k + s))
  stage2Commit : (C → RingCorrupt k s numIn numMul numOut) → RingStage1View k s n numMul →
    (Fin numOut → Fin n → ZMod (2 ^ (k + s))) → (Fin numOut → ZMod (2 ^ s)) →
    (C → ZMod (2 ^ (k + s))) → C → ZMod (2 ^ (k + s))

/-- Honest behaviour of the corrupt parties in SPDℤ2k. -/
def AdaptiveSPDZ2kAdversary.honest (k s n : ℕ) (C : Finset (Fin n))
    {numIn numMul numOut : ℕ} (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut) :
    AdaptiveSPDZ2kAdversary k s n C circ where
  mulMask g _ hist j := hist g j
  stage1Commit _ _ _ σ := σ
  stage2OutShift _ _ sh j l := sh l j
  stage2Commit _ _ _ _ σ := σ

/-- Authenticated carry masks `[2^k · r_l]`. -/
def carryShares (h0 : Fin n) (ω : RingRand k s n numIn numMul numOut) (l : Fin numOut) :
    AuthShare (ZMod (2 ^ (k + s))) n :=
  dealAuth h0 (globalKey (ω.keys h0)) (2 ^ k * liftKey k s (ω.carry l)) (ω.carryV l)
    (ω.carryM l)

/-- Corrupt data of an SPDℤ2k execution. -/
def ringCorrupt (C : Finset (Fin n)) (h0 : Fin n) (inp : Fin numIn → ZMod (2 ^ k))
    (ω : RingRand k s n numIn numMul numOut) : C → RingCorrupt k s numIn numMul numOut :=
  fun j => ⟨partyPrep h0 (ω.keys h0) (fun l => liftZMod k s (inp l)) ω.prep j,
    fun l => (carryShares h0 ω l).val j, fun l => (carryShares h0 ω l).mac j⟩

/-- The SPDℤ2k mask strategy as a generic online-phase strategy, with the full corrupt
data `cd` (including carry-mask shares) supplied to every gate. -/
def AdaptiveSPDZ2kAdversary.onlineMask {circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut}
    {C : Finset (Fin n)} (adv : AdaptiveSPDZ2kAdversary k s n C circ)
    (cd : C → RingCorrupt k s numIn numMul numOut) :
    MulMaskStrategy (ZMod (2 ^ (k + s))) n C numIn numMul :=
  fun g _ hist => adv.mulMask g cd hist

/-- Online run of SPDℤ2k on plaintext inputs `inp` (lifted to the share ring); the corrupt
mask broadcasts see the full corrupt data `ringCorrupt C h0 inp ω`. -/
def ringRun (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut) (C : Finset (Fin n))
    (h0 : Fin n) (adv : AdaptiveSPDZ2kAdversary k s n C circ) (inp : Fin numIn → ZMod (2 ^ k))
    (ω : RingRand k s n numIn numMul numOut) :
    Fin (numIn + numMul) → AuthShare (ZMod (2 ^ (k + s))) n × GateRec (ZMod (2 ^ (k + s))) n :=
  onlineRun (liftCircuit k s circ) C h0 (adv.onlineMask (ringCorrupt C h0 inp ω))
    (fun l => liftZMod k s (inp l)) (ω.keys h0) ω.prep

/-- Stage 1 of SPDℤ2k (online phase and ring batch `MACCheck` with weights `χ1`). -/
def ringStage1 (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut) (C : Finset (Fin n))
    (h0 : Fin n) (adv : AdaptiveSPDZ2kAdversary k s n C circ) (inp : Fin numIn → ZMod (2 ^ k))
    (ω : RingRand k s n numIn numMul numOut) : RingStage1View k s n numMul :=
  let run := ringRun circ C h0 adv inp ω
  let σ1 : Fin n → ZMod (2 ^ (k + s)) := fun i =>
    AuthShare.checkResidual (ω.keys h0) (fun m => liftKey k s (ω.χ1 m)) (stage1Shares run)
      (stage1Opened run) i
  let σHat := adv.stage1Commit (ringCorrupt C h0 inp ω) (onlineView run) ω.χ1 (fun j => σ1 j)
  ⟨onlineView run, ω.χ1, σ1, decide (∑ j : C, σHat j + ∑ i ∈ Cᶜ, σ1 i = 0)⟩

/-- Stage 2 of SPDℤ2k: opening of the carry-masked outputs and ring `MACCheck`. -/
def ringStage2 {circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut} {C : Finset (Fin n)}
    (adv : AdaptiveSPDZ2kAdversary k s n C circ) (cd : C → RingCorrupt k s numIn numMul numOut)
    (st1 : RingStage1View k s n numMul) (χ2 : Fin numOut → ZMod (2 ^ s))
    (sh : Fin numOut → Fin n → ZMod (2 ^ (k + s)))
    (σ2of : (Fin numOut → ZMod (2 ^ (k + s))) → Fin n → ZMod (2 ^ (k + s)))
    (outOf : (Fin numOut → ZMod (2 ^ (k + s))) → Fin numOut → ZMod (2 ^ k)) :
    Option (RingStage2View k s n numOut) × Option (Fin numOut → ZMod (2 ^ k)) :=
  if st1.acc1 then
    let yHat := adv.stage2OutShift cd st1 sh
    let y : Fin numOut → ZMod (2 ^ (k + s)) := fun l => ∑ j : C, yHat j l + ∑ i ∈ Cᶜ, sh l i
    let σ2 := σ2of y
    let σHat := adv.stage2Commit cd st1 sh χ2 (fun j => σ2 j)
    let acc2 := decide (∑ j : C, σHat j + ∑ i ∈ Cᶜ, σ2 i = 0)
    (some ⟨sh, χ2, σ2, acc2⟩, if acc2 then some (outOf y) else none)
  else (none, none)

/-- Real execution of SPDℤ2k on honest inputs `x`. -/
def spdz2kReal (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut) (C : Finset (Fin n))
    (h0 : Fin n) (x : Fin numIn → ZMod (2 ^ k)) (adv : AdaptiveSPDZ2kAdversary k s n C circ)
    (ω : RingRand k s n numIn numMul numOut) : SPDZ2kView k s n C numIn numMul numOut :=
  let run := ringRun circ C h0 adv x ω
  let αs := ω.keys h0
  let Y : Fin numOut → AuthShare (ZMod (2 ^ (k + s))) n := fun l =>
    AuthShare.add (outputShares (liftCircuit k s circ) h0 αs run l) (carryShares h0 ω l)
  let res := ringStage2 adv (ringCorrupt C h0 x ω) (ringStage1 circ C h0 adv x ω) ω.χ2
    (fun l i => (Y l).val i)
    (fun y i => AuthShare.checkResidual αs (fun l => liftKey k s (ω.χ2 l)) Y y i)
    (fun y l => plaintextHom k s (y l))
  ⟨ringCorrupt C h0 x ω, ringStage1 circ C h0 adv x ω, res.1, res.2⟩

/-- The SPDℤ2k simulator; it receives only `idealOut` (never the honest inputs). -/
def spdz2kSim (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut) (C : Finset (Fin n))
    (h0 : Fin n) (adv : AdaptiveSPDZ2kAdversary k s n C circ) (idealOut : Fin numOut → ZMod (2 ^ k))
    (ω : RingRand k s n numIn numMul numOut) : SPDZ2kView k s n C numIn numMul numOut :=
  let run := ringRun circ C h0 adv (fun _ => 0) ω
  let αs := ω.keys h0
  let Y : Fin numOut → AuthShare (ZMod (2 ^ (k + s))) n := fun l =>
    AuthShare.add (outputShares (liftCircuit k s circ) h0 αs run l) (carryShares h0 ω l)
  let target : Fin numOut → ZMod (2 ^ (k + s)) := fun l =>
    liftZMod k s (idealOut l) + 2 ^ k * liftKey k s (ω.carry l)
  let sh : Fin numOut → Fin n → ZMod (2 ^ (k + s)) := fun l i =>
    if i = h0 then target l - ∑ i' ∈ univ.erase h0, (Y l).val i' else (Y l).val i
  let χ2 : Fin numOut → ZMod (2 ^ (k + s)) := fun l => liftKey k s (ω.χ2 l)
  let σ2of : (Fin numOut → ZMod (2 ^ (k + s))) → Fin n → ZMod (2 ^ (k + s)) := fun y i =>
    if i = h0 then
      globalKey αs * ∑ l, χ2 l * (target l - y l) -
        ∑ i' ∈ univ.erase h0, AuthShare.checkResidual αs χ2 Y y i'
    else AuthShare.checkResidual αs χ2 Y y i
  let res := ringStage2 adv (ringCorrupt C h0 (fun _ => 0) ω)
    (ringStage1 circ C h0 adv (fun _ => 0) ω) ω.χ2 sh σ2of (fun _ => idealOut)
  ⟨ringCorrupt C h0 (fun _ => 0) ω, ringStage1 circ C h0 adv (fun _ => 0) ω, res.1, res.2⟩

end Ring

/-! ## Flagship theorems -/

/-- **Flagship 1 — two-stage adaptive active security of SPDZ2 over any finite field.**

For every finite field `F` (with `q = |F|`), every circuit, every corrupt coalition `C`
with an honest party `h0 ∉ C`, all honest inputs `x` and every two-stage gate-by-gate
adaptive rushing active adversary `adv`:
1. exact honest completeness (pointwise, hence with probability `1`);
2. a bijection `φ` of the randomness space with `Pr[Real(φ ω) ≠ Sim(ω)] ≤ (2q - 1)/q^2`;
3. total variation distance between the real and simulated joint views `≤ (2q - 1)/q^2`;
4. every distinguisher has advantage `≤ (2q - 1)/q^2`;
5. tightness: on `x_0 * x_1` with two parties, `C = {0}`, `h0 = 1` and inputs `![0, 1]`,
   some adversary attains total variation distance exactly `(2q - 1)/q^2`. -/
theorem spdz2_two_stage_adaptive_active_security {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n numIn numMul numOut : ℕ} (circ : ArithCircuit F numIn numMul numOut)
    (C : Finset (Fin n)) (h0 : Fin n) (hh0 : h0 ∉ C) (x : Fin numIn → F)
    (adv : AdaptiveSPDZAdversary F n C circ) :
    (∀ ω, (spdz2Real circ C h0 x (AdaptiveSPDZAdversary.honest F n C circ) ω).output =
        some (circ.eval x)) ∧
    FinProb.prob (fun ω => (spdz2Real circ C h0 x (AdaptiveSPDZAdversary.honest F n C circ)
        ω).output = some (circ.eval x)) = 1 ∧
    (∃ φ : FieldRand F n numIn numMul numOut ≃ FieldRand F n numIn numMul numOut,
      FinProb.prob (fun ω => spdz2Real circ C h0 x adv (φ ω) ≠
          spdz2Sim circ C h0 adv (circ.eval x) ω) ≤
        (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2) ∧
    FinProb.tvDist (spdz2Real circ C h0 x adv) (spdz2Sim circ C h0 adv (circ.eval x)) ≤
        (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 ∧
    (∀ D : SPDZ2View F n C numIn numMul numOut → Bool,
      |FinProb.prob (fun ω => D (spdz2Real circ C h0 x adv ω) = true) -
          FinProb.prob (fun ω => D (spdz2Sim circ C h0 adv (circ.eval x) ω) = true)| ≤
        (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2) ∧
    (∃ adv' : AdaptiveSPDZAdversary F 2 {0} (mulCircuit F),
      FinProb.tvDist (spdz2Real (mulCircuit F) {0} 1 ![0, 1] adv')
          (spdz2Sim (mulCircuit F) {0} 1 adv' ((mulCircuit F).eval ![0, 1])) =
        (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2) := by
  sorry

/-- **Flagship 2 — selective failure of single-batch SPDZ.**

If the outputs are opened before any MAC check, then on `x_0 * x_1` a corrupt party adding
`+1` to its share of the opened mask `d` makes the real views on `![0, a]` and `![0, b]`
(`a ≠ b`, same ideal output `![0]`) disjoint, so no simulator receiving only the ideal
output is within `1/2` of both; the late check aborts with probability exactly
`1 - (2q - 1)/q^2`. -/
theorem single_batch_selective_failure_separation {F : Type*} [Field F] [Fintype F]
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
  sorry

/-- **Flagship 3 — two-stage adaptive active security of SPDℤ2k over `ZMod (2^(k+s))`.**

For `k, s ≥ 1`, every circuit over `ZMod (2^k)`, every coalition `C` with an honest party
`h0 ∉ C`, all inputs `x` and every two-stage adaptive rushing active adversary:
1. exact honest completeness (pointwise, hence with probability `1`);
2. a bijection `φ` of the randomness space with
   `Pr[Real(φ ω) ≠ Sim(ω)] ≤ (s + 5) / (4 * 2^s)`;
3. total variation distance `≤ (s + 5) / (4 * 2^s)`;
4. every distinguisher has advantage `≤ (s + 5) / (4 * 2^s)`;
5. ring batch MAC soundness: a batch with a harmful error (nonzero modulo `2^k`) passes
   with probability `≤ (s + 5) / (4 * 2^s)` for every key-independent correction `f`;
6. for `s ≥ 2` this is strictly below the `(s + 1) / 2^s` bound of Cramer et al.;
7. the zero-divisor error `2^(k+s-1)` is invisible modulo `2^k` and passes a single
   MAC check with probability exactly `1 / 2`. -/
theorem spdz2k_two_stage_adaptive_active_security {k s n numIn numMul numOut : ℕ}
    (hk : 1 ≤ k) (hs : 1 ≤ s) (circ : ArithCircuit (ZMod (2 ^ k)) numIn numMul numOut)
    (C : Finset (Fin n)) (h0 : Fin n) (hh0 : h0 ∉ C) (x : Fin numIn → ZMod (2 ^ k))
    (adv : AdaptiveSPDZ2kAdversary k s n C circ) :
    (∀ ω, (spdz2kReal circ C h0 x (AdaptiveSPDZ2kAdversary.honest k s n C circ) ω).output =
        some (circ.eval x)) ∧
    FinProb.prob (fun ω => (spdz2kReal circ C h0 x (AdaptiveSPDZ2kAdversary.honest k s n C circ)
        ω).output = some (circ.eval x)) = 1 ∧
    (∃ φ : RingRand k s n numIn numMul numOut ≃ RingRand k s n numIn numMul numOut,
      FinProb.prob (fun ω => spdz2kReal circ C h0 x adv (φ ω) ≠
          spdz2kSim circ C h0 adv (circ.eval x) ω) ≤
        (s + 5 : ℚ) / (4 * (2 ^ s : ℚ))) ∧
    FinProb.tvDist (spdz2kReal circ C h0 x adv) (spdz2kSim circ C h0 adv (circ.eval x)) ≤
        (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) ∧
    (∀ D : SPDZ2kView k s n C numIn numMul numOut → Bool,
      |FinProb.prob (fun ω => D (spdz2kReal circ C h0 x adv ω) = true) -
          FinProb.prob (fun ω => D (spdz2kSim circ C h0 adv (circ.eval x) ω) = true)| ≤
        (s + 5 : ℚ) / (4 * (2 ^ s : ℚ))) ∧
    (∀ (m : ℕ) (A : ZMod (2 ^ (k + s))) (err : Fin m → ZMod (2 ^ (k + s))),
      (∃ j, plaintextHom k s (err j) ≠ 0) →
      ∀ f : (Fin m → ZMod (2 ^ s)) → ZMod (2 ^ (k + s)),
        FinProb.prob (fun p : ZMod (2 ^ s) × (Fin m → ZMod (2 ^ s)) =>
            ((p.1.cast : ZMod (2 ^ (k + s))) + A) *
              (∑ j, ((p.2 j).cast : ZMod (2 ^ (k + s))) * err j) + f p.2 = 0) ≤
          (s + 5 : ℚ) / (4 * (2 ^ s : ℚ))) ∧
    (2 ≤ s → (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) < (s + 1 : ℚ) / (2 ^ s : ℚ)) ∧
    (plaintextHom k s ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s))) = 0 ∧
      FinProb.prob (fun α : ZMod (2 ^ s) =>
        ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s))) * (α.cast : ZMod (2 ^ (k + s))) = 0) =
        1 / 2) := by
  sorry

end SPDZ
