/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import SPDZ.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Algebra of authenticated shares

For an arbitrary commutative ring `R`, the local operations on authenticated shares
preserve the MAC relation `Valid α` and compute the expected secrets.  Beaver
multiplication preserves validity even for arbitrary (cheating) opened masks, and its
secret is `(a + dHat) * (b + eHat)`.  The MAC-check residuals sum to
`-α * ∑ k, r k * (o k - secret_k)`, which gives the universal zero-leakage identity for
the residual of any single party.
-/

@[expose] public section

namespace SPDZ

open Finset

variable {R : Type*} [CommRing R] {n : ℕ}

namespace AuthShare

/-! ### Linear operations -/

@[simp] theorem secret_add (x y : AuthShare R n) : (add x y).secret = x.secret + y.secret := by
  simp [secret, add, Finset.sum_add_distrib]

theorem valid_add {α : R} {x y : AuthShare R n} (hx : x.Valid α) (hy : y.Valid α) :
    (add x y).Valid α := by
  unfold Valid at *
  rw [secret_add]
  show ∑ i, (x.mac i + y.mac i) = _
  rw [Finset.sum_add_distrib, hx, hy]; ring

@[simp] theorem secret_neg (x : AuthShare R n) : (neg x).secret = -x.secret := by
  simp [secret, neg]

theorem valid_neg {α : R} {x : AuthShare R n} (hx : x.Valid α) : (neg x).Valid α := by
  unfold Valid at *
  rw [secret_neg]
  show ∑ i, -x.mac i = _
  rw [Finset.sum_neg_distrib, hx]; ring

@[simp] theorem secret_sub (x y : AuthShare R n) : (sub x y).secret = x.secret - y.secret := by
  simp [secret, sub, Finset.sum_sub_distrib]

theorem valid_sub {α : R} {x y : AuthShare R n} (hx : x.Valid α) (hy : y.Valid α) :
    (sub x y).Valid α := by
  unfold Valid at *
  rw [secret_sub]
  show ∑ i, (x.mac i - y.mac i) = _
  rw [Finset.sum_sub_distrib, hx, hy]; ring

@[simp] theorem secret_smul (c : R) (x : AuthShare R n) : (smul c x).secret = c * x.secret := by
  simp [secret, smul, Finset.mul_sum]

theorem valid_smul {α : R} (c : R) {x : AuthShare R n} (hx : x.Valid α) :
    (smul c x).Valid α := by
  unfold Valid at *
  rw [secret_smul]
  show ∑ i, c * x.mac i = _
  rw [← Finset.mul_sum, hx]; ring

@[simp] theorem secret_addConst (lead : Fin n) (αs : Fin n → R) (c : R) (x : AuthShare R n) :
    (addConst lead αs c x).secret = x.secret + c := by
  simp [secret, addConst, Finset.sum_add_distrib]

theorem valid_addConst (lead : Fin n) (αs : Fin n → R) (c : R) {x : AuthShare R n}
    (hx : x.Valid (globalKey αs)) : (addConst lead αs c x).Valid (globalKey αs) := by
  unfold Valid at *
  rw [secret_addConst]
  show ∑ i, (x.mac i + αs i * c) = _
  rw [Finset.sum_add_distrib, hx, ← Finset.sum_mul, globalKey]; ring

theorem secret_evalLinComb {k : ℕ} (lead : Fin n) (αs : Fin n → R) (L : LinComb R k)
    (S : Fin k → AuthShare R n) :
    (evalLinComb lead αs L S).secret = L.eval (fun j => (S j).secret) := by
  simp only [secret, evalLinComb, LinComb.eval, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem valid_evalLinComb {k : ℕ} (lead : Fin n) (αs : Fin n → R) (L : LinComb R k)
    (S : Fin k → AuthShare R n) (hS : ∀ j, (S j).Valid (globalKey αs)) :
    (evalLinComb lead αs L S).Valid (globalKey αs) := by
  unfold Valid
  rw [secret_evalLinComb]
  simp only [evalLinComb, LinComb.eval, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [mul_add, Finset.mul_sum, globalKey]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hS j, globalKey]
  ring

/-! ### Beaver multiplication -/

/-- The secret of a Beaver product, for arbitrary opened masks. -/
theorem beaverMul_secret (lead : Fin n) (αs : Fin n → R) (t : AuthTriple R n) (dHat eHat : R)
    (hc : t.c.secret = t.a.secret * t.b.secret) :
    (beaverMul lead αs t dHat eHat).secret = (t.a.secret + dHat) * (t.b.secret + eHat) := by
  unfold beaverMul
  rw [secret_addConst]
  simp only [secret, Finset.sum_add_distrib, ← Finset.mul_sum] at hc ⊢
  rw [hc]
  ring

/-- Beaver multiplication preserves the MAC relation, even for arbitrary (cheating)
opened masks `dHat`, `eHat`. -/
theorem beaverMul_valid (lead : Fin n) (αs : Fin n → R) (t : AuthTriple R n) (dHat eHat : R)
    (ha : t.a.Valid (globalKey αs)) (hb : t.b.Valid (globalKey αs))
    (hc : t.c.Valid (globalKey αs)) :
    (beaverMul lead αs t dHat eHat).Valid (globalKey αs) := by
  unfold beaverMul
  apply valid_addConst
  unfold Valid secret at *
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb, hc]
  ring

/-- Error propagation of Beaver multiplication: if the opened masks deviate from the
correct masks `x - a`, `y - b` by `δd`, `δe`, the product shares `(x + δd) * (y + δe)`. -/
theorem beaverMul_secret_error (lead : Fin n) (αs : Fin n → R) (t : AuthTriple R n)
    (x y : AuthShare R n) (δd δe : R) (hc : t.c.secret = t.a.secret * t.b.secret) :
    (beaverMul lead αs t (x.secret - t.a.secret + δd) (y.secret - t.b.secret + δe)).secret =
      (x.secret + δd) * (y.secret + δe) := by
  rw [beaverMul_secret lead αs t _ _ hc]
  ring

/-- Correctness of honest Beaver multiplication. -/
theorem beaverMul_secret_honest (lead : Fin n) (αs : Fin n → R) (t : AuthTriple R n)
    (x y : AuthShare R n) (hc : t.c.secret = t.a.secret * t.b.secret) :
    (beaverMul lead αs t (x.secret - t.a.secret) (y.secret - t.b.secret)).secret =
      x.secret * y.secret := by
  rw [beaverMul_secret lead αs t _ _ hc]
  ring

/-! ### MAC-check residuals -/

/-- The residuals of all parties sum to `-α` times the weighted opening error. -/
theorem sum_checkResidual {m : ℕ} (αs : Fin n → R) (r : Fin m → R) (S : Fin m → AuthShare R n)
    (o : Fin m → R) (hS : ∀ k, (S k).Valid (globalKey αs)) :
    ∑ i, checkResidual αs r S o i = -(globalKey αs * ∑ k, r k * (o k - (S k).secret)) := by
  unfold checkResidual
  rw [Finset.sum_comm]
  have : ∀ k, ∑ i, r k * ((S k).mac i - αs i * o k) =
      -(globalKey αs * (r k * (o k - (S k).secret))) := by
    intro k
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hS k, globalKey]
    ring
  simp_rw [this, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- The residual of a single party `h0` is determined by the residuals of all other
parties and the weighted opening error. -/
theorem checkResidual_h0_eq {m : ℕ} (αs : Fin n → R) (r : Fin m → R)
    (S : Fin m → AuthShare R n) (o : Fin m → R) (hS : ∀ k, (S k).Valid (globalKey αs))
    (h0 : Fin n) :
    checkResidual αs r S o h0 = -(globalKey αs * ∑ k, r k * (o k - (S k).secret)) -
      ∑ i ∈ univ.erase h0, checkResidual αs r S o i := by
  rw [← sum_checkResidual αs r S o hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ h0)]
  ring

/-- **Universal zero-leakage identity.**  If all opened values are correct, the residual of
`h0` is `-∑_{i ≠ h0} σ_i`, independently of the MAC key. -/
theorem checkResidual_h0_eq_of_correct {m : ℕ} (αs : Fin n → R) (r : Fin m → R)
    (S : Fin m → AuthShare R n) (o : Fin m → R) (hS : ∀ k, (S k).Valid (globalKey αs))
    (ho : ∀ k, o k = (S k).secret) (h0 : Fin n) :
    checkResidual αs r S o h0 = -∑ i ∈ univ.erase h0, checkResidual αs r S o i := by
  rw [checkResidual_h0_eq αs r S o hS h0]
  simp [ho]

end AuthShare

/-! ### Dealer -/

theorem sum_dealShare (h0 : Fin n) (s : R) (v : Fin n → R) : ∑ i, dealShare h0 s v i = s := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h0)]
  unfold dealShare
  rw [ite_eq_left rfl]
  rw [Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)]
  ring

theorem dealShare_of_ne {h0 i : Fin n} (s : R) (v : Fin n → R) (hi : i ≠ h0) :
    dealShare h0 s v i = v i := ite_eq_right hi

@[simp] theorem secret_dealAuth (h0 : Fin n) (α s : R) (v m : Fin n → R) :
    (dealAuth h0 α s v m).secret = s := sum_dealShare h0 s v

theorem valid_dealAuth (h0 : Fin n) (α s : R) (v m : Fin n → R) :
    (dealAuth h0 α s v m).Valid α := by
  unfold AuthShare.Valid
  rw [secret_dealAuth]
  exact sum_dealShare h0 _ m

end SPDZ
