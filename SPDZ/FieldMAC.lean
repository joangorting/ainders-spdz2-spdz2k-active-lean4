/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import SPDZ.FinProb
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.LinearCombination

/-!
# Exact counting bounds for batch MAC checks over finite fields

For a finite field `F` with `q = |F|`:

* `field_single_opening_card` : for `e ≠ 0`, exactly one key `a` satisfies `a * e + b = 0`.
* `field_linear_comb_zero_card` : for `δ ≠ 0`, the kernel of `r ↦ ∑ r k * δ k` has
  exactly `q ^ m / q` elements.
* `field_batch_mac_soundness` : for `δ ≠ 0` and an arbitrary adversarial correction
  `f r` chosen after seeing the weights `r` (but not the key), the forgery event
  `(a + A) * ⟨r, δ⟩ + f r = 0` has probability at most `(2q - 1) / q^2` over a uniform key
  `a` and uniform weights `r`.
* `field_batch_mac_tightness` : the bound is attained (with `f = 0`).
-/

@[expose] public section

namespace SPDZ

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A single opening with nonzero error is caught by all but exactly one key. -/
theorem field_single_opening_card (e b : F) (he : e ≠ 0) :
    (univ.filter (fun a : F => a * e + b = 0)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨-b / e, ?_⟩
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rw [eq_div_iff he, add_eq_zero_iff_eq_neg]

omit [Fintype F] [DecidableEq F] in
private theorem lin_add_single {m : ℕ} (δ : Fin m → F) (k0 : Fin m) (r : Fin m → F) (c : F) :
    ∑ k, (r + Pi.single k0 c : Fin m → F) k * δ k = ∑ k, r k * δ k + c * δ k0 := by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype F] [DecidableEq F] in
private theorem lin_sub_single {m : ℕ} (δ : Fin m → F) (k0 : Fin m) (r : Fin m → F) (c : F) :
    ∑ k, (r - Pi.single k0 c : Fin m → F) k * δ k = ∑ k, r k * δ k - c * δ k0 := by
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The kernel of a nonzero linear form on `F^m` has exactly `q^m / q` elements. -/
theorem field_linear_comb_zero_card {m : ℕ} (δ : Fin m → F) (hδ : δ ≠ 0) :
    (univ.filter (fun r : Fin m → F => ∑ k, r k * δ k = 0)).card * Fintype.card F =
      Fintype.card F ^ m := by
  obtain ⟨k0, hk0⟩ : ∃ k0, δ k0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hδ (funext h)
  let e : {r : Fin m → F // ∑ k, r k * δ k = 0} × F ≃ (Fin m → F) :=
    { toFun := fun p => p.1.1 + Pi.single k0 (p.2 / δ k0)
      invFun := fun r => (⟨r - Pi.single k0 ((∑ k, r k * δ k) / δ k0), by
          rw [lin_sub_single, div_mul_cancel₀ _ hk0, sub_self]⟩, ∑ k, r k * δ k)
      left_inv := by
        rintro ⟨⟨r, hr⟩, t⟩
        have ht : ∑ k, (r + Pi.single k0 (t / δ k0) : Fin m → F) k * δ k = t := by
          rw [lin_add_single, hr, div_mul_cancel₀ _ hk0, zero_add]
        refine Prod.ext (Subtype.ext ?_) ht
        show r + Pi.single k0 (t / δ k0) - Pi.single k0 ((∑ k, (r + Pi.single k0 (t / δ k0) :
          Fin m → F) k * δ k) / δ k0) = r
        rw [ht, add_sub_cancel_right]
      right_inv := by
        intro r
        simp only [sub_add_cancel] }
  have h := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at h
  exact h

/-- Exact number of keys satisfying a single (affine) MAC relation. -/
private theorem inner_count (e b A : F) :
    (∑ a : F, if (a + A) * e + b = 0 then (1 : ℚ) else 0) =
      if e = 0 then (if b = 0 then (Fintype.card F : ℚ) else 0) else 1 := by
  by_cases he : e = 0
  · subst he
    by_cases hb : b = 0
    · simp [hb]
    · simp [hb]
  · rw [ite_eq_right he, Finset.sum_boole]
    have : (univ.filter (fun a : F => (a + A) * e + b = 0)) =
        univ.filter (fun a : F => a * e + (A * e + b) = 0) := by
      apply Finset.filter_congr
      intro a _
      constructor <;> intro h <;> linear_combination h
    rw [this, field_single_opening_card _ _ he]
    simp

private theorem sum_kernel_indicator {m : ℕ} (δ : Fin m → F) :
    (∑ r : Fin m → F, if ∑ k, r k * δ k = 0 then (Fintype.card F : ℚ) else 1) =
      (Fintype.card F : ℚ) ^ m +
        ((Fintype.card F : ℚ) - 1) *
          ((univ.filter (fun r : Fin m → F => ∑ k, r k * δ k = 0)).card : ℚ) := by
  have : ∀ r : Fin m → F, (if ∑ k, r k * δ k = 0 then (Fintype.card F : ℚ) else 1) =
      1 + ((Fintype.card F : ℚ) - 1) * (if ∑ k, r k * δ k = 0 then 1 else 0) := by
    intro r; split_ifs <;> ring
  simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

private theorem final_arith (q N K : ℚ) (hq : 0 < q) (hN : 0 < N) (hK : K * q = N) :
    (N + (q - 1) * K) / (q * N) = (2 * q - 1) / q ^ 2 := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (q ^ 2 - q) * hK

private theorem batch_count {m : ℕ} (A : F) (δ : Fin m → F) (f : (Fin m → F) → F) :
    FinProb.prob (fun p : F × (Fin m → F) => (p.1 + A) * ∑ k, p.2 k * δ k + f p.2 = 0) =
      (∑ r : Fin m → F, if ∑ k, r k * δ k = 0 then (if f r = 0 then (Fintype.card F : ℚ) else 0)
        else 1) / ((Fintype.card F : ℚ) * (Fintype.card F : ℚ) ^ m) := by
  rw [FinProb.prob_eq_sum, Fintype.sum_prod_type, Finset.sum_comm, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun r _ => inner_count _ _ _

/-- **Batch MAC soundness over a finite field.**  For a nonzero error vector `δ` and an
arbitrary adversarial correction `f r` (which may depend on the public weights `r` but
not on the key), the probability over a uniform key share `a` and uniform weights `r`
that the batch check passes is at most `(2q - 1) / q^2`. -/
theorem field_batch_mac_soundness {m : ℕ} (A : F) (δ : Fin m → F) (hδ : δ ≠ 0)
    (f : (Fin m → F) → F) :
    FinProb.prob (fun p : F × (Fin m → F) => (p.1 + A) * ∑ k, p.2 k * δ k + f p.2 = 0) ≤
      (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 := by
  have hq : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [batch_count, ← final_arith (Fintype.card F : ℚ) ((Fintype.card F : ℚ) ^ m)
    ((univ.filter (fun r : Fin m → F => ∑ k, r k * δ k = 0)).card : ℚ) hq (by positivity)
    (by exact_mod_cast field_linear_comb_zero_card δ hδ), ← sum_kernel_indicator]
  gcongr with r
  split_ifs <;> simp

/-- **Tightness.**  With no adversarial correction the batch check passes with probability
exactly `(2q - 1) / q^2`, for every nonzero error vector. -/
theorem field_batch_mac_tightness {m : ℕ} (A : F) (δ : Fin m → F) (hδ : δ ≠ 0) :
    FinProb.prob (fun p : F × (Fin m → F) => (p.1 + A) * ∑ k, p.2 k * δ k = 0) =
      (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 := by
  have hq : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have h := batch_count A δ (fun _ => 0)
  simp only [add_zero, ite_true] at h
  rw [h, ← final_arith (Fintype.card F : ℚ) ((Fintype.card F : ℚ) ^ m)
    ((univ.filter (fun r : Fin m → F => ∑ k, r k * δ k = 0)).card : ℚ) hq (by positivity)
    (by exact_mod_cast field_linear_comb_zero_card δ hδ), ← sum_kernel_indicator]

/-- Tightness for a single erroneous entry. -/
theorem field_batch_mac_tightness_single {m : ℕ} (A : F) (k0 : Fin m) (c : F) (hc : c ≠ 0) :
    FinProb.prob (fun p : F × (Fin m → F) => (p.1 + A) * ∑ k, p.2 k * (Pi.single k0 c : Fin m → F) k = 0) =
      (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2 := by
  apply field_batch_mac_tightness
  intro h
  exact hc (by simpa using congrFun h k0)

end SPDZ
