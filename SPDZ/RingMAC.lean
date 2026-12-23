/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import SPDZ.FinProb
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Information-theoretic MACs over `ZMod (2^(k+s))` (SPDℤ2k)

MAC keys and check weights live in `ZMod (2^s)` and are embedded into the share ring
`ZMod (2^(k+s))` by `ZMod.cast` (the canonical representative in `[0, 2^s)`).  An error
`err` is *harmful* when it is nonzero modulo `2^k`, i.e. `plaintextHom k s err ≠ 0`.

* `ring_single_opening_card` : a single harmful opening is accepted by at most one key.
* `ring_key_count` : the dyadic key count
  `#{α | (α + A) * L + B = 0} ≤ 1 + ∑_{t < s} 2^t * [2^(k+t+1) ∣ L]`.
* `ring_batch_mac_soundness` : the random-linear-combination batch check with `m`
  weights accepts a harmful error vector with probability at most `(s + 5) / (4 * 2^s)`
  (Abel summation over the dyadic valuation of the combined error).
* `spdz2k_bound_lt_cramer` : this is strictly better than the `(s + 1) / 2^s` bound of
  Cramer–Damgård–Escudero–Scholl–Xing for `s ≥ 2`.
* `ring_zero_divisor_counterexample` : a nonzero error that vanishes modulo `2^k` passes
  a single opening with probability exactly `1 / 2`, so the restriction to harmful errors
  is necessary.
-/

@[expose] public section

namespace SPDZ

open Finset

/-! ## Dyadic arithmetic -/

/-- Dyadic cancellation: if `2^j ∣ d * e` and `2^(v+1) ∤ e` with `v ≤ j`, then
`2^(j - v) ∣ d`. -/
theorem two_pow_dvd_of_mul : ∀ (v j : ℕ) (d e : ℤ), (2 : ℤ) ^ j ∣ d * e →
    ¬ (2 : ℤ) ^ (v + 1) ∣ e → v ≤ j → (2 : ℤ) ^ (j - v) ∣ d := by
  intro v
  induction v with
  | zero =>
    intro j d e h he _
    have hc : IsCoprime ((2 : ℤ) ^ j) e :=
      IsCoprime.pow_left ((Prime.coprime_iff_not_dvd Int.prime_two).2 (by simpa using he))
    simpa using (IsCoprime.dvd_mul_right_iff hc).mp h
  | succ v ih =>
    intro j d e h he hvj
    by_cases h2 : (2 : ℤ) ∣ e
    · obtain ⟨e', rfl⟩ := h2
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h' : (2 : ℤ) ^ j' ∣ d * e' := by
        rw [pow_succ, show d * (2 * e') = d * e' * 2 by ring] at h
        exact (mul_dvd_mul_iff_right two_ne_zero).mp h
      have he' : ¬ (2 : ℤ) ^ (v + 1) ∣ e' := by
        intro hd
        apply he
        rw [pow_succ, mul_comm _ (2 : ℤ)]
        exact mul_dvd_mul_left 2 hd
      have := ih j' d e' h' he' (by omega)
      rwa [show j' + 1 - (v + 1) = j' - v by omega]
    · have hc : IsCoprime ((2 : ℤ) ^ j) e :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd Int.prime_two).2 h2)
      exact (pow_dvd_pow 2 (Nat.sub_le j (v + 1))).trans ((IsCoprime.dvd_mul_right_iff hc).mp h)

/-- A set of residues in `ZMod (2^s)` that are pairwise congruent modulo `2^r` has at most
`2^(s - r)` elements. -/
theorem card_le_of_dvd_sub {s r : ℕ} (S : Finset (ZMod (2 ^ s)))
    (hS : ∀ a ∈ S, ∀ b ∈ S, (2 : ℤ) ^ r ∣ (a.val : ℤ) - b.val) : S.card ≤ 2 ^ (s - r) := by
  rw [← card_range (2 ^ (s - r))]
  refine Finset.card_le_card_of_injOn (fun a => a.val / 2 ^ r) ?_ ?_
  · intro a _
    simp only [coe_range, Set.mem_Iio]
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc a.val < 2 ^ s := ZMod.val_lt a
      _ ≤ 2 ^ (s - r) * 2 ^ r := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro a ha b hb hab
    apply ZMod.val_injective
    have hm : b.val ≡ a.val [MOD 2 ^ r] := Nat.modEq_iff_dvd.2 (by push_cast; exact hS a ha b hb)
    have hab' : a.val / 2 ^ r = b.val / 2 ^ r := hab
    rw [← Nat.mod_add_div a.val (2 ^ r), ← Nat.mod_add_div b.val (2 ^ r), hab', hm]

/-- Transfer of a dyadic divisibility from a representative in `ℤ` to `ZMod.val`. -/
theorem dvd_val_iff_of_cast {K j : ℕ} (hj : j ≤ K) (x : ZMod (2 ^ K)) (z : ℤ)
    (hz : (z : ZMod (2 ^ K)) = x) : 2 ^ j ∣ x.val ↔ (2 : ℤ) ^ j ∣ z := by
  have h1 : ((2 ^ K : ℕ) : ℤ) ∣ z - (x.val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, hz]
    simp
  have h2 : (2 : ℤ) ^ j ∣ z - (x.val : ℤ) := by
    push_cast at h1
    exact (pow_dvd_pow 2 hj).trans h1
  rw [← Int.natCast_dvd_natCast]
  push_cast
  constructor
  · intro h; simpa using dvd_add h h2
  · intro h; simpa using dvd_sub h h2

/-- Reduction modulo `2^k` vanishes iff `2^k` divides the canonical representative. -/
theorem plaintextHom_eq_zero_iff (k s : ℕ) (x : ZMod (2 ^ (k + s))) :
    plaintextHom k s x = 0 ↔ 2 ^ k ∣ x.val := by
  unfold plaintextHom
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

theorem liftKey_eq_cast (k s : ℕ) (a : ZMod (2 ^ s)) :
    liftKey k s a = (a.cast : ZMod (2 ^ (k + s))) :=
  (ZMod.cast_eq_val a).symm

theorem geom_two : ∀ τ : ℕ, ∑ t ∈ range τ, 2 ^ t + 1 = 2 ^ τ
  | 0 => by simp
  | τ + 1 => by rw [sum_range_succ, pow_succ, ← geom_two τ]; ring

/-! ## Counting keys -/

/-- **Dyadic key count.**  For every combined error `L`, the number of keys
`α ∈ ZMod (2^s)` passing `(α + A) * L + B = 0` is at most
`1 + ∑_{t < s} 2^t * [2^(k+t+1) ∣ L]`, i.e. `2^τ` where `2^(k+τ)` is the part of the
`2`-adic valuation of `L` above `2^k` (capped at `s`). -/
theorem ring_key_count {k s : ℕ} (A L B : ZMod (2 ^ (k + s))) :
    (univ.filter (fun α : ZMod (2 ^ s) => ((α.cast : ZMod (2 ^ (k + s))) + A) * L + B = 0)).card
      ≤ 1 + ∑ t : Fin s, 2 ^ (t : ℕ) * (if 2 ^ (k + t + 1) ∣ L.val then 1 else 0) := by
  set τ := Nat.findGreatest (fun t => 2 ^ (k + t) ∣ L.val) s with hτ
  have hτs : τ ≤ s := Nat.findGreatest_le s
  have hind : ∀ t : ℕ, t < s → (2 ^ (k + t + 1) ∣ L.val ↔ t < τ) := by
    intro t ht
    constructor
    · intro hd
      by_contra hlt
      exact Nat.findGreatest_is_greatest (P := fun t => 2 ^ (k + t) ∣ L.val) (n := s)
        (k := t + 1) (by omega) (by omega) (by simpa [add_assoc] using hd)
    · intro hlt
      have hspec : 2 ^ (k + τ) ∣ L.val :=
        Nat.findGreatest_of_ne_zero (P := fun t => 2 ^ (k + t) ∣ L.val) (n := s) hτ.symm
          (by omega)
      exact (pow_dvd_pow 2 (by omega : k + t + 1 ≤ k + τ)).trans hspec
  have hsum : ∑ t : Fin s, 2 ^ (t : ℕ) * (if 2 ^ (k + t + 1) ∣ L.val then 1 else 0) =
      ∑ t ∈ range τ, 2 ^ t := by
    rw [Fin.sum_univ_eq_sum_range (fun t => 2 ^ t * if 2 ^ (k + t + 1) ∣ L.val then 1 else 0) s]
    rw [Finset.sum_congr rfl fun t ht => by
      rw [mul_ite, mul_one, mul_zero, if_congr (hind t (mem_range.1 ht)) rfl rfl]]
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [mem_filter, mem_range]
    omega
  rw [hsum, Nat.add_comm 1, geom_two]
  by_cases hτ' : τ = s
  · rw [hτ']
    calc _ ≤ (univ : Finset (ZMod (2 ^ s))).card := card_le_card (filter_subset _ _)
      _ = 2 ^ s := by rw [card_univ, ZMod.card]
  · have hL : ¬ (2 : ℤ) ^ (k + τ + 1) ∣ (L.val : ℤ) := by
      intro h
      have : 2 ^ (k + τ + 1) ∣ L.val := by exact_mod_cast h
      exact absurd ((hind τ (by omega)).1 this) (lt_irrefl _)
    have := card_le_of_dvd_sub (r := s - τ)
      (univ.filter (fun α : ZMod (2 ^ s) => ((α.cast : ZMod (2 ^ (k + s))) + A) * L + B = 0))
      (by
        intro a ha b hb
        simp only [mem_filter, mem_univ, true_and] at ha hb
        have hz : (((a.val : ℤ) - b.val) * L.val : ℤ) = (0 : ZMod (2 ^ (k + s))) := by
          push_cast
          rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.natCast_zmod_val]
          linear_combination ha - hb
        have h0 := (dvd_val_iff_of_cast le_rfl (0 : ZMod (2 ^ (k + s))) _ hz).1 (by simp)
        have := two_pow_dvd_of_mul (k + τ) (k + s) _ _ h0 hL (by omega)
        rwa [show k + s - (k + τ) = s - τ by omega] at this)
    rwa [show s - (s - τ) = τ by omega] at this

/-- **Single opening.**  A harmful error (`plaintextHom k s err ≠ 0`) is accepted by at
most one MAC key, hence with probability at most `1 / 2^s`. -/
theorem ring_single_opening_card {k s : ℕ} (err : ZMod (2 ^ (k + s)))
    (herr : plaintextHom k s err ≠ 0) (δ : ZMod (2 ^ (k + s))) :
    (univ.filter (fun α : ZMod (2 ^ s) => err * (α.cast : ZMod (2 ^ (k + s))) = δ)).card ≤ 1 := by
  have h := ring_key_count (k := k) (s := s) 0 err (-δ)
  have hnd : ∀ t : Fin s, ¬ 2 ^ (k + (t : ℕ) + 1) ∣ err.val := by
    intro t hd
    exact herr ((plaintextHom_eq_zero_iff k s err).2
      ((pow_dvd_pow 2 (by omega : k ≤ k + t + 1)).trans hd))
  simp only [hnd, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero] at h
  convert h using 2
  ext α
  simp only [mem_filter, mem_univ, true_and]
  constructor <;> intro h' <;> linear_combination h'

theorem ring_single_opening_prob {k s : ℕ} (err : ZMod (2 ^ (k + s)))
    (herr : plaintextHom k s err ≠ 0) (δ : ZMod (2 ^ (k + s))) :
    FinProb.prob (fun α : ZMod (2 ^ s) => err * (α.cast : ZMod (2 ^ (k + s))) = δ) ≤
      1 / (2 ^ s : ℚ) := by
  unfold FinProb.prob
  rw [ZMod.card]
  push_cast
  gcongr
  exact_mod_cast ring_single_opening_card err herr δ

/-! ## Counting weights -/

/-- For a harmful coordinate `e` (`2^k ∤ e`, `k ≥ 1`), the number of weights `a` with
`2^(k+t+1) ∣ a * e + R` is at most `2^(s - (t + 2))`. -/
theorem ring_coord_count {k s : ℕ} (hk : 1 ≤ k) (e R : ZMod (2 ^ (k + s)))
    (he : ¬ 2 ^ k ∣ e.val) (t : ℕ) (ht : t < s) :
    (univ.filter (fun a : ZMod (2 ^ s) =>
      2 ^ (k + t + 1) ∣ ((a.cast : ZMod (2 ^ (k + s))) * e + R).val)).card ≤ 2 ^ (s - (t + 2)) := by
  apply card_le_of_dvd_sub
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have hz : ∀ c : ZMod (2 ^ s), (((c.val : ℤ) * e.val + R.val : ℤ) : ZMod (2 ^ (k + s))) =
      (c.cast : ZMod (2 ^ (k + s))) * e + R := by
    intro c
    push_cast
    rw [ZMod.natCast_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have ha' := (dvd_val_iff_of_cast (by omega) _ _ (hz a)).1 ha
  have hb' := (dvd_val_iff_of_cast (by omega) _ _ (hz b)).1 hb
  have hd : (2 : ℤ) ^ (k + t + 1) ∣ ((a.val : ℤ) - b.val) * e.val := by
    have := dvd_sub ha' hb'
    convert this using 1
    ring
  have he' : ¬ (2 : ℤ) ^ (k - 1 + 1) ∣ (e.val : ℤ) := by
    rw [Nat.sub_add_cancel hk]
    intro h
    exact he (by exact_mod_cast h)
  have := two_pow_dvd_of_mul (k - 1) (k + t + 1) _ _ hd he' (by omega)
  rwa [show k + t + 1 - (k - 1) = t + 2 by omega] at this

/-- Resampling one coordinate of a weight vector. -/
def updateEquiv {m : ℕ} {X : Type*} (j0 : Fin m) :
    (Fin m → X) × X ≃ (Fin m → X) × X where
  toFun p := (Function.update p.1 j0 p.2, p.1 j0)
  invFun p := (Function.update p.1 j0 p.2, p.1 j0)
  left_inv p := by
    obtain ⟨χ, a⟩ := p
    simp
  right_inv p := by
    obtain ⟨χ, a⟩ := p
    simp

/-- Probability over the weights that the combined error is divisible by `2^(k+t+1)`. -/
theorem ring_prob_dvd_le {k s m : ℕ} (hk : 1 ≤ k) (err : Fin m → ZMod (2 ^ (k + s)))
    (j0 : Fin m) (hj0 : ¬ 2 ^ k ∣ (err j0).val) (t : ℕ) (ht : t < s) :
    FinProb.prob (fun χ : Fin m → ZMod (2 ^ s) =>
        2 ^ (k + t + 1) ∣ (∑ j, ((χ j).cast : ZMod (2 ^ (k + s))) * err j).val) ≤
      (2 ^ (s - (t + 2)) : ℚ) / 2 ^ s := by
  set P : (Fin m → ZMod (2 ^ s)) → Prop := fun χ =>
    2 ^ (k + t + 1) ∣ (∑ j, ((χ j).cast : ZMod (2 ^ (k + s))) * err j).val
  have h1 : FinProb.prob P = FinProb.prob (fun q : (Fin m → ZMod (2 ^ s)) × ZMod (2 ^ s) =>
      P (updateEquiv j0 q).1) := by
    rw [FinProb.prob_congr_equiv (updateEquiv j0) (fun q => P q.1)]
    exact (FinProb.prob_fst P).symm
  rw [h1]
  apply FinProb.prob_prod_le
  intro χ
  have hsplit : ∀ a : ZMod (2 ^ s),
      (∑ j, ((Function.update χ j0 a j).cast : ZMod (2 ^ (k + s))) * err j) =
        (a.cast : ZMod (2 ^ (k + s))) * err j0 +
          ∑ j ∈ univ.erase j0, ((χ j).cast : ZMod (2 ^ (k + s))) * err j := by
    intro a
    rw [← Finset.add_sum_erase _ _ (mem_univ j0), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  show FinProb.prob (fun a => P (Function.update χ j0 a)) ≤ _
  simp only [P, hsplit]
  unfold FinProb.prob
  rw [ZMod.card]
  push_cast
  gcongr
  exact_mod_cast ring_coord_count hk (err j0) _ hj0 t ht

/-- `4 * ∑_{t < s} 2^t * 2^(s - (t + 2)) ≤ (s + 1) * 2^s`. -/
theorem abel_sum_le : ∀ s : ℕ,
    4 * ∑ t ∈ range s, 2 ^ t * 2 ^ (s - (t + 2)) ≤ (s + 1) * 2 ^ s
  | 0 => by simp
  | s + 1 => by
    rw [sum_range_succ, show s + 1 - (s + 2) = 0 by omega, pow_zero, mul_one, mul_add]
    have hterm : ∀ t ∈ range s, 2 ^ t * 2 ^ (s + 1 - (t + 2)) * 4 = 2 ^ (s + 1) := by
      intro t ht
      have ht' := mem_range.1 ht
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
      congr 1
      omega
    have h1 : 4 * ∑ t ∈ range s, 2 ^ t * 2 ^ (s + 1 - (t + 2)) = s * 2 ^ (s + 1) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun t ht => (mul_comm _ _).trans (hterm t ht),
        Finset.sum_const, card_range, smul_eq_mul]
    rw [h1, pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℕ) < 2) s]

/-! ## Batch soundness -/

/-- **Batch MAC soundness over `ZMod (2^(k+s))`.**  Let `err` be an error vector with
at least one harmful entry (`plaintextHom k s (err j) ≠ 0`) and let `f` be an arbitrary
adversarial correction depending on the public weights but not on the key.  Then over a
uniform key share `α ∈ ZMod (2^s)` and uniform weights `χ ∈ ZMod (2^s)^m`,

`Pr[(α + A) * ∑ j, χ j * err j + f χ = 0] ≤ (s + 5) / (4 * 2^s)`. -/
theorem ring_batch_mac_soundness {k s m : ℕ} (hk : 1 ≤ k) (A : ZMod (2 ^ (k + s)))
    (err : Fin m → ZMod (2 ^ (k + s))) (herr : ∃ j, plaintextHom k s (err j) ≠ 0)
    (f : (Fin m → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    FinProb.prob (fun p : ZMod (2 ^ s) × (Fin m → ZMod (2 ^ s)) =>
        ((p.1.cast : ZMod (2 ^ (k + s))) + A) * (∑ j, ((p.2 j).cast : ZMod (2 ^ (k + s))) * err j)
          + f p.2 = 0) ≤
      (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) := by
  obtain ⟨j0, hj0⟩ := herr
  have hj0' : ¬ 2 ^ k ∣ (err j0).val := fun h => hj0 ((plaintextHom_eq_zero_iff k s _).2 h)
  set N : ℚ := 2 ^ s with hN
  have hNpos : 0 < N := by positivity
  set M : ℚ := (Fintype.card (Fin m → ZMod (2 ^ s)) : ℚ) with hM
  have hMpos : 0 < M := FinProb.card_pos_rat
  let L : (Fin m → ZMod (2 ^ s)) → ZMod (2 ^ (k + s)) := fun χ =>
    ∑ j, ((χ j).cast : ZMod (2 ^ (k + s))) * err j
  let ind : Fin s → (Fin m → ZMod (2 ^ s)) → ℚ := fun t χ =>
    if 2 ^ (k + (t : ℕ) + 1) ∣ (L χ).val then 1 else 0
  -- 1. condition on the weights
  have h1 : FinProb.prob (fun p : ZMod (2 ^ s) × (Fin m → ZMod (2 ^ s)) =>
        ((p.1.cast : ZMod (2 ^ (k + s))) + A) * L p.2 + f p.2 = 0) =
      (∑ χ, FinProb.prob (fun α : ZMod (2 ^ s) =>
        ((α.cast : ZMod (2 ^ (k + s))) + A) * L χ + f χ = 0)) / M := by
    rw [← FinProb.prob_congr_equiv (Equiv.prodComm _ _), FinProb.prob_prod_avg]
    rfl
  -- 2. the key count for fixed weights
  have h2 : ∀ χ, FinProb.prob (fun α : ZMod (2 ^ s) =>
      ((α.cast : ZMod (2 ^ (k + s))) + A) * L χ + f χ = 0) ≤
        (1 + ∑ t : Fin s, (2 : ℚ) ^ (t : ℕ) * ind t χ) / N := by
    intro χ
    unfold FinProb.prob
    rw [ZMod.card]
    have := ring_key_count (k := k) (s := s) A (L χ) (f χ)
    have hc : ((univ.filter (fun α : ZMod (2 ^ s) =>
        ((α.cast : ZMod (2 ^ (k + s))) + A) * L χ + f χ = 0)).card : ℚ) ≤
        1 + ∑ t : Fin s, (2 : ℚ) ^ (t : ℕ) * ind t χ := by
      have := (Nat.cast_le (α := ℚ)).2 this
      push_cast at this
      simpa [ind, Nat.cast_ite] using this
    push_cast
    exact div_le_div_of_nonneg_right hc hNpos.le
  -- 3. the weight count
  have h3 : ∀ t : Fin s, ∑ χ, ind t χ ≤ M * (2 ^ (s - ((t : ℕ) + 2)) : ℚ) / N := by
    intro t
    have := ring_prob_dvd_le hk err j0 hj0' t t.isLt
    rw [FinProb.prob_eq_sum] at this
    rw [mul_div_assoc]
    rw [div_le_iff₀ hMpos] at this
    simpa [ind, L, mul_comm] using this
  -- 4. the Abel sum
  have h5 : 4 * ∑ t : Fin s, (2 : ℚ) ^ (t : ℕ) * 2 ^ (s - ((t : ℕ) + 2)) ≤ (s + 1) * N := by
    have := abel_sum_le s
    rw [← Fin.sum_univ_eq_sum_range (fun t => 2 ^ t * 2 ^ (s - (t + 2))) s] at this
    have := (Nat.cast_le (α := ℚ)).2 this
    push_cast at this
    exact this
  -- 5. combine
  rw [h1]
  calc (∑ χ, FinProb.prob (fun α : ZMod (2 ^ s) =>
          ((α.cast : ZMod (2 ^ (k + s))) + A) * L χ + f χ = 0)) / M
      ≤ (∑ χ, (1 + ∑ t : Fin s, (2 : ℚ) ^ (t : ℕ) * ind t χ) / N) / M := by
        gcongr with χ; exact h2 χ
    _ = (M + ∑ t : Fin s, (2 : ℚ) ^ (t : ℕ) * ∑ χ, ind t χ) / (N * M) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_comm]
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [div_div]
    _ ≤ (M + ∑ t : Fin s, (2 : ℚ) ^ (t : ℕ) * (M * (2 ^ (s - ((t : ℕ) + 2)) : ℚ) / N)) /
          (N * M) := by
        gcongr with t; exact h3 t
    _ = (1 + (∑ t : Fin s, (2 : ℚ) ^ (t : ℕ) * 2 ^ (s - ((t : ℕ) + 2))) / N) / N := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        have : ∑ t : Fin s, (2 : ℚ) ^ (t : ℕ) * (M * (2 ^ (s - ((t : ℕ) + 2)) : ℚ) / N) =
            M / N * ∑ t : Fin s, (2 : ℚ) ^ (t : ℕ) * 2 ^ (s - ((t : ℕ) + 2)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [this]
        field_simp
    _ ≤ (s + 5 : ℚ) / (4 * N) := by
        rw [div_le_div_iff₀ hNpos (by positivity)]
        have : (1 + (∑ t : Fin s, (2 : ℚ) ^ (t : ℕ) * 2 ^ (s - ((t : ℕ) + 2))) / N) * (4 * N) =
            4 * N + 4 * ∑ t : Fin s, (2 : ℚ) ^ (t : ℕ) * 2 ^ (s - ((t : ℕ) + 2)) := by
          field_simp
        rw [this]
        nlinarith

/-- The SPDℤ2k batch bound `(s + 5) / (4 * 2^s)` is strictly smaller than the
`(s + 1) / 2^s` bound of Cramer et al. for `s ≥ 2`. -/
theorem spdz2k_bound_lt_cramer {s : ℕ} (hs : 2 ≤ s) :
    (s + 5 : ℚ) / (4 * (2 ^ s : ℚ)) < (s + 1 : ℚ) / (2 ^ s : ℚ) := by
  have hN : (0 : ℚ) < 2 ^ s := by positivity
  have hs' : (2 : ℚ) ≤ s := by exact_mod_cast hs
  rw [div_lt_div_iff₀ (by positivity) hN]
  nlinarith

/-! ## Zero divisors -/

/-- **Zero-divisor counterexample.**  The error `e = 2^(k+s-1)` vanishes modulo `2^k`
(so it does not change the plaintext), and it passes a single MAC check with probability
exactly `1 / 2`: over `ZMod (2^(k+s))` no `2^(-s)`-type bound can hold for errors that are
not harmful. -/
theorem ring_zero_divisor_counterexample {k s : ℕ} (hs : 1 ≤ s) :
    let e : ZMod (2 ^ (k + s)) := ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s)))
    plaintextHom k s e = 0 ∧
      FinProb.prob (fun α : ZMod (2 ^ s) => e * (α.cast : ZMod (2 ^ (k + s))) = 0) = 1 / 2 := by
  intro e
  have hP : ∀ α : ZMod (2 ^ s), e * (α.cast : ZMod (2 ^ (k + s))) = 0 ↔ 2 ∣ α.val := by
    intro α
    rw [ZMod.cast_eq_val]
    show ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s))) * (α.val : ZMod (2 ^ (k + s))) = 0 ↔ _
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    rw [show 2 ^ (k + s) = 2 ^ (k + s - 1) * 2 by rw [← pow_succ]; congr 1; omega]
    exact Nat.mul_dvd_mul_iff_left (by positivity)
  refine ⟨?_, ?_⟩
  · rw [plaintextHom_eq_zero_iff]
    show 2 ^ k ∣ ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s))).val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
    exact pow_dvd_pow 2 (by omega)
  · have h2 : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
    have h1 : 1 < 2 ^ s := Nat.one_lt_two_pow (by omega)
    have hshift : ∀ α : ZMod (2 ^ s), 2 ∣ (α + 1).val ↔ ¬ 2 ∣ α.val := by
      intro α
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1, Nat.dvd_mod_iff h2]
      omega
    have hsym : FinProb.prob (fun α : ZMod (2 ^ s) => 2 ∣ α.val) =
        FinProb.prob (fun α : ZMod (2 ^ s) => ¬ 2 ∣ α.val) := by
      rw [← FinProb.prob_congr_equiv (Equiv.addRight (1 : ZMod (2 ^ s)))]
      exact FinProb.prob_congr fun α => hshift α
    rw [FinProb.prob_congr hP]
    rw [FinProb.prob_not] at hsym
    linarith

end SPDZ
