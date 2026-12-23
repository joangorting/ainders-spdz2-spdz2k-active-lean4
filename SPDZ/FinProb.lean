/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import SPDZ.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform finite probability

Basic facts about `SPDZ.FinProb.prob`, `pmf` and `tvDist`: monotonicity, invariance
under equivalences, conditioning on product spaces, the finite coupling lemma
`tvDist_le_prob_ne`, the distinguisher bound `abs_prob_distinguish_le_tvDist` and the
disjoint-support lemma `tvDist_eq_one_of_disjoint`.
-/

@[expose] public section

namespace SPDZ.FinProb

open Finset

section Basic

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem card_pos_rat : (0 : ℚ) < (Fintype.card Ω : ℚ) := by
  exact_mod_cast Fintype.card_pos

omit [Nonempty Ω] in
theorem prob_eq_sum (P : Ω → Prop) [DecidablePred P] :
    prob P = (∑ ω, if P ω then (1 : ℚ) else 0) / (Fintype.card Ω : ℚ) := by
  unfold prob
  rw [Finset.sum_boole]

theorem prob_nonneg (P : Ω → Prop) [DecidablePred P] : 0 ≤ prob P := by
  unfold prob; positivity

theorem prob_le_one (P : Ω → Prop) [DecidablePred P] : prob P ≤ 1 := by
  unfold prob
  rw [div_le_one card_pos_rat]
  exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)

theorem prob_mono {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ ω, P ω → Q ω) : prob P ≤ prob Q := by
  unfold prob
  have hc : (univ.filter P).card ≤ (univ.filter Q).card :=
    Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact h x hx
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (le_of_lt card_pos_rat)

theorem prob_congr {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ ω, P ω ↔ Q ω) : prob P = prob Q :=
  le_antisymm (prob_mono fun ω => (h ω).1) (prob_mono fun ω => (h ω).2)

theorem prob_true : prob (fun _ : Ω => True) = 1 := by
  unfold prob
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ]
  exact div_self (ne_of_gt card_pos_rat)

omit [Nonempty Ω] in
theorem prob_false : prob (fun _ : Ω => False) = 0 := by
  unfold prob
  simp

theorem prob_eq_zero_of {P : Ω → Prop} [DecidablePred P] (h : ∀ ω, ¬ P ω) : prob P = 0 := by
  rw [prob_congr (Q := fun _ => False) (fun ω => iff_false_intro (h ω)), prob_false]

omit [Nonempty Ω] in
theorem prob_congr_equiv {Ω' : Type*} [Fintype Ω'] [Nonempty Ω'] (e : Ω' ≃ Ω)
    (P : Ω → Prop) [DecidablePred P] : prob (fun ω' => P (e ω')) = prob P := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun ω => if P ω then (1 : ℚ) else 0)

theorem prob_not (P : Ω → Prop) [DecidablePred P] : prob (fun ω => ¬ P ω) = 1 - prob P := by
  rw [prob_eq_sum, prob_eq_sum, eq_sub_iff_add_eq, ← add_div]
  have : ∀ ω, ((if ¬ P ω then (1 : ℚ) else 0) + if P ω then 1 else 0) = 1 := by
    intro ω; by_cases h : P ω <;> simp [h]
  rw [← Finset.sum_add_distrib]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (ne_of_gt card_pos_rat)

end Basic

section Product

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- Conditioning bound: if every section of an event in a product space has probability
at most `ε`, then so has the event. -/
theorem prob_prod_le (P : A × B → Prop) [DecidablePred P] (ε : ℚ)
    (h : ∀ a, prob (fun b => P (a, b)) ≤ ε) : prob P ≤ ε := by
  have hA := card_pos_rat (Ω := A)
  have hB := card_pos_rat (Ω := B)
  have key : prob P = (∑ a, prob (fun b => P (a, b))) / (Fintype.card A : ℚ) := by
    rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
    simp_rw [prob_eq_sum, ← Finset.sum_div]
    push_cast
    rw [div_div, mul_comm]
  rw [key, div_le_iff₀ hA]
  calc ∑ a, prob (fun b => P (a, b)) ≤ ∑ _a : A, ε := Finset.sum_le_sum fun a _ => h a
    _ = ε * (Fintype.card A : ℚ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

omit [Nonempty A] [Nonempty B] in
/-- A probability on a product space is the average of the probabilities of its sections. -/
theorem prob_prod_avg (P : A × B → Prop) [DecidablePred P] :
    prob P = (∑ a, prob (fun b => P (a, b))) / (Fintype.card A : ℚ) := by
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  simp_rw [prob_eq_sum, ← Finset.sum_div]
  push_cast
  rw [div_div, mul_comm]

omit [Nonempty B] in
/-- If every section of an event has probability exactly `ε`, so has the event. -/
theorem prob_prod_eq (P : A × B → Prop) [DecidablePred P] (ε : ℚ)
    (h : ∀ a, prob (fun b => P (a, b)) = ε) : prob P = ε := by
  have hA := card_pos_rat (Ω := A)
  rw [prob_prod_avg]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [Nonempty A] [Nonempty B] in
/-- Product rule for independent coordinates. -/
theorem prob_prod_mul (P : A → Prop) (Q : B → Prop) [DecidablePred P] [DecidablePred Q] :
    prob (fun p : A × B => P p.1 ∧ Q p.2) = prob P * prob Q := by
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have : ∀ a b, (if P a ∧ Q b then (1 : ℚ) else 0) =
      (if P a then (1 : ℚ) else 0) * (if Q b then 1 else 0) := by
    intro a b; by_cases hP : P a <;> by_cases hQ : Q b <;> simp [hP, hQ]
  simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul]
  push_cast
  rw [mul_div_mul_comm]

/-- Probability of an event depending only on the first coordinate. -/
theorem prob_fst (P : A → Prop) [DecidablePred P] :
    prob (fun p : A × B => P p.1) = prob P := by
  have h := prob_prod_mul (A := A) (B := B) P (fun _ => True)
  rw [prob_true, mul_one] at h
  rw [← h]
  exact prob_congr fun p => by simp

/-- Probability of an event depending only on the second coordinate. -/
theorem prob_snd (P : B → Prop) [DecidablePred P] :
    prob (fun p : A × B => P p.2) = prob P := by
  rw [← prob_congr_equiv (Equiv.prodComm B A) (fun p : A × B => P p.2)]
  exact prob_fst P

end Product

section TV

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem pmf_nonneg (f : Ω → V) (v : V) : 0 ≤ pmf f v := prob_nonneg _

omit [Nonempty Ω] in
/-- Probability of `Q ∘ f` as a sum of the point masses of `f`. -/
theorem prob_comp_eq_sum_pmf (f : Ω → V) (Q : V → Prop) [DecidablePred Q] :
    prob (fun ω => Q (f ω)) = ∑ v, if Q v then pmf f v else 0 := by
  unfold pmf
  simp_rw [prob_eq_sum]
  have hsplit : ∀ ω, (if Q (f ω) then (1 : ℚ) else 0) =
      ∑ v, if f ω = v then (if Q v then (1 : ℚ) else 0) else 0 := by
    intro ω
    rw [Finset.sum_ite_eq]
    simp
  have h2 : ∀ v, (if Q v then (∑ ω, if f ω = v then (1 : ℚ) else 0) else 0) =
      ∑ ω, if f ω = v then (if Q v then (1 : ℚ) else 0) else 0 := by
    intro v
    by_cases hQ : Q v
    · simp only [hQ, ite_true]
    · simp [hQ]
  have h3 : ∀ v, (if Q v then (∑ ω, if f ω = v then (1 : ℚ) else 0) / (Fintype.card Ω : ℚ)
      else 0) = (if Q v then (∑ ω, if f ω = v then (1 : ℚ) else 0) else 0) /
        (Fintype.card Ω : ℚ) := by
    intro v; split_ifs <;> simp
  simp_rw [h3, ← Finset.sum_div, h2]
  congr 1
  simp_rw [hsplit]
  exact Finset.sum_comm

theorem sum_pmf (f : Ω → V) : ∑ v, pmf f v = 1 := by
  have := prob_comp_eq_sum_pmf f (fun _ => True)
  simp only [ite_true] at this
  rw [← this, prob_true]

omit [Fintype V] [Nonempty Ω] in
/-- Point masses are invariant under reparametrisation of the sample space. -/
theorem pmf_congr_equiv {Ω' : Type*} [Fintype Ω'] [Nonempty Ω'] (e : Ω' ≃ Ω) (f : Ω → V)
    (v : V) : pmf (fun ω' => f (e ω')) v = pmf f v :=
  prob_congr_equiv e (fun ω => f ω = v)

end TV

section TVDist

variable {Ω₁ Ω₂ Ω₃ V : Type*} [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
  [Fintype Ω₃] [Nonempty Ω₃] [Fintype V] [DecidableEq V]

theorem tvDist_congr_left {Ω' : Type*} [Fintype Ω'] [Nonempty Ω'] (e : Ω' ≃ Ω₁)
    (f : Ω₁ → V) (g : Ω₂ → V) : tvDist (fun ω' => f (e ω')) g = tvDist f g := by
  unfold tvDist
  simp_rw [pmf_congr_equiv e f]

theorem tvDist_nonneg (f : Ω₁ → V) (g : Ω₂ → V) : 0 ≤ tvDist f g := by
  unfold tvDist
  have : 0 ≤ ∑ v : V, |pmf f v - pmf g v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

theorem tvDist_comm (f : Ω₁ → V) (g : Ω₂ → V) : tvDist f g = tvDist g f := by
  unfold tvDist
  simp_rw [abs_sub_comm (pmf f _)]

theorem tvDist_triangle (f : Ω₁ → V) (g : Ω₂ → V) (h : Ω₃ → V) :
    tvDist f h ≤ tvDist f g + tvDist g h := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  gcongr with v
  exact abs_sub_le _ _ _

private theorem sum_abs_indicator_diff (a b : V) :
    ∑ v, |(if a = v then (1 : ℚ) else 0) - (if b = v then 1 else 0)| =
      if a = b then 0 else 2 := by
  by_cases hab : a = b
  · subst hab; simp
  · have : ∀ v, |(if a = v then (1 : ℚ) else 0) - (if b = v then 1 else 0)| =
        (if a = v then (1 : ℚ) else 0) + (if b = v then 1 else 0) := by
      intro v
      by_cases ha : a = v <;> by_cases hb : b = v
      · exact absurd (ha.trans hb.symm) hab
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, hab, ite_false]
    norm_num

/-- **Finite coupling lemma**: the total variation distance of two random variables on the
same uniform space is at most the probability that they differ. -/
theorem tvDist_le_prob_ne (f g : Ω₁ → V) : tvDist f g ≤ prob (fun ω => f ω ≠ g ω) := by
  have hN := card_pos_rat (Ω := Ω₁)
  unfold tvDist pmf
  simp_rw [prob_eq_sum]
  have hpt : ∀ v, |(∑ ω, if f ω = v then (1 : ℚ) else 0) / (Fintype.card Ω₁ : ℚ) -
      (∑ ω, if g ω = v then (1 : ℚ) else 0) / (Fintype.card Ω₁ : ℚ)| ≤
      (∑ ω, |(if f ω = v then (1 : ℚ) else 0) - (if g ω = v then 1 else 0)|) /
        (Fintype.card Ω₁ : ℚ) := by
    intro v
    rw [← sub_div, abs_div, abs_of_pos hN, ← Finset.sum_sub_distrib]
    gcongr
    exact Finset.abs_sum_le_sum_abs _ _
  calc (1 / 2 : ℚ) * ∑ v, |(∑ ω, if f ω = v then (1 : ℚ) else 0) / (Fintype.card Ω₁ : ℚ) -
        (∑ ω, if g ω = v then (1 : ℚ) else 0) / (Fintype.card Ω₁ : ℚ)|
      ≤ (1 / 2 : ℚ) * ∑ v, (∑ ω, |(if f ω = v then (1 : ℚ) else 0) -
          (if g ω = v then 1 else 0)|) / (Fintype.card Ω₁ : ℚ) := by
        gcongr with v; exact hpt v
    _ = (∑ ω, if f ω ≠ g ω then (1 : ℚ) else 0) / (Fintype.card Ω₁ : ℚ) := by
        rw [← Finset.sum_div, Finset.sum_comm]
        simp_rw [sum_abs_indicator_diff]
        rw [mul_div_assoc', Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : f ω = g ω <;> simp [h]

/-- The advantage of every (unbounded) distinguisher is bounded by the total variation
distance. -/
theorem abs_prob_distinguish_le_tvDist (D : V → Bool) (f : Ω₁ → V) (g : Ω₂ → V) :
    |prob (fun ω => D (f ω) = true) - prob (fun ω => D (g ω) = true)| ≤ tvDist f g := by
  rw [prob_comp_eq_sum_pmf f (fun v => D v = true), prob_comp_eq_sum_pmf g (fun v => D v = true)]
  rw [← Finset.sum_sub_distrib]
  unfold tvDist
  have hsum : ∑ v, (pmf f v - pmf g v) = 0 := by
    rw [Finset.sum_sub_distrib, sum_pmf, sum_pmf, sub_self]
  have hup : ∀ v, ((if D v = true then pmf f v else 0) - (if D v = true then pmf g v else 0))
      ≤ (|pmf f v - pmf g v| + (pmf f v - pmf g v)) / 2 := by
    intro v
    have := le_abs_self (pmf f v - pmf g v)
    have := neg_abs_le (pmf f v - pmf g v)
    split_ifs <;> linarith
  have hlo : ∀ v, -((|pmf f v - pmf g v| - (pmf f v - pmf g v)) / 2) ≤
      ((if D v = true then pmf f v else 0) - (if D v = true then pmf g v else 0)) := by
    intro v
    have := neg_abs_le (pmf f v - pmf g v)
    have := le_abs_self (pmf f v - pmf g v)
    split_ifs <;> linarith
  rw [abs_le]
  constructor
  · have := Finset.sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => hlo v
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, hsum] at this
    linarith
  · have := Finset.sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => hup v
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum] at this
    linarith

/-- Two random variables with disjoint images are at total variation distance `1`. -/
theorem tvDist_eq_one_of_disjoint (f : Ω₁ → V) (g : Ω₂ → V)
    (h : ∀ ω₁ ω₂, f ω₁ ≠ g ω₂) : tvDist f g = 1 := by
  have hpt : ∀ v, |pmf f v - pmf g v| = pmf f v + pmf g v := by
    intro v
    by_cases hv : ∃ ω₂, g ω₂ = v
    · obtain ⟨ω₂, rfl⟩ := hv
      have : pmf f (g ω₂) = 0 := prob_eq_zero_of fun ω₁ => h ω₁ ω₂
      rw [this, zero_sub, zero_add, abs_neg, abs_of_nonneg (pmf_nonneg _ _)]
    · push Not at hv
      have : pmf g v = 0 := prob_eq_zero_of fun ω₂ => hv ω₂
      rw [this, sub_zero, add_zero, abs_of_nonneg (pmf_nonneg _ _)]
  unfold tvDist
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, sum_pmf, sum_pmf]
  norm_num

end TVDist

end SPDZ.FinProb
