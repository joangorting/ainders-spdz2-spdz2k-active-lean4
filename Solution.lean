/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import SPDZ.Defs
import SPDZ.Main

/-!
# Track DK14 solution: Aarhus SPDZ2 and SPDℤ2k active security

The three flagship theorems of `Challenge.lean`, with statements that mention only the
definitions of `SPDZ/Defs.lean`, proved by delegation to `SPDZ/Main.lean`.
-/

@[expose] public section

namespace SPDZ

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
        (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2) :=
  spdz2_two_stage_adaptive_active_security_proof circ C h0 hh0 x adv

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
        1 - (2 * Fintype.card F - 1 : ℚ) / (Fintype.card F : ℚ) ^ 2) :=
  single_batch_selective_failure_separation_proof C h0 hh0 j0 hj0 a b hab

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
        1 / 2) :=
  spdz2k_two_stage_adaptive_active_security_proof hk hs circ C h0 hh0 x adv

end SPDZ
