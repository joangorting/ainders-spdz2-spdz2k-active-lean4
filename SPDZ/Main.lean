/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import SPDZ.FieldTightness
public import SPDZ.RingProtocol

/-!
# The three flagship theorems, proved from the three pillars

* `spdz2_two_stage_adaptive_active_security_proof` from `SPDZ.FieldProtocol`
  (`spdz2_pillar1`) and `SPDZ.FieldTightness` (`spdz2_tvDist_tight`);
* `single_batch_selective_failure_separation_proof` from `SPDZ.SelectiveFailure`
  (`single_batch_pillar2`);
* `spdz2k_two_stage_adaptive_active_security_proof` from `SPDZ.RingProtocol`
  (`spdz2k_pillar3`) and `SPDZ.RingMAC` (`ring_batch_mac_soundness`).

The statements mention only the definitions of `SPDZ/Defs.lean`; the bijections and
bad events of the proofs appear only existentially.
-/

@[expose] public section

namespace SPDZ

theorem spdz2_two_stage_adaptive_active_security_proof {F : Type*} [Field F] [Fintype F]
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
  by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := spdz2_pillar1 circ C h0 hh0 x adv
  refine ⟨h1, h2, ⟨feistel circ C h0 adv hh0 x, ?_⟩, h5, h6,
    ⟨forgeAdv (mulCircuit F) {0} 0, spdz2_tvDist_tight F⟩⟩
  exact (FinProb.prob_mono fun ω hne => Classical.byContradiction fun hb => hne (h3 ω hb)).trans h4

theorem single_batch_selective_failure_separation_proof {F : Type*} [Field F] [Fintype F]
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
  single_batch_pillar2 C h0 hh0 j0 hj0 a b hab

theorem spdz2k_two_stage_adaptive_active_security_proof {k s n numIn numMul numOut : ℕ}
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
  by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := spdz2k_pillar3 hk hs circ C h0 hh0 x adv
  refine ⟨h1, h2, ⟨ringFeistel circ C h0 adv hh0 x, ?_⟩, h5, h6,
    fun m A err herr f => ring_batch_mac_soundness hk A err herr f, h7, h8⟩
  exact (FinProb.prob_mono fun ω hne => Classical.byContradiction fun hb => hne (h3 ω hb)).trans h4

end SPDZ
