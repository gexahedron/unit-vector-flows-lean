module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
public import JainFirst.PaperFaithful.Pearl2.RoundUnaryWitnessTransport
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase
import all TauCeti.Geometry.Manifold.Morse.Stable.Transversality

/-! A single explicit adapted trine datum and its actual Morse and one-disc carriers. -/

public noncomputable section

open Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "p" k => trineShearMorsePoint k
local notation "e" => trineShearCoordinates

@[expose] def trineAdaptiveField (q : TrineLevel) : TangentSpace 𝕀 q :=
  VectorField.mpullback 𝕀 𝕀 e adaptiveField q

theorem trineAdaptiveField_adapted :
    IsAdaptedPseudoGradient trineShearMorseFunction trineAdaptiveField :=
  adapted_mpullback adaptiveField_adapted e

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "Ψ" => trineShearMorseField_adapted.flow

theorem trineAdaptiveFlow_coordinates (t : ℝ) (q : TrineLevel) :
    adaptiveFlow t (e q) = e (Φ t q) :=
  flow_apply trineAdaptiveField_adapted adaptiveField_adapted e
    (trineShearCoordinates.mfderiv_apply_mpullback (by simp) adaptiveField) t q

theorem trineAdaptive_same_stable (k : Fin 4) (q : TrineLevel) :
    q ∈ (Φ).stableSet (p k) ↔ q ∈ (Ψ).stableSet (p k) := by
  have h := preimage_stable trineAdaptiveField_adapted adaptiveField_adapted e
    (trineShearCoordinates.mfderiv_apply_mpullback (by simp) adaptiveField) (p k)
  rw [← h, mem_preimage, trineShearCoordinates_point]
  exact (adaptiveFlow_same_stable k (e q)).trans
    (FirstUnaryBreaks.stable_iff_projective k q).symm

theorem trineAdaptive_same_unstable (k : Fin 4) (q : TrineLevel) :
    q ∈ (Φ).unstableSet (p k) ↔ q ∈ (Ψ).unstableSet (p k) := by
  have h := preimage_unstable trineAdaptiveField_adapted adaptiveField_adapted e
    (trineShearCoordinates.mfderiv_apply_mpullback (by simp) adaptiveField) (p k)
  rw [← h, mem_preimage, trineShearCoordinates_point]
  exact (adaptiveFlow_same_unstable k (e q)).trans
    (TopUnary.trine_unstable_iff k q).symm

private theorem stable_eq_of_critical {q : TrineLevel}
    (h : q ∈ criticalPoints 𝕀 trineShearMorseFunction) : (Φ).stableSet q = (Ψ).stableSet q := by
  rw [trineShearMorseFunction_criticalPoints] at h
  obtain ⟨k, rfl⟩ := h
  exact Set.ext (trineAdaptive_same_stable k)

private theorem unstable_eq_of_critical {q : TrineLevel}
    (h : q ∈ criticalPoints 𝕀 trineShearMorseFunction) : (Φ).unstableSet q = (Ψ).unstableSet q := by
  rw [trineShearMorseFunction_criticalPoints] at h
  obtain ⟨k, rfl⟩ := h
  exact Set.ext (trineAdaptive_same_unstable k)

theorem trineAdaptiveField_morseSmale : trineAdaptiveField_adapted.IsMorseSmale := by
  intro a b q ha hb hq
  have hu := unstable_eq_of_critical (mem_criticalPoints_iff_mfderiv_eq_zero.2 ha)
  have hs := stable_eq_of_critical (mem_criticalPoints_iff_mfderiv_eq_zero.2 hb)
  rw [hu, hs] at hq ⊢
  exact trineShearMorseField_isMorseSmale ha hb hq

theorem trineAdaptive_morseTrajectorySlice {a b : TrineLevel}
    (ha : a ∈ criticalPoints 𝕀 trineShearMorseFunction)
    (hb : b ∈ criticalPoints 𝕀 trineShearMorseFunction) :
    trineAdaptiveField_adapted.morseTrajectorySlice a b =
      trineShearMorseField_adapted.morseTrajectorySlice a b := by
  ext q
  rw [IsAdaptedPseudoGradient.mem_morseTrajectorySlice,
    IsAdaptedPseudoGradient.mem_morseTrajectorySlice, unstable_eq_of_critical ha,
    stable_eq_of_critical hb]

theorem trineAdaptive_morseBoundary_zero :
    trineAdaptiveField_morseSmale.morseBoundary trineShearMorseFunction_isMorse = 0 := by
  have hEq : trineAdaptiveField_morseSmale.morseBoundary trineShearMorseFunction_isMorse =
      trineShearMorseField_isMorseSmale.morseBoundary trineShearMorseFunction_isMorse := by
    classical
    apply LinearMap.ext
    intro c
    apply Finsupp.ext
    intro b
    rw [IsAdaptedPseudoGradient.IsMorseSmale.morseBoundary_apply,
      IsAdaptedPseudoGradient.IsMorseSmale.morseBoundary_apply]
    congr 1
    funext a d
    by_cases h : manifoldMorseIndex 𝕀 trineShearMorseFunction a =
        manifoldMorseIndex 𝕀 trineShearMorseFunction b + 1
    · rw [trineAdaptiveField_morseSmale.morseBoundaryCoeff_eq_ncard _ h,
        trineShearMorseField_isMorseSmale.morseBoundaryCoeff_eq_ncard _ h,
        trineAdaptive_morseTrajectorySlice a.property b.property]
    · rw [trineAdaptiveField_morseSmale.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one _ h,
        trineShearMorseField_isMorseSmale.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one _ h]
  exact hEq.trans trineShearMorseField_morseBoundary_zero

/-- The actual chosen replacement datum has each previously counted Maslov-two carrier,
with the same ordered marked disc and class and with its own complete half-trajectories. -/
def trineAdaptiveMaslovTwoEquiv (i z : Fin 4) (h : i.val = z.val + 1) :
    {a : RoundUnary.SingleFor trineAdaptiveField i z // trineRelativeMaslov a.disc.relClass = 2} ≃
      RoundUnary.RigidFibre i z :=
  RoundUnary.maslovTwoOfFlagsEquiv trineAdaptiveField_adapted
    trineAdaptive_same_stable trineAdaptive_same_unstable i z h

theorem trineAdaptiveMaslovTwoEquiv_class {i z : Fin 4} (h : i.val = z.val + 1)
    (a : {a : RoundUnary.SingleFor trineAdaptiveField i z // trineRelativeMaslov a.disc.relClass = 2}) :
    (trineAdaptiveMaslovTwoEquiv i z h a).2.val.relClass = a.val.disc.relClass :=
  RoundUnary.maslovTwoOfFlagsEquiv_class trineAdaptiveField_adapted
    trineAdaptive_same_stable trineAdaptive_same_unstable h a

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
