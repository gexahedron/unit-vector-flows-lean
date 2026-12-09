module
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryCoefficientAlgebra
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointCoeffDomain
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal

public noncomputable section
open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear
open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "o" => (stripTransportMidpoint, stripTransportMidpoint)
variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Input" => NativeDiscScaledSpatialInput E
local notation "Square" => (ChordInterval × ChordInterval)

/-- The compact set used in the original scaled ordinary equation
keeps both connection jets and the source factor. Its definition
uses no reciprocal of the factor, so its closure may meet a=0. -/
theorem exists_nativeDisc_common_scaledFeature_compact_domain {s : Finset E}
    (u : MixedStageCompatibleCoreMap G s) (B : ℝ) :
    ∃ (r : ℝ) (K : Set Input), 0 < r ∧ IsCompact K ∧
      (∀ w : MixedStageCompatibleCoreMap G s,
        u.straightened axes o = w.straightened axes o →
        K ⊆ nativeDiscScaledSpatialPrimary (E := E) ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes w) ∧
      ∀ (w : MixedStageCompatibleCoreMap G s),
        u.straightened axes o = w.straightened axes o →
        ∀ (T : StripProductTransport (w.straightened axes)) (p : Square)
          (j₁ j₂ : Features) (b : ℝ) (v : Fibre),
          ‖j₁‖ ≤ B → ‖j₂‖ ≤ B → b ∈ Icc 0 1 → ‖v‖ ≤ r →
          (((mixedStageCompatibleCoreSpatialFeatures G axes w T p, (j₁,j₂)), b), v) ∈ K := by
  let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
  let : CompactSpace SO₃ := ⟨by
    let H := stiefelTwoHomeomorphSpecialOrthogonalGroup
    simpa only [image_univ, H.surjective.range_eq] using isCompact_univ.image H.continuous⟩
  let : CompactSpace ChordInterval := isCompact_iff_compactSpace.1 isCompact_Icc
  let Q := range (nativeDiscMidpointFeatures (u.straightened axes o))
  have hQ : IsCompact Q := isCompact_range (nativeDiscMidpointFeatures (u.straightened axes o)).continuous
  obtain ⟨U, R, -, hR, hRange, hDomain⟩ :=
    exists_nativeDiscMidpoint_compactBase_coefficientDomain G φ axes u
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let KP : Set Features := closedBall 0 B
  let K : Set Input := (((Q ×ˢ (KP ×ˢ KP)) ×ˢ Icc 0 1) ×ˢ closedBall 0 r)
  have hKP : IsCompact KP := isCompact_closedBall _ _
  refine ⟨r, K, hr, ((hQ.prod (hKP.prod hKP)).prod isCompact_Icc).prod (isCompact_closedBall _ _), ?_, ?_⟩
  · intro w hw q hq
    apply hDomain w hw
    exact ⟨hRange hq.1.1.1, closedBall_subset_ball (half_lt_self hR) hq.2⟩
  · intro w hw T p j₁ j₂ b v h₁ h₂ hb hv
    have hp := nativeDiscMidpointFeatures_actual G axes w T p
    rw [← hw] at hp
    exact ⟨⟨⟨⟨(p.2, T.rotations p), hp⟩,
      mem_closedBall_zero_iff.2 h₁, mem_closedBall_zero_iff.2 h₂⟩, hb⟩,
      mem_closedBall_zero_iff.2 hv⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_nativeDisc_common_scaledFeature_compact_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_nativeDisc_common_scaledFeature_compact_domain

end JainFirst.Unconditional.DiscNonlinear
