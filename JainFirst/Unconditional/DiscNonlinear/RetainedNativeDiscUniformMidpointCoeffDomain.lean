module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointFibre
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal

/-! One open native coefficient neighbourhood before all face scales and
transport, at the literally same fixed unwound midpoint. -/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "o" => (stripTransportMidpoint, stripTransportMidpoint)

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "Rot" => (D → M₃)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => (ℝ × (Raw × Rot))

/-- The exact existing source fibre coefficient domains coincide whenever
the actual unwound midpoint does. This holds without any first-jet
comparisons and without selecting a new background. -/
theorem nativeDiscSpatialCoefficientDomain_eq_of_midpoint {s : Finset E}
    (u w : MixedStageCompatibleCoreMap G s)
    (h : u.straightened axes o = w.straightened axes o) :
    mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u =
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes w := by
  unfold mixedStageCompatibleCoreSpatialCoefficientDomain
  rw [nativeDiscSpatialAmbient_eq_of_midpoint G φ axes u (w := w) h]

/-- An open physical coefficient neighbourhood of the full compact
rotated midpoint range, with one positive cap for every matching row. -/
theorem exists_nativeDiscMidpoint_compactBase_coefficientDomain {s : Finset E}
    (u : MixedStageCompatibleCoreMap G s) :
    ∃ (U : Set Features) (r : ℝ), IsOpen U ∧ 0 < r ∧
      (range (nativeDiscMidpointFeatures (u.straightened axes o)) ⊆ U) ∧
      ∀ (w : MixedStageCompatibleCoreMap G s),
        u.straightened axes o = w.straightened axes o →
        U ×ˢ ball (0 : Fibre) r ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes w := by
  let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
  let : CompactSpace SO₃ := ⟨by
    let H := stiefelTwoHomeomorphSpecialOrthogonalGroup
    simpa only [image_univ, H.surjective.range_eq] using isCompact_univ.image H.continuous⟩
  let : CompactSpace ChordInterval := isCompact_iff_compactSpace.1 isCompact_Icc
  let p := u.straightened axes o
  let K := range (nativeDiscMidpointFeatures p)
  have hK : IsCompact K := isCompact_range (nativeDiscMidpointFeatures p).continuous
  have hMain : K ×ˢ {(0 : Fibre)} ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u := by
    rintro ⟨z, v⟩ ⟨⟨q, rfl⟩, hv⟩
    have hz : v = 0 := hv
    subst v
    change Injective (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes u)
        (nativeDiscMidpointFeatures p q, 0)) ∧
      mixedStageCompatibleCoreSpatialAmbient G φ axes u
        (nativeDiscMidpointFeatures p q, 0) ∈ sphereProductAmbientOpen D
    rw [← nativeDiscSpatialAmbient_actual G φ axes u]
    refine ⟨nativeDiscMidpointFibre_derivative_zero_injective G φ axes p q, ?_⟩
    rw [congrFun (nativeDiscSpatialAmbient_eq_midpointFibre G φ axes p q) 0]
    exact sphereProductInclusion_mem_ambientOpen D _
  obtain ⟨U, W, hU, hW, hKU, h0W, hProd⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u) hMain
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (h0W rfl))

  refine ⟨U, r, hU, hr, hKU, fun w hw ↦ ?_⟩
  rw [← nativeDiscSpatialCoefficientDomain_eq_of_midpoint G φ axes u w hw]
  exact fun b hb ↦ hProd ⟨hb.1, hball hb.2⟩

/-- One positive fibre bound serves the exact existing coefficient domain
for every original chart in a fixed-midpoint face family. -/
theorem exists_nativeDiscMidpoint_common_coefficientDomain {s : Finset E}
    (u : MixedStageCompatibleCoreMap G s) :
    ∃ (U : Set Features) (r : ℝ), IsOpen U ∧ 0 < r ∧
      ∀ (w : MixedStageCompatibleCoreMap G s),
        u.straightened axes o = w.straightened axes o →
        ∀ (T : StripProductTransport (w.straightened axes)),
          (range (mixedStageCompatibleCoreSpatialFeatures G axes w T) ⊆ U) ∧
          U ×ˢ ball (0 : Fibre) r ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes w := by
  obtain ⟨U, r, hU, hr, hKU, hProd⟩ :=
    exists_nativeDiscMidpoint_compactBase_coefficientDomain G φ axes u
  refine ⟨U, r, hU, hr, fun w hw T ↦ ⟨?_, hProd w hw⟩⟩
  rintro _ ⟨q, rfl⟩
  apply hKU
  have hq := nativeDiscMidpointFeatures_actual G axes w T q
  rw [← hw] at hq
  exact ⟨(q.2, T.rotations q), hq⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_nativeDiscMidpoint_common_coefficientDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_nativeDiscMidpoint_common_coefficientDomain

end JainFirst.Unconditional.DiscNonlinear
