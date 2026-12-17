module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTranslationField
public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.OpenPos
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# A point evaluation slice in the actual graph strip chart

A nonzero completed state has a nonzero continuous reading at an interior
point. For the native central translation, this reading is the physical
longitudinal tangent expressed in the actual tube frame.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Point)

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "W" => StripW1p δ planes 4

/-- A nonzero state can be normalized by a dual vector on one actual
interior value, using the injectivity of the completed Sobolev readout. -/
theorem exists_normalized_pointEvaluation (T : SpatialStripTube I (M := M) δ planes)
    (hδ : 0 ≤ δ) {orbit : W} (hOrbit : orbit ≠ 0) :
    ∃ z ∈ openStrip, ∃ ℓ : E →L[ℝ] ℝ, ℓ (T.fullBoundedValue orbit z) = 1 := by
  have hpoint : ∃ z ∈ openStrip, T.fullBoundedValue orbit z ≠ 0 := by
    by_contra! hNone
    apply hOrbit
    apply stripSobolevValue_injective δ hδ planes 4
    rw [_root_.map_zero]
    apply Lp.ext
    have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
    filter_upwards [T.fullBoundedValue_ae orbit, stripSobolevValue_ae δ hδ planes 4 orbit,
      ae_restrict_mem hopen.measurableSet, Lp.coeFn_zero E 4 ν] with z hread hvalue hz hzero
    exact hvalue.trans (hread.symm.trans ((hNone z hz).trans hzero.symm))
  obtain ⟨z, hz, hn⟩ := hpoint
  have hnorm := norm_ne_zero_iff.mpr hn
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℝ (T.fullBoundedValue orbit z) hnorm
  refine ⟨z, hz, ‖T.fullBoundedValue orbit z‖⁻¹ • ℓ, ?_⟩
  simp only [smul_apply, smul_eq_mul, hℓ, RCLike.ofReal_real_eq_id, id_eq, inv_mul_cancel₀ hnorm]

end JainFirst.NativeInterface.V2.SpatialStripTube

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))

/-- On the exact completed central orbit, the continuous value reader
recovers the true longitudinal tangent throughout the interior. -/
theorem roundGraphSpatialTranslationOrbit_readout (u : HeightGraphStripMap G X Y)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u)) {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := P) δ (roundGraphSpatialPlanes G φ u T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (orbit : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4)
    (hRaw : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0)))) :
    EqOn (S.fullBoundedValue orbit : Point → Fibre)
      (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) openStrip := by
  let ξ := roundGraphSpatialTranslationField G φ u T
  let w := fun z : Point ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
    (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))
  have hξ := contDiffOn_roundGraphSpatialTranslationField G φ u T
  have hPhys : EqOn ξ w openStrip := fun z hz ↦
    roundGraphSpatialTranslationField_eq_mfderiv G φ u T S hTube hz
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hread : (S.fullBoundedValue orbit : Point → Fibre) =ᵐ[ν] ξ := by
    filter_upwards [S.fullBoundedValue_ae orbit, hRaw, ae_restrict_mem hopen.measurableSet] with z hval hjet hz
    rw [hval, hjet]
    change Real.exp (-δ * |z.1|) • (Real.exp (δ * |z.1|) • w z) = ξ z
    rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul, hPhys hz]
  exact (Measure.eqOn_open_of_ae_eq hread hopen (S.fullBoundedValue orbit).continuous.continuousOn
      (hξ.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))).trans hPhys

/-- The same actual central orbit admits a normalized bounded slice given
by one physical evaluation. Both the point value and the normalized raw
completed jet use the original tube frame. -/
theorem exists_roundGraphSpatialTranslationOrbit_pointSlice (u : HeightGraphStripMap G X Y)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u)) {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := P) δ (roundGraphSpatialPlanes G φ u T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T) (hδ : 0 ≤ δ)
    (orbit : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4) (hOrbit : orbit ≠ 0)
    (hRaw : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0)))) :
    ∃ z ∈ openStrip, ∃ ℓ : Fibre →L[ℝ] ℝ,
      ℓ ((S.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) = 1 ∧
      (ℓ.comp ((BoundedContinuousFunction.evalCLM ℝ z).comp S.fullBoundedValue)) orbit = 1 := by
  obtain ⟨z, hz, ℓ, hℓ⟩ := S.exists_normalized_pointEvaluation hδ hOrbit
  refine ⟨z, hz, ℓ, ?_, hℓ⟩
  have he := roundGraphSpatialTranslationOrbit_readout G φ u T S hTube orbit hRaw hz
  exact (congrArg ℓ he).symm.trans hℓ

end JainFirst.Floer.V4

