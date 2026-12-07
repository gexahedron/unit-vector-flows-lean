module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsPhysicalReadout
public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
import all JainFirst.Pairwise.NativeSelectedContinuationSectionTube

/-! Compact-open readback for the literal moving continuation chart from the
exact original raw tube, not a second choice of continuation data or weight. -/

@[expose] public noncomputable section

open Complex Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option pp.sorrySource true

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- The inverse physical taper is continuous on the actual compactified maps. -/
theorem continuous_planarGaugePullbackCenter :
    Continuous (planarGaugePullbackCenter (D := D) W forward) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let f : C(Square, Target) × Square → ℝ × Target :=
    fun p ↦ (-taperedGaugeClock forward p.2, p.1 p.2)
  have hc : Continuous f :=
    (((continuous_taperedGaugeClock forward).comp continuous_snd).neg.prodMk continuous_eval)
  exact (contMDiff_planarGaugeMotion W).continuous.comp hc

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis

local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

omit [IsManifold I ∞ M] in
/-- The exact inverse source-wise diffeomorphism preserves the same
compact-open physical readout of the original fibre coordinates. -/
theorem exists_gaugedContinuation_continuous_valueReadout
    (center : C(Square, M))
    (Raw S : SpatialStripTube I (M := M) δ planes)
    (g : ContinuationTubeGauge I (M := M))
    (hS : S = Raw.postcomposeContinuationGauge g)
    (pull : C(Square, M) → C(Square, M)) (hPull : Continuous pull)
    (hInverse : ∀ (u : C(Square, M)) q, g.action q (pull u q) = u q)
    (hReadback : ∃ (r : ℝ) (O : Set C(Square, M)), 0 < r ∧ IsOpen O ∧
      pull center ∈ O ∧
      ∃ read : O → (Point →ᵇ E), Continuous read ∧
        ∀ x ∈ Raw.region, ‖Raw.fullBoundedValue x‖ < r → ∀ hx : Raw.map x ∈ O,
          read ⟨Raw.map x,hx⟩ = Raw.fullBoundedValue x) :
    ∃ (r : ℝ) (O : Set C(Square, M)), 0 < r ∧ IsOpen O ∧ center ∈ O ∧
      ∃ read : O → (Point →ᵇ E), Continuous read ∧
        ∀ x ∈ S.region, ‖S.fullBoundedValue x‖ < r → ∀ hx : S.map x ∈ O,
          read ⟨S.map x,hx⟩ = S.fullBoundedValue x := by
  obtain ⟨r,O,hr,hO,hCenter,read,hRead,hEq⟩ := hReadback
  let toRaw (p : pull ⁻¹' O) : O := ⟨pull p.val,p.property⟩
  have hToRaw : Continuous toRaw := (hPull.comp continuous_subtype_val).subtype_mk _
  refine ⟨r, pull ⁻¹' O, hr, hO.preimage hPull, hCenter, read ∘ toRaw, hRead.comp hToRaw, ?_⟩
  intro x hx hrx hm
  have hx' : x ∈ Raw.region := by simpa only [hS, SpatialStripTube.postcomposeContinuationGauge_region] using hx
  have he : pull (S.map x) = Raw.map x := by
    apply ContinuousMap.ext
    intro q
    apply (g.action q).injective
    change g.action q (pull (S.map x) q) = g.action q (Raw.map x q)
    rw [hInverse, hS, SpatialStripTube.postcomposeContinuationGauge_map_apply]
  have hRawMem : Raw.map x ∈ O := by
    change pull (S.map x) ∈ O at hm
    rwa [he] at hm
  have hEq' : toRaw ⟨S.map x,hm⟩ = ⟨Raw.map x,hRawMem⟩ := Subtype.ext he
  have hval : Raw.fullBoundedValue x = S.fullBoundedValue x := by
    rw [hS]
    rfl
  have hr' : ‖Raw.fullBoundedValue x‖ < r := by
    rw [hval]
    exact hrx
  change read (toRaw ⟨S.map x,hm⟩) = S.fullBoundedValue x
  rw [hEq', hEq x hx' hr' hRawMem, hval]

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
