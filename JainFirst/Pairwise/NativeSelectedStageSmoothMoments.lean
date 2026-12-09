module

public import JainFirst.Analysis.SmoothShiftObservationIntegral
public import JainFirst.Pairwise.NativeSelectedStagePhaseKernel
public import JainFirst.Pairwise.NativeSelectedStageActualWeightedInverse
public import JainFirst.Floer.V4.PairExistence.SpatialStripAveragedSlice
public import JainFirst.Native.StripLocalPhaseQuotient
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all Mathlib.Basic.Real.Basic

/-! Joint smooth physical moments in the unchanged retained section. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageSmooth

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise.NativeSelectedStageQuotient

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square,Pt)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "ds" => ((1,0) : Point)

local instance smoothMomentsExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance smoothMomentsManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

section Data

variable {G φ}

/-- A physical observation reads the given linear functional on a local
window of the SAME section, and its original physical shifts depend
jointly C∞ on shift and ambient completed state. -/
structure PhysicalMoment {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (slice : StripW1p δ C.planes 4 →L[ℝ] ℝ) where
  observation : Maps → ℝ
  window : Set (StripW1p δ C.planes 4)
  window_open : IsOpen window
  window_zero : (0 : StripW1p δ C.planes 4) ∈ window
  window_region : window ⊆ C.chart.region
  observation_zero : observation u.map = 0
  reads_linear : ∀ b ∈ window, observation (C.chart.map b) = slice b
  shifted_smooth : ContDiffOn ℝ ∞
    (fun q : ℝ × StripW1p δ C.planes 4 ↦ observation (compactStripShift q.1 (C.chart.map q.2)))
    (ball (0 : ℝ) 1 ×ˢ C.chart.region)

end Data

/-- Every compact interior averaged test admits an actual physical
observation with JOINT all-orders smooth shifted moments. -/
theorem exists_physicalMoment {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hSupp : tsupport β ⊆ Floer.openStrip) (ℓ : Fibre →L[ℝ] ℝ) :
    Nonempty (PhysicalMoment C
      ((SpatialStripTube.averagedValueFunctional β hβ.continuous hβc ℓ).comp C.tube.fullBoundedValue)) := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let feature := mixedStageCompatibleCoreSpatialFeatures G axes m C.frame
  let η : C(Point,Square) := ⟨fun z ↦ (stripParameter z.1,chordParameter z.2),
    (continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩
  let χ : Point →ᵇ Features := (BoundedContinuousFunction.mkOfCompact feature).compContinuous η
  let physical := mixedStageCompatibleCoreSpatialAmbient G φ axes m
  obtain ⟨ρ,U,Q,hρ,hU,hFeat,hQ,_,hRecover⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes m C.frame (half_pos C.tube.radius_pos)
  obtain ⟨K,hK,hKS,hKQ⟩ := exists_phaseKernel G φ C β hβ hSupp ℓ hρ U hU hFeat Q hQ
  let observation (f : Maps) := stripShiftIntegral K ds (ι ∘ stripMap f) 0
  let incl : C(Pt,Ambient) := ⟨ι,(sphereProductInclusion_contMDiff D).continuous⟩
  let O : Set Maps := incl.comp ⁻¹' ball (incl.comp u.map) (ρ / 2)
  have hO : IsOpen O := isOpen_ball.preimage (ContinuousMap.continuous_postcomp incl)
  let N := C.chart.region ∩ C.chart.map ⁻¹' O
  have hN : IsOpen N := C.tube.continuousOn_map.isOpen_inter_preimage C.tube.region_isOpen hO
  have hN₀ : (0 : StripW1p δ C.planes 4) ∈ N := by
    refine ⟨C.tube.zero_mem_region,?_⟩
    change C.chart.map 0 ∈ O
    rw [C.chart_centre.2.1]
    exact mem_ball_self (half_pos hρ)
  have hRead (b : StripW1p δ C.planes 4) (hb : b ∈ N) :
      observation (C.chart.map b) =
        ((SpatialStripTube.averagedValueFunctional β hβ.continuous hβc ℓ).comp
          C.tube.fullBoundedValue) b := by
    simp only [observation,stripShiftIntegral,zero_smul,add_zero,ContinuousLinearMap.comp_apply,
      SpatialStripTube.averagedValueFunctional_apply]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    have hNear : ‖ι (C.chart.map b (η z)) - ι (u.map (η z))‖ < ρ / 2 := by
      have hh := (ContinuousMap.dist_apply_le_dist
        (f := incl.comp (C.chart.map b)) (g := incl.comp u.map) (η z)).trans_lt (mem_ball.mp hb.2)
      change dist (ι (C.chart.map b (η z))) (ι (u.map (η z))) < ρ / 2 at hh
      simpa only [dist_eq_norm] using hh
    let x := Q (feature (η z),ι (C.chart.map b (η z)) - ι (u.map (η z)))
    have hx : x ∈ ball (0 : Fibre) C.tube.radius :=
      ball_subset_ball (half_le_self C.tube.radius_pos.le) (hRecover (η z) (C.chart.map b (η z))
        (hNear.trans (half_lt_self hρ))).1
    have hy : C.tube.fullBoundedValue b z ∈ ball (0 : Fibre) C.tube.radius := by
      rw [C.tube.fullBoundedValue_apply]
      exact C.tube.value_ball hb.1 _
    have hxTube : C.tube.tube (z,x) = C.chart.map b (η z) := by
      rw [← C.tube.compactTube_pullback,C.compactTube_eq]
      exact (hRecover (η z) (C.chart.map b (η z)) (hNear.trans (half_lt_self hρ))).2
    have hyTube : C.tube.tube (z,C.tube.fullBoundedValue b z) = C.chart.map b (η z) := by
      rw [← C.tube.compactTube_pullback,C.tube.fullBoundedValue_apply,
        ← C.tube.compactValues_pullback b hb.1 z]
      rfl
    have hValue : x = C.tube.fullBoundedValue b z :=
      C.tube.tube_injective z hx hy (hxTube.trans hyTube.symm)
    change K (z,ι (C.chart.map b (η z))) = β z * ℓ (C.tube.fullBoundedValue b z)
    rw [hKQ z _ hNear]
    change β z * ℓ x = _
    rw [hValue]
  have hAmbient (b : StripW1p δ C.planes 4) (hb : b ∈ C.chart.region) (z : Point) :
      ι (stripMap (C.chart.map b) z) = physical (χ z,C.tube.fullBoundedValue b z) := by
    have h := congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ axes m C.frame (η z))
      (C.tube.fullBoundedValue b z)
    have hValues : C.tube.compactValues b (η z) = C.tube.fullBoundedValue b z :=
      C.tube.compactValues_pullback b hb z
    have hMap := congrArg (fun y ↦ ι (C.tube.compactTube (η z,y))) hValues
    change ι (C.tube.compactTube (η z,C.tube.compactValues b (η z))) =
      physical (feature (η z),C.tube.fullBoundedValue b z)
    refine hMap.trans ?_
    rw [C.compactTube_eq]
    exact h.symm
  have hFormal := contDiffOn_raw_shiftObservationIntegral χ C.tube.fullBoundedValue physical
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m) K hK (tsupport β) hβc hKS ds
  have hEq (q : ℝ × StripW1p δ C.planes 4) (hb : q.2 ∈ C.chart.region) :
      observation (compactStripShift q.1 (C.chart.map q.2)) =
        ∫ z, K (z - q.1 • ds,physical (χ z,C.tube.fullBoundedValue q.2 z)) := by
    change stripShiftIntegral K ds (ι ∘ stripMap (compactStripShift q.1 (C.chart.map q.2))) 0 = _
    rw [← stripShiftIntegral_compactStripShift ι K (C.chart.map q.2) q.1,stripShiftIntegral_eq]
    exact integral_congr_ae (ae_of_all _ (fun z ↦ congrArg (fun y ↦ K (z-q.1 • ds,y)) (hAmbient q.2 hb z)))
  have hRestricted : ContDiffOn ℝ ∞
      (fun q : ℝ × StripW1p δ C.planes 4 ↦
        ∫ z, K (z-q.1 • ds,physical (χ z,C.tube.fullBoundedValue q.2 z)))
      (ball (0 : ℝ) 1 ×ˢ C.chart.region) :=
    hFormal.mono (fun _ hq ↦ ⟨hq.1,mem_univ _⟩)
  have hSmooth : ContDiffOn ℝ ∞
      (fun q : ℝ × StripW1p δ C.planes 4 ↦ observation (compactStripShift q.1 (C.chart.map q.2)))
      (ball (0 : ℝ) 1 ×ˢ C.chart.region) :=
    hRestricted.congr (fun q hq ↦ hEq q hq.2)
  refine ⟨⟨observation,N,hN,hN₀,inter_subset_left,?_,hRead,hSmooth⟩⟩
  have h := hRead 0 hN₀
  rw [C.chart_centre.2.1] at h
  exact h.trans ((SpatialStripTube.averagedValueFunctional β hβ.continuous hβc ℓ).comp
    C.tube.fullBoundedValue).map_zero

end JainFirst.Pairwise.NativeSelectedStageSmooth
