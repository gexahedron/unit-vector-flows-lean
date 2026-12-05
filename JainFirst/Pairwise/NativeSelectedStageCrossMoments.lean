module

public import JainFirst.Analysis.SmoothShiftObservationGlobal
public import JainFirst.Analysis.StripShiftIntegral
public import JainFirst.Native.StripLocalPhaseQuotient
public import JainFirst.Pairwise.NativeSelectedStagePhaseKernel
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-! A compact ambient observation from another chart reads smooth
physical moments after arbitrary longitudinal shifts of this section. -/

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

local instance crossMomentExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance crossMomentManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- The observation kernel is independent of the source chart; in
particular it may be the kernel of a phase or coordinate of another
retained section. No smooth action on the ambient weighted space is used. -/
theorem contDiffOn_crossSectionPhysicalMoment
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (K : Point × Ambient → ℝ) (hK : ContDiff ℝ ∞ K) (S : Set Point)
    (hS : IsCompact S) (hSupport : ∀ z y, z ∉ S → K (z,y) = 0) :
    ContDiffOn ℝ ∞ (fun q : ℝ × StripW1p δ C.planes 4 ↦
      stripShiftIntegral K ds (ι ∘ stripMap (compactStripShift q.1 (C.chart.map q.2))) 0)
      (univ ×ˢ C.chart.region) := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let feature := mixedStageCompatibleCoreSpatialFeatures G axes m C.frame
  let η : C(Point,Square) := ⟨fun z ↦ (stripParameter z.1,chordParameter z.2),
    (continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩
  let χ : Point →ᵇ Features := (BoundedContinuousFunction.mkOfCompact feature).compContinuous η
  let physical : Features × Fibre → Ambient := mixedStageCompatibleCoreSpatialAmbient G φ axes m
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
  have hFormal := contDiff_raw_shiftObservationIntegral χ C.tube.fullBoundedValue physical
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m) K hK S hS hSupport ds
  have hEq (q : ℝ × StripW1p δ C.planes 4) (hb : q.2 ∈ C.chart.region) :
      stripShiftIntegral K ds (ι ∘ stripMap (compactStripShift q.1 (C.chart.map q.2))) 0 =
        ∫ z, K (z - q.1 • ds,physical (χ z,C.tube.fullBoundedValue q.2 z)) := by
    rw [← stripShiftIntegral_compactStripShift ι K (C.chart.map q.2) q.1,stripShiftIntegral_eq]
    exact integral_congr_ae (ae_of_all _ (fun z ↦ congrArg (fun y ↦ K (z-q.1 • ds,y)) (hAmbient q.2 hb z)))
  exact hFormal.contDiffOn.congr (fun q hq ↦ hEq q hq.2)

end JainFirst.Pairwise.NativeSelectedStageSmooth

/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.contDiffOn_crossSectionPhysicalMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.contDiffOn_crossSectionPhysicalMoment
