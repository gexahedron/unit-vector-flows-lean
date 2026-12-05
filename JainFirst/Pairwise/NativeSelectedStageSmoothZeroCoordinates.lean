module

public import JainFirst.Analysis.RegularZeroCoordinates
public import JainFirst.Unconditional.SelectedSection.ConsumerFit
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-! Actual regular-level coordinates for the same selected physical section. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageSmooth

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance smoothZeroCoordinatesExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem realized_section_smooth
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
    {i o : HamiltonianChord A L₀ L₁} {δ : ℝ} {lower upper : BraneData I M}
    (c : StripSectionChart A i o 4 δ) (h : c.SectionRealized A i o lower upper) :
    ContDiffOn ℝ ∞ c.sectionMap c.region := h.2.2.2.2.2.2.2.1

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "σ" => sphereProductForm D

local instance smoothZeroCoordinatesManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- A regular retained section has genuine smooth coordinates on its
original regional zero set, modelled on the actual finite kernel. -/
theorem exists_completed_regularZeroCoordinates
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hFred : C.linearization.IsFredholm) (hOn : Surjective C.linearization) :
    FiniteDimensional ℝ C.linearization.ker ∧
      Nonempty (RegularZeroCoordinates C.chart.sectionMap C.linearization C.chart.region
        C.chart_centre.2.2) := by
  let : CompleteSpace (StripW1p δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) C.frame) 4) :=
    Submodule.topologicalClosure.completeSpace _
  have hSmooth : ContDiffOn ℝ ∞ C.chart.sectionMap C.chart.region :=
    realized_section_smooth C.chart C.realized
  have hStrict : HasStrictFDerivAt C.chart.sectionMap C.linearization 0 :=
    (hSmooth.contDiffAt (C.tube.region_isOpen.mem_nhds C.tube.zero_mem_region)).hasStrictFDerivAt
      C.hasFDerivAt (by simp)
  exact ⟨hFred.finite_ker,exists_regularZeroCoordinates C.tube.region_isOpen C.tube.zero_mem_region
    hSmooth hStrict (LinearMap.range_eq_top.2 hOn) hFred.closedComplemented_ker C.chart_centre.2.2⟩

/-- At the supplied original member/weight, surjectivity of the SAME
retained derivative supplies its zero coordinates. No new section is chosen. -/
theorem exists_selected_regularZeroCoordinates
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o)
    (hOn : Surjective (selectedSection G φ P hw hs u).linearization) :
    let C := selectedSection G φ P hw hs u
    FiniteDimensional ℝ C.linearization.ker ∧
      Nonempty (RegularZeroCoordinates C.chart.sectionMap C.linearization C.chart.region
        C.chart_centre.2.2) :=
  exists_completed_regularZeroCoordinates G φ (selectedSection G φ P hw hs u)
    (selectedSection_fredholm G φ P hw hs u).1 hOn

end JainFirst.Pairwise.NativeSelectedStageSmooth
