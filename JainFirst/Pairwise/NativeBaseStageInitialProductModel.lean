module

public import JainFirst.Pairwise.NativeBaseStageSectionRealized
public import JainFirst.Pairwise.NativeBaseStageProductDerivative
public import JainFirst.Pairwise.NativeBaseStageLocalSectionModel
import all JainFirst.Pairwise.OrdinaryStageBaseTubularChart

/-! An opt-in initial product producer retaining the construction of each
chosen local factor. Every later result refers to these same charts,
centers and normalization radii. Existing weaker producers and downstream
witness choices are not changed here. Switching an existing fixed-witness
pipeline to this stronger initial producer is a separate integration step.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer GraphCoefficients OrdinaryStageBase TrineReindex NativeInterface.V2 TrineAmbient
open JainFirst.Unconditional.PSS JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The identical normalized product coordinates presented on the given
original datum. This definition contains no equation claim; its realization
below requires the datum to equal the original vertex product. The planes,
section, maps and frames are the literal fields of `baseProductSectionChart`. -/
def baseProductSectionChartOnDatum
    (δ : ℝ) (datum : V → StripData trineProductForm)
    (input output : ∀ v, HamiltonianChord (datum v) globalTrine globalEquators)
    (c : ∀ v, StripSectionChart (datum v) (input v) (output v) 4 δ)
    (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (datum₀ : StripData (sphereProductForm (Dart E)))
    (i o : HamiltonianChord datum₀ G.vertexConstraint (edgeStage (∅ : Finset E))) :
    StripSectionChart datum₀ i o 4 δ where
  planes := baseStripPlanes G φ (fun v ↦ (c v).planes)
  region := baseStripNormalizedRegion G φ r hr δ (fun v ↦ (c v).planes) 4
    (fun v ↦ (c v).region)
  core := baseStripNormalizedRegion G φ r hr δ (fun v ↦ (c v).planes) 4
    (fun v ↦ (c v).core)
  map := baseStripNormalizedMap G φ r hr δ (fun v ↦ (c v).planes) 4
    (fun v ↦ (c v).map)
  frame := baseStripNormalizedFrame G φ r hr δ (fun v ↦ (c v).planes) 4
    (fun v ↦ (c v).map) (fun v ↦ (c v).frame)
  sectionMap := baseStripNormalizedSection G φ r hr δ (fun v ↦ (c v).planes) 4
    (fun v ↦ (c v).sectionMap)

/-- The same original product realization theorem, with its datum equality
used only to present the exact fields on the original datum. -/
theorem exists_baseProductSectionChartOnDatum_realized
    (δ : ℝ) (hδ : 0 < δ) (datum : V → StripData trineProductForm)
    (input output : ∀ v, HamiltonianChord (datum v) globalTrine globalEquators)
    (c : ∀ v, StripSectionChart (datum v) (input v) (output v) 4 δ)
    (hLocal : ∀ v, (c v).SectionRealized (datum v) (input v) (output v)
      (trineArcBrane false) (trineArcBrane true))
    (center : ∀ v, StripW1p δ (c v).planes 4)
    (hcenter : ∀ v, center v ∈ (c v).core)
    (datum₀ : StripData (sphereProductForm (Dart E)))
    (hDatum : datum₀ = vertexProductStripData G φ datum)
    (i o : HamiltonianChord datum₀ G.vertexConstraint (edgeStage (∅ : Finset E))) :
    ∃ (r : V → ℝ) (hr : ∀ v, 0 < r v),
      (baseProductSectionChartOnDatum G φ δ datum input output c r hr datum₀ i o).SectionRealized
        datum₀ i o (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅) := by
  subst datum₀
  exact exists_baseProductSectionChart_realized G φ δ datum input output c
    hδ hLocal center hcenter i o

/-- Choose the original base product once together with all its local
metadata. The returned local family, centers, radii and original normalized
section can then be retained unchanged by index and compactness consumers.
This does not upgrade any already-fixed weaker existential witness. -/
theorem exists_initial_baseProductSection_with_models
    {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) {δ : ℝ}
    {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (Floer.V4.chordFlow (F.data aL) 0) gap)
    (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (u : Strip (F.data aL) input output),
      u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ))
    (P : OrdinaryStageFamily G φ axes F aL)
    (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o) :
    ∃ c : ∀ v, StripSectionChart (F.data aL) (localBaseChord G φ F aL P v i)
      (localBaseChord G φ F aL P v o) 4 δ,
    ∃ center : ∀ v, StripW1p δ (c v).planes 4,
      (∀ v, (c v).SectionRealized (F.data aL) _ _ (trineArcBrane false) (trineArcBrane true) ∧
        center v ∈ (c v).core ∧ (c v).map (center v) = (localBaseStrip G φ F aL P v u).map ∧
        (c v).sectionMap (center v) = 0 ∧
        HasFDerivAt (c v).sectionMap (fderiv ℝ (c v).sectionMap (center v)) (center v) ∧
        Surjective (fderiv ℝ (c v).sectionMap (center v)) ∧
        LocalSectionInitialModel (localBaseStrip G φ F aL P v u) (c v) (center v)) ∧
      ∃ (r : V → ℝ) (hr : ∀ v, 0 < r v),
      let C := baseProductSectionChartOnDatum G φ δ (fun _ : V ↦ F.data aL)
        (fun v ↦ localBaseChord G φ F aL P v i) (fun v ↦ localBaseChord G φ F aL P v o)
        c r hr (P.data ∅) i o
      let x := (baseStripNormalizedSource G φ r hr δ (fun v ↦ (c v).planes) 4).symm center
      C.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅) ∧
        x ∈ C.core ∧ C.map x = u.map ∧ C.sectionMap x = 0 ∧
        HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap x) x ∧
        Surjective (fderiv ℝ C.sectionMap x) := by
  classical
  choose c hc center hcenter hMap hZero hFD hOnto hModel using fun v ↦
    exists_local_exactCentre_regularSection_with_model P.local_pos P.local_lt_pi F aL hAcc hOff
      (localBaseChord G φ F aL P v i) (localBaseChord G φ F aL P v o)
      (localBaseStrip G φ F aL P v u)
  refine ⟨c, center, fun v ↦ ⟨hc v, hcenter v, hMap v, hZero v, hFD v, hOnto v, hModel v⟩, ?_⟩
  obtain ⟨r, hr, hReal⟩ := exists_baseProductSectionChartOnDatum_realized G φ δ hAcc.2.1
    (fun _ : V ↦ F.data aL) (fun v ↦ localBaseChord G φ F aL P v i)
    (fun v ↦ localBaseChord G φ F aL P v o) c hc center hcenter (P.data ∅) P.base i o
  let planes := fun v ↦ (c v).planes
  let source := baseStripNormalizedSource G φ r hr δ planes 4
  let x := source.symm center
  have hx : source x = center := source.apply_symm_apply center
  have hD : HasFDerivAt
      (baseStripNormalizedSection G φ r hr δ planes 4 (fun v ↦ (c v).sectionMap))
      (baseStripNormalizedDerivative G φ r hr δ planes 4
        (fun v ↦ fderiv ℝ (c v).sectionMap (center v))) x := by
    apply baseStripNormalizedSection_hasFDerivAt
    intro v
    change HasFDerivAt (c v).sectionMap
      (fderiv ℝ (c v).sectionMap (center v)) (source x v)
    rw [hx]
    exact hFD v
  refine ⟨r, hr, hReal, ?_, ?_, ?_, hD.differentiableAt.hasFDerivAt, ?_⟩
  · change source x ∈ Set.pi univ (fun v ↦ (c v).core)
    rw [hx]
    exact fun v _ ↦ hcenter v
  · change assembleMapC (vertexDartEquiv G φ)
      (fun v ↦ piMap ((c v).map (source x v))) = u.map
    rw [hx]
    have hMap' (v : V) : (c v).map (center v) =
        tupleMap (blockMapC (vertexDartEquiv G φ) v u.map) :=
      (hMap v).trans (localBaseStrip_map G φ F aL P v u)
    simp_rw [hMap', piMap_tupleMap]
    exact assembleMapC_block (vertexDartEquiv G φ) u.map
  · apply baseStripNormalizedSection_zero
    intro v
    rw [hx]
    exact hZero v
  · change Surjective (fderiv ℝ (baseStripNormalizedSection G φ r hr δ planes 4
      (fun v ↦ (c v).sectionMap)) x)
    rw [hD.fderiv]
    exact baseStripNormalizedDerivative_surjective G φ r hr δ planes 4 _ hOnto

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseProductSectionChartOnDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseProductSectionChartOnDatum

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_baseProductSectionChartOnDatum_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_baseProductSectionChartOnDatum_realized

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_initial_baseProductSection_with_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_initial_baseProductSection_with_models
