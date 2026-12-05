module

public import JainFirst.Pairwise.NativeBaseStageSectionRealized
public import JainFirst.Pairwise.NativeBaseStageProductDerivative
public import JainFirst.Native.StripAnalysis.StripPiFredholm
public import JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Pairwise.TrineSpatialSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Pairwise.OrdinaryStageBaseTubularChart
import all JainFirst.Unconditional.PSS.NarySplitStrips

/-!
# The full integer index of the original base product section

The literal normalized product derivative is Fredholm with index equal to
the sum of its actual local indices. The same chosen local spatial index
witnesses produce a realized original graph section at the original map
and weight. Neither an abstract index assignment nor chart-index invariance
is used: the product section's own derivative is computed directly.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeBaseStageLimiting

open Floer Floer.V4 GraphCoefficients OrdinaryStageBase TrineReindex NativeInterface.V2
open JainFirst.Unconditional.PSS JainFirst.Unconditional.OrdinaryStage
open NativeBaseStage TrineAmbient JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

local instance baseLimitingFredholmExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

omit [DecidableEq E] in
/-- Full Fredholmness and integer additivity for the literal normalized
base derivative, on its original weighted source and residual target. -/
theorem baseStripNormalizedDerivative_fredholm_index [DecidableEq V]
    (r : V → ℝ) (hr : ∀ v, 0 < r v) (δ : ℝ)
    (planes : V → Bool → ℝ → Submodule ℝ TrineArcFibre)
    (L : ∀ v, StripW1p δ (planes v) 4 →L[ℝ] StripLp (E := TrineArcFibre) 4)
    (hL : ∀ v, (L v).IsFredholm) :
    (baseStripNormalizedDerivative G φ r hr δ planes 4 L).IsFredholm ∧
      (baseStripNormalizedDerivative G φ r hr δ planes 4 L).index =
        ∑ v, (L v).index := by
  classical
  let : ∀ v : V, CompleteSpace (StripW1p δ (planes v) 4) :=
    fun _ ↦ Submodule.topologicalClosure.completeSpace _
  obtain ⟨hFred, hIndex⟩ := fredholm_index_piMap L hL
  refine ⟨(hFred.comp_equiv (baseStripNormalizedSource G φ r hr δ planes 4)).equiv_comp
    (baseStripNormalizedTarget G φ r hr 4).symm, ?_⟩
  unfold baseStripNormalizedDerivative
  rw [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]
  exact hIndex

/-- Retain all the realized local chart and derivative fields from an
actual spatial index witness, at exactly its original map and weight. -/
theorem localSection_of_hasIndex
    {datum : StripData trineProductForm}
    {input output : HamiltonianChord datum globalTrine globalEquators}
    (u : Strip datum input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    {δ : ℝ} {index : ℤ} (hIndex : TrineSpatialSectionHasIndex u T δ index) :
    ∃ c : StripSectionChart datum input output 4 δ,
      c.SectionRealized datum input output (trineArcBrane false) (trineArcBrane true) ∧
      ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
        HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) b ∧
        (fderiv ℝ c.sectionMap b).IsFredholm ∧
        (fderiv ℝ c.sectionMap b).index = index := by
  obtain ⟨background, S, U, hU, hG, hF, _, _, _, hMap, _, hReal, hFD, hFred, hIdx⟩ := hIndex
  refine ⟨S.spatialSectionChart background U hU _ _ hG hF datum input output,
    hReal, 0, S.zero_mem_core, hMap, ?_, hFD.differentiableAt.hasFDerivAt, ?_, ?_⟩
  · exact S.spatialSection_zero background U hU _ _ hG hF
  · rw [hFD.fderiv]
    exact hFred
  · rw [hFD.fderiv]
    exact hIdx

/-- One family of actual local indexed sections constructs the literal
original graph section with its full Fredholm integer. All maps, tube
radii, full chord paths and the positive weight are shared with the
realization; the index is that of this section's own derivative. -/
theorem exists_product_native_indexedSection
    (δ : ℝ) (hδ : 0 < δ) (datum : V → StripData trineProductForm)
    (input output : ∀ v, HamiltonianChord (datum v) globalTrine globalEquators)
    (c : ∀ v, StripSectionChart (datum v) (input v) (output v) 4 δ)
    (hLocal : ∀ v, (c v).SectionRealized (datum v) (input v) (output v)
      (trineArcBrane false) (trineArcBrane true))
    (center : ∀ v, StripW1p δ (c v).planes 4)
    (hcenter : ∀ v, center v ∈ (c v).core)
    (hZero : ∀ v, (c v).sectionMap (center v) = 0)
    (hFD : ∀ v, HasFDerivAt (c v).sectionMap
      (fderiv ℝ (c v).sectionMap (center v)) (center v))
    (hFred : ∀ v, (fderiv ℝ (c v).sectionMap (center v)).IsFredholm)
    (datum₀ : StripData (sphereProductForm (Dart E)))
    (hDatum : datum₀ = vertexProductStripData G φ datum)
    (i o : HamiltonianChord datum₀ G.vertexConstraint (edgeStage (∅ : Finset E)))
    (u : Strip datum₀ i o)
    (hMap : ∀ v, (c v).map (center v) =
      tupleMap (blockMapC (vertexDartEquiv G φ) v u.map)) :
    ∃ C : StripSectionChart datum₀ i o 4 δ,
      C.SectionRealized datum₀ i o (graphBranes G φ Floer.V2.Label.vertex)
        (nativeStageBrane ∅) ∧
      ∃ b ∈ C.core, C.map b = u.map ∧ C.sectionMap b = 0 ∧
        HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap b) b ∧
        (fderiv ℝ C.sectionMap b).IsFredholm ∧
        (fderiv ℝ C.sectionMap b).index =
          ∑ v, (fderiv ℝ (c v).sectionMap (center v)).index := by
  classical
  subst datum₀
  obtain ⟨r, hr, hReal⟩ := exists_baseProductSectionChart_realized G φ δ datum input output c
    hδ hLocal center hcenter i o
  let planes := fun v ↦ (c v).planes
  let L := baseStripNormalizedSource G φ r hr δ planes 4
  let x := L.symm center
  let C := baseProductSectionChart G φ δ datum input output c r hr i o
  have hx : L x = center := L.apply_symm_apply center
  have hD : HasFDerivAt C.sectionMap
      (baseStripNormalizedDerivative G φ r hr δ planes 4
        (fun v ↦ fderiv ℝ (c v).sectionMap (center v))) x := by
    apply baseStripNormalizedSection_hasFDerivAt
    intro v
    change HasFDerivAt (c v).sectionMap
      (fderiv ℝ (c v).sectionMap (center v)) (L x v)
    rw [hx]
    exact hFD v
  obtain ⟨hF, hI⟩ := baseStripNormalizedDerivative_fredholm_index G φ r hr δ planes
    (fun v ↦ fderiv ℝ (c v).sectionMap (center v)) hFred
  refine ⟨C, hReal, x, ?_, ?_, ?_, hD.differentiableAt.hasFDerivAt, ?_, ?_⟩
  · change L x ∈ Set.pi univ (fun v ↦ (c v).core)
    rw [hx]
    exact fun v _ ↦ hcenter v
  · change assembleMapC (vertexDartEquiv G φ)
      (fun v ↦ piMap ((c v).map (L x v))) = u.map
    rw [hx]
    simp_rw [hMap, piMap_tupleMap]
    exact assembleMapC_block (vertexDartEquiv G φ) u.map
  · apply baseStripNormalizedSection_zero
    intro v
    rw [hx]
    exact hZero v
  · rw [hD.fderiv]
    exact hF
  · rw [hD.fderiv]
    exact hI

end JainFirst.Pairwise.NativeBaseStageLimiting
