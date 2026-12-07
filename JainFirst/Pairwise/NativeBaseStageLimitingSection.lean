module

public import JainFirst.Pairwise.NativeBaseStageLimitingFredholm
public import JainFirst.Pairwise.NativeBaseStageLimitingIndex

/-!
# A retained actual base section realizing the conservation index

Every integer used in the base concentration argument is the Fredholm
index of a constructed, geometrically realized section at the original
strip. The local index system is kept fixed for the source and all of its
principal profiles. Its exact witnesses, rather than a new set of factor
charts, supply this graph section.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageLimiting

open Floer Floer.V4 GraphCoefficients TrineReindex NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage NativeBaseStage TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance baseLimitingSectionExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
  (S : LocalIndexSystem (F.data aL) δ)

omit [DecidableEq V] in
/-- The literal original graph section realizes the exact index used in
the physical energy formula. All local witnesses are from the same `S`. -/
theorem exists_base_indexedSection (hδ : 0 < δ)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o) :
    ∃ C : StripSectionChart (P.data ∅) i o 4 δ,
      C.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex)
        (nativeStageBrane ∅) ∧
      ∃ b ∈ C.core, C.map b = u.map ∧ C.sectionMap b = 0 ∧
        HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap b) b ∧
        (fderiv ℝ C.sectionMap b).IsFredholm ∧
        (fderiv ℝ C.sectionMap b).index = baseIndex G φ P S u := by
  classical
  choose c hc b hb hm hz hd hf hi using fun v ↦
    localSection_of_hasIndex (localBaseStrip G φ F aL P v u)
      (S.transport (localBaseStrip G φ F aL P v u))
      (S.hasIndex (localBaseStrip G φ F aL P v u))
  obtain ⟨C, hC, x, hx, hMap, hZero, hD, hFred, hIdx⟩ :=
    exists_product_native_indexedSection G φ δ hδ (fun _ : V ↦ F.data aL)
      (fun v ↦ localBaseChord G φ F aL P v i)
      (fun v ↦ localBaseChord G φ F aL P v o)
      c hc b hb hz hd hf (P.data ∅) P.base i o u
      (fun v ↦ (hm v).trans (localBaseStrip_map G φ F aL P v u))
  refine ⟨C, hC, x, hx, hMap, hZero, hD, hFred, hIdx.trans ?_⟩
  exact Finset.sum_congr rfl fun v _ ↦ hi v

/-- One retained original base chart, at its own actual centre. Its
stored integer equality is proved from the original full product derivative. -/
structure IndexedBaseSection
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o) where
  chart : StripSectionChart (P.data ∅) i o 4 δ
  realized : chart.SectionRealized (P.data ∅) i o
    (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅)
  center : StripW1p δ chart.planes 4
  mem_core : center ∈ chart.core
  map_eq : chart.map center = u.map
  zero : chart.sectionMap center = 0
  hasFDerivAt : HasFDerivAt chart.sectionMap (fderiv ℝ chart.sectionMap center) center
  fredholm : (fderiv ℝ chart.sectionMap center).IsFredholm
  index_eq : (fderiv ℝ chart.sectionMap center).index = baseIndex G φ P S u

/-- Select the actual indexed chart once for each original base strip.
The original datum, weight, full chords and all local index witnesses stay fixed. -/
def selectedBaseSection (hδ : 0 < δ)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o) :
    IndexedBaseSection G φ P S u := by
  have h : Nonempty (IndexedBaseSection G φ P S u) := by
    obtain ⟨C, hC, b, hb, hm, hz, hd, hf, hi⟩ := exists_base_indexedSection G φ P S hδ u
    exact ⟨⟨C, hC, b, hb, hm, hz, hd, hf, hi⟩⟩
  exact Classical.choice h

omit [DecidableEq V] in
/-- The computed base integer is the Fredholm index of this retained
actual nonlinear graph section, at precisely its original centre. -/
theorem selectedBaseSection_index (hδ : 0 < δ)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o) :
    (fderiv ℝ (selectedBaseSection G φ P S hδ u).chart.sectionMap
      (selectedBaseSection G φ P S hδ u).center).index = baseIndex G φ P S u :=
  (selectedBaseSection G φ P S hδ u).index_eq

end JainFirst.Pairwise.NativeBaseStageLimiting
