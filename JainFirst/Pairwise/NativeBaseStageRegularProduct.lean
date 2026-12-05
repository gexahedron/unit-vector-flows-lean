module

public import JainFirst.Pairwise.NativeBaseStageSectionRealized
public import JainFirst.Pairwise.NativeBaseStageProductDerivative
public import JainFirst.Unconditional.StageRegularity.Interfaces
import all JainFirst.Pairwise.OrdinaryStageBaseTubularChart
import all JainFirst.Unconditional.PSS.NarySplitStrips

/-! Native regularity at every original base-stage strip from ONE
retained family of the local packet's original native section charts.
The original datum equality and full compactified map are kept literal. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer GraphCoefficients OrdinaryStageBase TrineReindex NativeInterface.V2 TrineAmbient
open JainFirst.Unconditional.PSS JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance baseStageRegularProductExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- One local-chart family gives the genuine realized graph section,
the SAME original centre map, and its actual onto derivative. -/
theorem exists_product_native_regularSection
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
    (hOnto : ∀ v, Surjective (fderiv ℝ (c v).sectionMap (center v)))
    (datum₀ : StripData (sphereProductForm (Dart E)))
    (hDatum : datum₀ = vertexProductStripData G φ datum)
    (i o : HamiltonianChord datum₀ G.vertexConstraint (edgeStage (∅ : Finset E)))
    (u : Strip datum₀ i o)
    (hMap : ∀ v, (c v).map (center v) =
      tupleMap (blockMapC (vertexDartEquiv G φ) v u.map)) :
    ∃ C : StripSectionChart datum₀ i o 4 δ,
      C.SectionRealized datum₀ i o (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅) ∧
      ∃ b ∈ C.core, C.map b = u.map ∧ C.sectionMap b = 0 ∧
        HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap b) b ∧
        Surjective (fderiv ℝ C.sectionMap b) := by
  classical
  subst datum₀
  obtain ⟨r,hr,hReal⟩ := exists_baseProductSectionChart_realized G φ δ datum input output c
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
  have hS : Surjective (baseStripNormalizedDerivative G φ r hr δ planes 4
      (fun v ↦ fderiv ℝ (c v).sectionMap (center v))) :=
    baseStripNormalizedDerivative_surjective G φ r hr δ planes 4 _ hOnto
  refine ⟨C,hReal,x,?_,?_,?_,hD.differentiableAt.hasFDerivAt,?_⟩
  · change L x ∈ Set.pi univ (fun v ↦ (c v).core)
    rw [hx]
    exact fun v _ ↦ hcenter v
  · change assembleMapC (vertexDartEquiv G φ)
      (fun v ↦ piMap ((c v).map (L x v))) = u.map
    rw [hx]
    simp_rw [hMap,piMap_tupleMap]
    exact assembleMapC_block (vertexDartEquiv G φ) u.map
  · apply baseStripNormalizedSection_zero
    intro v
    rw [hx]
    exact hZero v
  · rw [hD.fderiv]
    exact hS

/-- Every actual original base strip of the SAME local packet has a
genuine native realized chart and onto derivative at the retained δ.
Stationary strips and arbitrary indices are included. -/
theorem baseStage_nativeRegular_all_of_localPacket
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
    ∃ C : StripSectionChart (P.data ∅) i o 4 δ,
      C.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex)
        (nativeStageBrane ∅) ∧
      ∃ b ∈ C.core, C.map b = u.map ∧ C.sectionMap b = 0 ∧
        HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap b) b ∧
        Surjective (fderiv ℝ C.sectionMap b) := by
  classical
  choose c hc b hb hm hz hd hs using fun v ↦
    exists_local_exactCentre_regularSection P.local_pos P.local_lt_pi F aL hAcc hOff
      (localBaseChord G φ F aL P v i) (localBaseChord G φ F aL P v o)
      (localBaseStrip G φ F aL P v u)
  exact exists_product_native_regularSection G φ δ hAcc.2.1 (fun _ : V ↦ F.data aL)
    (fun v ↦ localBaseChord G φ F aL P v i) (fun v ↦ localBaseChord G φ F aL P v o)
    c hc b hb hz hd hs (P.data ∅) P.base i o u
    (fun v ↦ (hm v).trans (localBaseStrip_map G φ F aL P v u))

/-- Compiled fit to the original base-stage native-regularity predicate;
the theorem above additionally includes every stationary strip. -/
theorem baseStageNativeRegular_of_localPacket
    {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) {δ : ℝ}
    {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (Floer.V4.chordFlow (F.data aL) 0) gap)
    (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (u : Strip (F.data aL) input output),
      u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) :
    JainFirst.Unconditional.StageRegularity.BaseStageNativeRegular G φ axes F aL δ := by
  intro P i o u _
  obtain ⟨C,hReal,b,hb,hMap,hZero,_,hOnto⟩ :=
    baseStage_nativeRegular_all_of_localPacket G φ F aL hAcc hOff P i o u
  exact ⟨C,hReal,b,hb,hMap,hZero,hOnto⟩

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_product_native_regularSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_product_native_regularSection

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseStage_nativeRegular_all_of_localPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseStage_nativeRegular_all_of_localPacket

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseStageNativeRegular_of_localPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseStageNativeRegular_of_localPacket
