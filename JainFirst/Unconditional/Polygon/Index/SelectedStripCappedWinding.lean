module

public import JainFirst.Unconditional.Polygon.Index.StripUnaryWinding
public import JainFirst.Unconditional.Polygon.Index.GraphCappedClass
public import JainFirst.Unconditional.Extraction.UnaryStabilitySelected
import JainFirst.NativeInterface.V2.OneNodeSecondNodalEnd
import all JainFirst.Floer.UnaryFilledPolygonOfStrip
import all JainFirst.Floer.PolygonFilling
import all JainFirst.NativeInterface.V2.UnaryConfigurationStripConversion
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.Unconditional.Extraction.UnaryStabilitySelected
import all JainFirst.Unconditional.Polygon.Index.GraphChordPrisms
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Unconditional.Polygon.Index.ReferenceChordCaps
import all JainFirst.Unconditional.Polygon.Index.GraphCappedClass
import all JainFirst.Unconditional.Polygon.Index.ChordCapGeometry

/-! The exact full-state strip index on the actual signed class. -/

public noncomputable section

open Bundle CategoryTheory Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4 Floer.UnaryStrip NativeInterface NativeInterface.V2
  NativeInterface.V2.MarkedAffineSplice Native.StripAnalysis Native.Slice.Block
  Caps Caps.Degree Torus AffineEndRadiiCaps

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 1800
set_option autoImplicit false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (X Y : Option V2.Label)

local notation "Dartₑ" => Dart E
local notation "F" => roundDeterminantCore Dartₑ
local notation "P" => selectedPair G φ X Y
local notation "H" => roundGraphHeightPairData G φ X Y
local notation "L" => V2.decoratedLabels G
local notation "δ" => selectedWeight G φ

variable (a : V5.Native.HamiltonianSeedParameters)
local notation "D" => selectedGeometry G φ a
local notation "labels" => (![X,Y] : Fin 2 → Option V2.Label)

/-- The reference height chart also models the selected Hamiltonian chord. -/
def selectedStripReference (g : HamiltonianChord P (L X) (L Y)) :
    ChordCapModel G φ X Y P g := by
  let h := selectedPair_hamiltonian G φ X Y
  let gH := roundGraphHeightChordOfSameHamiltonian G φ X Y P h g
  let r := referenceChordCapModel G φ X Y gH
  refine ⟨r.chart, r.mem_source, r.model, r.centred, r.lower, ?_, r.principal, r.invertible⟩
  rw [funext (Centre.chordFlow_congr_hamiltonian' P H h 0 1)]
  exact r.upper

/-- The winding of any geometric capping model built with the selected
reference ends reads back the actual signed strip class. -/
theorem selectedStripCappingData_index_eq_rawClass
    {input₀ output₀ : HamiltonianChord P (L X) (L Y)}
    (u₀ : Floer.Strip P input₀ output₀)
    (input output : (D).Generators X Y) (u : Strip input output)
    (hInput : input₀.val = input.val) (hOutput : output₀.val = output.val) (hMapU : u₀.map = u.map)
    (C : StripCappingData G φ u₀
      (fun b ↦ selectedStripReference G φ X Y (if b then input₀ else output₀))
      (harmonicAffineEndRadii normalizedTriangle le_rfl)) :
    C.loop.maslovIndex + (selectedStripReference G φ X Y output₀).index -
      (selectedStripReference G φ X Y input₀).index =
      selectedRawClassIndex G φ a 1 labels (unaryInputs D X Y input) output
        (stripClassWithLabels D X Y u) := by
  let d := oneNodeSecondNeckDomain
  let x := unaryInputs D X Y input
  obtain ⟨p, hpMap, _, hpClass⟩ := exists_filledPolygonWithLabels_ofStrip D X Y d u
    (isClosed_decoratedLabels G X) (isClosed_decoratedLabels G Y)
  let Q := UnaryStrip.polygonData P d
  let src : UnaryData (form := sphereProductForm Dartₑ) (O := Option V2.Label) d :=
    (⟨Q, explicitPolygonExpansion Q⟩, (![Y,X], unaryEndPaths input output))
  let dst : UnaryData (form := sphereProductForm Dartₑ) (O := Option V2.Label) d :=
    (unaryMarkedData D labels d, (FloerGeometry.sideLabels labels, (D).endPaths labels x output))
  have hData : unaryMarkedData D labels d = ⟨Q, explicitPolygonExpansion Q⟩ :=
    Extraction.unaryMarkedStripData_selectedGeometry G φ a X Y d
  have hSide := unary_sideLabels_eq X Y
  have hEnds := unary_endPaths_eq D X Y input output
  have hState : src = dst := Prod.ext hData.symm (Prod.ext hSide.symm hEnds.symm)
  let p' : unaryFilledCarrier L dst := cast (congrArg (unaryFilledCarrier L) hState) p
  obtain ⟨hMap, _, _, hClass⟩ := unaryFilledCarrier_cast L hState p
  have hpMap' : p'.map = filledPolygonMapOfStrip d u := hMap.trans hpMap
  have hpClass' : p'.normalizedPolygonClassWithLabels L (FloerGeometry.sideLabels labels) =
      stripClassWithLabels D X Y u := hClass.trans hpClass
  have hEval (z : closedDisc) :
      p'.map z = u.map ((expandedUnaryStripHomeomorph P d).symm z) :=
    ContinuousMap.congr_fun hpMap' z
  have hSideArc (i : Fin 2) :
      ((D).expand 1 labels d).sideArc i = (explicitPolygonExpansion Q).sideArc i :=
    congrArg (fun (t : Σ Q : PolygonData d (sphereProductForm Dartₑ), PolygonExpansion Q) ↦
      t.2.sideArc i) hData
  have hEndArc (i : Fin 2) :
      boundaryArc (((D).expand 1 labels d).beginAngle i) (((D).expand 1 labels d).endAngle i) =
      boundaryArc ((explicitPolygonExpansion Q).beginAngle i) ((explicitPolygonExpansion Q).endAngle i) :=
    congrArg (fun (t : Σ Q : PolygonData d (sphereProductForm Dartₑ), PolygonExpansion Q) ↦
      boundaryArc (t.2.beginAngle i) (t.2.endAngle i)) hData
  have hHeight (g : (D).Generators X Y) (g₀ : HamiltonianChord P (L X) (L Y))
      (h : g₀.val = g.val) :
      selectedHeightChord G φ X Y a g = roundGraphHeightChordOfSameHamiltonian G φ X Y P
        (selectedPair_hamiltonian G φ X Y) g₀ :=
    Subtype.ext ((selectedHeightChord_val G φ X Y a g).trans h.symm)
  let ends := selectedOrientedEndBoundary (G := G) (φ := φ) (a := a)
    (X := labels) (x := x) (z := output)
  have hEndOutput (t : ChordInterval) :
      @Eq ℂ (ends 0 t).val.2
        ((referenceChordBoundarySection G φ X Y (selectedHeightChord G φ X Y a output)).sectionMap
          (unitInterval.symm t)).val.2 := by
    dsimp only [ends]
    rw [selectedOrientedEndBoundary, ite_eq_left rfl, reverseChord_apply, selectedEndBoundary,
      selectedHeightEnd, Fin.cases_zero]
    rfl
  have hEndInput (t : ChordInterval) :
      @Eq ℂ (ends (0 : Fin 1).succ t).val.2
        ((referenceChordBoundarySection G φ X Y (selectedHeightChord G φ X Y a input)).sectionMap
          t).val.2 := by
    dsimp only [ends]
    rw [selectedOrientedEndBoundary, ite_eq_right (Fin.succ_ne_zero _), selectedEndBoundary,
      selectedHeightEnd, Fin.cases_succ]
    rfl
  obtain ⟨v, hbase, hs, he, hW⟩ := exists_selectedCappedWinding (G := G) (φ := φ)
    (a := a) (X := labels) (d := d) (x := x) (z := output) p'
  have hν : complexLineSectionWinding v complexOrientedDiskClass = C.loop.maslovIndex := by
    apply strip_expandedDisk_winding_eq_cappedMaslov C d v
    · intro z
      rw [hbase, hMapU]
      exact hEval _
    · intro i t
      rw [stripStandardDisk_arc, ← hSideArc i, hMapU]
      let q := boundaryInclusion (((D).expand 1 labels d).sideArc i t)
      have hside : @Eq ℂ (TopPair.Hom.fst v (complexToStandardDisc q)).2
          (graphBraneDeterminantSection G φ (FloerGeometry.sideLabels labels i) (p'.map q)) :=
        congrArg (fun y : (F).TotalSpace ↦ (y.2 : ℂ))
          ((hs i t).trans (selectedSideBoundary_val (G := G) (φ := φ) (a := a)
            (X := labels) (d := d) (x := x) (z := output) p' i t))
      rw [hSide, hEval] at hside
      exact hside
    · intro b t
      let eval (p : discBoundary) : ℂ :=
        (TopPair.Hom.fst v (complexToStandardDisc (boundaryInclusion p))).2
      let cap (g : HamiltonianChord H (L X) (L Y)) (s : ChordInterval) : ℂ :=
        ((referenceChordBoundarySection G φ X Y g).sectionMap s).val.2
      cases b
      · rw [stripStandardDisk_arc]
        have harc := congrArg eval (ContinuousMap.congr_fun (hEndArc 0) t)
        have hcap := congrArg (fun y : (F).TotalSpace ↦ (y.2 : ℂ)) (he 0 t)
        have htime : unitInterval.symm t = reflectedChordParameter t := Subtype.ext rfl
        have hpath := congrArg (fun g ↦ cap g (unitInterval.symm t)) (hHeight output output₀ hOutput)
        have hparam := congrArg (cap (roundGraphHeightChordOfSameHamiltonian G φ X Y P
          (selectedPair_hamiltonian G φ X Y) output₀)) htime
        exact harc.symm.trans (hcap.trans ((hEndOutput t).trans (hpath.trans hparam)))
      · rw [stripStandardDisk_arc]
        have harc := congrArg eval (ContinuousMap.congr_fun (hEndArc 1) t)
        have hcap := congrArg (fun y : (F).TotalSpace ↦ (y.2 : ℂ)) (he 1 t)
        have hpath := congrArg (fun g ↦ cap g t) (hHeight input input₀ hInput)
        exact harc.symm.trans (hcap.trans ((hEndInput t).trans hpath))
  rw [hpClass', hν] at hW
  have hRaw := selectedRawClassIndex_eq_of_winding G φ a labels x output
    (stripClassWithLabels D X Y u) C.loop.maslovIndex hW
  have hCapIndex (g₀ : HamiltonianChord P (L X) (L Y)) (g : (D).Generators X Y)
      (h : g₀.val = g.val) :
      (selectedStripReference G φ X Y g₀).index = selectedReferenceCapIndex G φ X Y a g := by
    change (referenceChordCapModel G φ X Y (roundGraphHeightChordOfSameHamiltonian G φ X Y P
      (selectedPair_hamiltonian G φ X Y) g₀)).index = _
    unfold selectedReferenceCapIndex
    exact referenceChordCap_index_congr G φ X Y _ _ _ _ _ _ h
  rw [hRaw, Fin.sum_univ_one, hCapIndex output₀ output hOutput, hCapIndex input₀ input hInput]
  rfl

/-- At every actual strip, the selected full section derivative computes the
integer given by the common capped signed class, with the original parity. -/
theorem exists_stripSectionChart_index_eq_selectedRawClassIndex
    (input output : (D).Generators X Y) (u : Strip input output) :
    ∃ c : StripSectionChart ((D).pairData X Y) input output 4 δ,
      c.SectionRealized ((D).pairData X Y) input output
        (graphBranes G φ (V2.decoration X)) (graphBranes G φ (V2.decoration Y)) ∧
      ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
        (fderiv ℝ c.sectionMap b).IsFredholm ∧
        (fderiv ℝ c.sectionMap b).index =
          selectedRawClassIndex G φ a 1 labels (unaryInputs D X Y input) output
            (stripClassWithLabels D X Y u) ∧
        ((fderiv ℝ c.sectionMap b).index : ZMod 2) = (D).degree X Y input - (D).degree X Y output := by
  let u' : Strip P input output := u
  let ref (b : Bool) := selectedStripReference G φ X Y (if b then input else output)
  let R₀ := harmonicAffineEndRadii normalizedTriangle le_rfl
  obtain ⟨C, c, hc, b, hb, hmap, hzero, hFred, hIndex, hParity⟩ :=
    exists_stripSectionChart_index_eq_cappedMaslov G φ u' ref R₀
  exact ⟨c, hc, b, hb, hmap, hzero, hFred, hIndex.trans
    (selectedStripCappingData_index_eq_rawClass G φ X Y a u' input output u rfl rfl rfl C), hParity⟩

end JainFirst.Unconditional.Polygon.Index
