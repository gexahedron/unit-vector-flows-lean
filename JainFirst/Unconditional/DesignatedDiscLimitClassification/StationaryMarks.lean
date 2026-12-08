module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.LiteralMarkedFibre
public import JainFirst.Floer.UnaryStripBoundaryLabels
import JainFirst.NativeInterface.V2.OrdinaryStripIndex
import JainFirst.Floer.V4.Cards.NodesDomains
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts

/-! Read the actual node on the stationary original chord in its
literal time-zero or time-one boundary, and the unchanged marked point
of the actual disc. This supplies the input to DiscLimits.Identification. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.UnaryStrip JainFirst.NativeInterface.V2
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.DesignatedBrokenPairLimits

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

theorem raw_unary_stationary_surface_map
    (hU : UnaryMarkedStripData D) {B : BuildingComponent D J}
    (C : NativeRawUnaryMain a b B) (hZero : B.energy D J = 0) :
    C.input = C.output ∧ ∀ z ∈ C.domain.surface,
      C.filled.solution.toFun z = C.output.val (chordParameter (unaryTime C.domain z)) := by
  obtain ⟨v,he,hMap⟩ := original_raw_unary_strip hU C.domain C.filled
  have hn := v.not_nonstationary_of_energy_eq_zero (he.trans (C.energy.symm.trans hZero))
  refine ⟨?_,?_⟩
  · by_contra h
    exact hn (nonstationary_of_distinct_chords v h)
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := (unaryFullStripChart_bijOn C.domain).surjOn hz
    rw [unaryTime_fullStripChart C.domain hp]
    exact (hMap hp).symm.trans (by
      simpa only [ite_true] using v.stripMap_eq_chord_of_not_nonstationary hn true p)

theorem actual_stationary_disc_attachment_evaluates_original_endpoint
    (hU : UnaryMarkedStripData D) {B : ParametrizedBuilding D J} {k : O}
    {d : HolomorphicDisc I (L k) (J k)} {vDisc : Fin (B.val.edges+1)}
    (A : NativeOneDiscShape B a b k d vDisc) :
    ∃ (j : Fin 2) (q : ℂ) (m : discBoundary),
      k = FloerGeometry.sideLabels ![a,b] j ∧
      A.main_mark = (q : OnePoint ℂ) ∧ q ∈ A.strip.domain.side j ∧
      A.disc_mark = (m.val : OnePoint ℂ) ∧
      d.val m.val = A.strip.output.val (if j = 1 then chordStart else chordFinish) := by
  classical
  obtain ⟨label,hMain,hDisc⟩ := A.inherited_label
  rw [A.disc_component] at hDisc
  have hLabel : label = k := by
    change A.disc_mark ∈ (if label = k then ((↑) : ℂ → OnePoint ℂ) '' discBoundary else ∅) at hDisc
    by_contra hne
    simp [hne] at hDisc
  subst label
  rw [A.strip.actual] at hMain
  obtain ⟨q,⟨j,hj,hq⟩,hqM⟩ := hMain
  have hDB := A.disc_mark_boundary
  rw [A.disc_component] at hDB
  obtain ⟨m,hm,hmM⟩ := hDB
  let mp : discBoundary := ⟨m,hm⟩
  have hReadMain : (B.val.component A.principal).map D J A.main_mark = A.strip.filled.solution.toFun q :=
    (congrArg (fun w : BuildingComponent D J ↦ w.map D J A.main_mark) A.strip.actual).trans (by rw [← hqM]; rfl)
  have hReadDisc : (B.val.component vDisc).map D J A.disc_mark = d.val m :=
    (congrArg (fun w : BuildingComponent D J ↦ w.map D J A.disc_mark) A.disc_component).trans (by rw [← hmM]; rfl)
  have hStationary := (raw_unary_stationary_surface_map hU A.strip A.main_energy_zero).2
    q (A.strip.domain.side_subset_surface j hq)
  have hLiteral : d.val m = A.strip.output.val (chordParameter (unaryTime A.strip.domain q)) :=
    hReadDisc.symm.trans (A.native_mark_value.symm.trans (hReadMain.trans hStationary))
  refine ⟨j,q,mp,hj.symm,hqM.symm,hq,hmM.symm,?_⟩
  change d.val m = _
  fin_cases j
  · rw [unaryTime_onSide_zero A.strip.domain hq,
      show chordParameter 1 = chordFinish from projIcc_of_mem zero_le_one chordFinish.property] at hLiteral
    change d.val m = A.strip.output.val (if (0 : Fin 2) = 1 then chordStart else chordFinish)
    simpa only [Fin.zero_ne_one,ite_false] using hLiteral
  · rw [unaryTime_onSide_one A.strip.domain hq,
      show chordParameter 0 = chordStart from projIcc_of_mem zero_le_one chordStart.property] at hLiteral
    change d.val m = A.strip.output.val (if (1 : Fin 2) = 1 then chordStart else chordFinish)
    simpa only [ite_true] using hLiteral

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.actual_stationary_disc_attachment_evaluates_original_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.actual_stationary_disc_attachment_evaluates_original_endpoint
