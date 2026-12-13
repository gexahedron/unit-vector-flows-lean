module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Validation.OriginalCompactPaperComposition
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.AutonomousContinuationWeights.CompactPhysical
public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Input
public import JainFirst.Unconditional.OrdinaryStage.BaseStage
public import JainFirst.Floer.StripQuotientClass
public import JainFirst.Pairwise.FiniteStageCountEndpoint
public import JainFirst.Pairwise.FiniteWeightedBoundary
public import JainFirst.Pairwise.ContinuationNativeLabelledClass
public import JainFirst.Pairwise.NativeCylindricalEndGraphNormalization
public import JainFirst.Pairwise.NativeGraphModuli
public import JainFirst.Pairwise.NativeHeightFiniteVertex
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCompactCases
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.GraphNativeCount
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Pairwise.StageBraneGeometry
import Mathlib.Logic.Equiv.Basic

/-!
# The measured autonomous tag of the retained first torus

The tag is a native translation orbit, not a representative with a
chart or a real shift. Its full class is read on the same representative
used by the identity-state measurement. The inverse normalization at
the two complete chord paths recovers the original base differential.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm
open JainFirst.Unconditional.ContinuationBoundaryWeights (compactPhysicalClassWeight)
open JainFirst.Unconditional.AutonomousContinuationWeights.Compact (ordinary_incoming)
open JainFirst.Unconditional.CompactEndInverse (MeasuredAt compact_isolated_equiv_measured_one)
open JainFirst.Unconditional.CompactCompositionInverse (paper_supplied)
open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
open JainFirst.Pairwise
open Floer Floer.V4 Floer.SplitProduct Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData JainFirst.Native.StripAnalysis
  Pairwise.NativeSelectedContinuationSection Pairwise.NativeSelectedContinuationFredholm
open Pairwise.NativeBaseStage Unconditional.SelectedWeight Unconditional.StageRegularity
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
open _root_.JainFirst.Pairwise.GraphTrace Pairwise.NativeCylindricalGraph
  Pairwise.CylindricalGraphBraneAttachment Unconditional.CylindricalEndData.Selection
  Pairwise.NativeCylindricalOriginalEnds Pairwise.NativeCylindricalReindex
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Pairwise.NativeTorusWeights Pairwise.NativeTrineWeights Pairwise.TrineAmbient
  Pairwise.GraphCoefficients
open Pairwise.FiniteWeightedBoundary (countMatrix countMatrix_eq_of_fibreEquiv)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 8192

/-- At the original empty stage, the finite measured-one orbit count
is exactly the weighted ordinary differential. For every actual reading
of the tag the signed integral class is the class of that same strip. -/
theorem retained_first_torus_measured_orbit_count
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (ψ : ∀ v, Fin 3 ≃ G.Incident v)
    {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (K : NativeTrineIndexTwoBreaking.RetainedInput ε hε hπ)
    [rigid : ∀ x y : HamiltonianChord (K.family.data K.parameter)
      (nativeLabels false) (nativeLabels true), Fintype (IsolatedStrip x y)]
    {axes : Dart E → Vec3} (P : OrdinaryStageFamily G ψ axes K.family K.parameter)
    (hw : StageWeight G ψ P K.weight) (hStage : AllStripsRegular G ψ P hw)
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G ψ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR)
    (hWeight : OriginalPacketCylindricalWeight hQ W axes K.family K.parameter K.weight)
    (p : HilbertParameters)
    (RU : CompactContinuationFamily (E := E) (Q.data p (endIndex edge ∅ 1)) (P.data ∅))
    (IU : CompactContinuationFamily (E := E) (P.data ∅) (Q.data p (endIndex edge ∅ 1)))
    (RO : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge ∅ 0)) (imageDatum G ψ edge hR P ∅))
    (IO : CompactContinuationFamily (E := E)
      (imageDatum G ψ edge hR P ∅) (Q.data p (endIndex edge ∅ 0)))
    (IW : CompactContinuationFamily (E := E)
      (P.data (insert edge ∅)) (Q.data p (endIndex edge ∅ 2)))
    (RW : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge ∅ 2)) (P.data (insert edge ∅)))
    (bu bu' bo bo' bt bt' : HilbertParameters)
    (c : HilbertParameters × HilbertParameters × HilbertParameters)
    {L : Type} [Field L] (f : E → Lˣ) :
    let D := K.family.data K.parameter
    let chords := Fintype.ofEquiv _ (nativeHeightFourChordEquiv ε D (K.family.height K.parameter) hε hπ)
    let C := nativeBaseCounts G ψ (fun _ ↦ D) (P.data ∅)
      (baseHamiltonian G ψ axes K.family K.parameter P)
      (baseComplexStructure G ψ axes K.family K.parameter P) (fun _ ↦ chords) (fun _ ↦ rigid)
    let Ch := HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))
    let q : {s : Finset E // edge ∉ s} := ⟨∅, Finset.notMem_empty edge⟩
    let T := paper_based_trips G ψ edge hQ p P q RU IU RO IO IW RW
      bu bu' bo bo' bt bt' c (2 : Fin 3)
    let M := fun i o : Ch ↦ {z : Floer.StripModuli i o //
      ∃ a : {v : Strip (P.data ∅) i o // v.Nonstationary},
        stripPoint (P.data ∅) i o a = z ∧ MeasuredAt T i o a.val.toContinuation 1}
    let small := Fact.out (p := R < 1 / 8)
    let g := fun i : Ch ↦ (stripWeight f
      (nativeTraceEndFalseNormalizationGauge G ψ hR small edge (P.data ∅) ∅ i))⁻¹
    let cost := fun (i o : Ch) (u : M i o) ↦
      ((g o * compactPhysicalClassWeight G ψ hR small edge (∅,false) f
        (U := edgeStage (∅ : Finset E)) rfl u.val.polygonClass * (g i)⁻¹ : Lˣ) : L)
    (∀ i o : Ch, Finite (M i o)) ∧
      (∀ (i o : Ch) (u : M i o) (v : {w : Strip (P.data ∅) i o // w.Nonstationary}),
        stripPoint (P.data ∅) i o v = u.val →
          v.val.toContinuation.polygonClass = u.val.polygonClass) ∧
      (∃ e : ∀ i o : Ch, IsolatedStrip i o ≃ M i o,
        ∀ (i o : Ch) (z : IsolatedStrip i o),
          (e i o z).val = z.val ∧ cost i o (e i o z) = (stageModuliWeight G ψ f z.val : L)) ∧
      ∀ [fm : ∀ i o : Ch, Fintype (M i o)], C.matrixOver f = countMatrix M cost := by
  intro D chords C Ch q T M small g cost
  let _ : Nonempty (Dart E) := ⟨(edge,false)⟩
  have hs := paper_supplied G ψ edge hQ p P q RU IU RO IO IW RW
    bu bu' bo bo' bt bt' c W hWeight (2 : Fin 3)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hCont⟩ := hWeight
  have hOrd := hCont.1.2.2.1 P
  have hId (i o : Ch) (w : CompactEndResidual.Relative T 0 i o) :
      CompactIdentityRegularAt T.transverse.low T.transverse.high T.forward T.reverse
        T.bf T.br (0,T.c) K.weight T.lower T.upper w.map i.val o.val := by
    change CompactIdentityRegularAt (graphBranes G ψ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageBrane hR small edge (∅,false)) IU RU bu' bu (0,c.2.2)
      K.weight G.vertexConstraint (edgeStage ∅) w.map i.val o.val
    rw [nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small ∅]
    exact selected_torus_identity G ψ P hOrd ∅ K.packet hw hStage IU RU bu' bu
      (0,c.2.2) (input := i) (output := o) w rfl
  let e : ∀ i o : Ch, IsolatedStrip i o ≃ M i o :=
    fun i o ↦ compact_isolated_equiv_measured_one (R := T) hs i o (hId i o)
  let _ : ∀ i o : Ch, Fintype (IsolatedStrip i o) := C.rigid
  have equal (i o : Ch) (z : IsolatedStrip i o) :
      (e i o z).val = z.val := rfl
  have read (i o : Ch) (u : M i o) (v : {w : Strip (P.data ∅) i o // w.Nonstationary})
      (hv : stripPoint (P.data ∅) i o v = u.val) :
      v.val.toContinuation.polygonClass = u.val.polygonClass :=
    (Strip.toContinuation_polygonClass v.val).trans
      ((Floer.StripModuli.polygonClass_mk v).symm.trans
        (congrArg (fun z : Floer.StripModuli i o ↦ z.polygonClass) hv))
  have scaled (i o : Ch) (z : IsolatedStrip i o) :
      cost i o (e i o z) = (stageModuliWeight G ψ f z.val : L) := by
    obtain ⟨v,hv,_⟩ := (e i o z).property
    have he : (Quotient.mk (stripTranslation i o) v : Floer.StripModuli i o) = z.val :=
      hv.trans (equal i o z)
    have hstage : stageModuliWeight G ψ f z.val = stageStripWeight G ψ f v.val :=
      (congrArg (fun y : Floer.StripModuli i o ↦ stageModuliWeight G ψ f y) he.symm).trans
        (stageModuliWeight_mk G ψ f v)
    change ((g o * compactPhysicalClassWeight G ψ hR small edge (∅,false) f
      (U := edgeStage (∅ : Finset E)) rfl (e i o z).val.polygonClass * (g i)⁻¹ : Lˣ) : L) =
      (stageModuliWeight G ψ f z.val : L)
    rw [← read i o (e i o z) v hv,hstage]
    have undo (a b z : Lˣ) : b⁻¹ * (b * z * a⁻¹) * (a⁻¹)⁻¹ = z := by
      rw [inv_inv, mul_assoc b z, inv_mul_cancel_left, mul_assoc z, inv_mul_cancel, mul_one]
    have hraw := ordinary_incoming G ψ hR small edge f ∅ (P.data ∅) v.val
    exact congrArg (fun a : Lˣ ↦ (a : L))
      ((congrArg (fun a : Lˣ ↦ g o * a * (g i)⁻¹) hraw).trans
        (undo (stripWeight f (nativeTraceEndFalseNormalizationGauge G ψ hR small edge
          (P.data ∅) ∅ i)) (stripWeight f (nativeTraceEndFalseNormalizationGauge G ψ hR
          small edge (P.data ∅) ∅ o)) (stageStripWeight G ψ f v.val)))
  refine ⟨fun i o ↦ (e i o).finite_iff.mp inferInstance,read,⟨e,fun i o z ↦
    ⟨equal i o z,scaled i o z⟩⟩,?_⟩
  intro fm
  exact countMatrix_eq_of_fibreEquiv (fun i o : Ch ↦ IsolatedStrip i o) M
    (fun _ _ z ↦ (stageModuliWeight G ψ f z.val : L)) cost e
    (fun i o z ↦ (scaled i o z).symm)

end JainFirst.Unconditional.RelativeParameterRegularity

/-- info: 'JainFirst.Unconditional.RelativeParameterRegularity.retained_first_torus_measured_orbit_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.RelativeParameterRegularity.retained_first_torus_measured_orbit_count

