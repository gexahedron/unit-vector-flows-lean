module

public import JainFirst.Unconditional.CylindricalEndBlocks.IsolatedBridge
public import JainFirst.Unconditional.CompactRelativeEnergy.Energy
public import JainFirst.Unconditional.ContinuationBoundaryWeights.CompactPhysicalEndpointEvaluation
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCompactCases
public import JainFirst.Pairwise.NativeCylindricalEndCoefficients
public import JainFirst.Pairwise.FiniteWeightedBoundary
public import JainFirst.Floer.IsolatedStripCore
public import JainFirst.Unconditional.OrdinaryStage.BaseStage
public import JainFirst.Validation.OriginalCompactPaperBasedTrips
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-!
# The incoming sphere at its original outer labels

The first compact round trip uses the inserted ordinary brane in its
transverse slot and the trace support for its actual paths. Change only
the brane argument in the state mark. For the autonomous count transport
the full paths and the actual isolated quotient to the paper end. Use
the cylinder parameter of the aligned profile, not a comparison slot.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactCut

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity
  JainFirst.Pairwise.NativeCylindricalRigid JainFirst.Pairwise.NativeCylindricalIsolated
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.CylindricalEndBlocks
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.RetainedMember
  JainFirst.Unconditional.ContinuationBoundaryWeights JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.OrdinaryStage
open CompactRelativeEnergy (Measured)
open JainFirst.Pairwise.FiniteWeightedBoundary (countMatrix)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096

attribute [local instance] endBlocksIsoFactFourInst
  endBlocksIsoVec3FactInst endBlocksIsoSphereManifoldInst endBlocksIsoProductManifoldInst
  endBlocksIsoSelectedTraceChartInst endBlocksIsoSelectedTraceManifoldInst

/-- The native marked member is unchanged. The complete autonomous
matrix on the same outer keys is the incoming paper block, relabelled
by the trace support equality, for any original representatives. -/
theorem incoming_held_cut_outer_readback
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR) (p : HilbertParameters)
    {δ : ℝ} (S : RetainedSelectionWindows hQ W p δ)
    (stage : {s : Finset E // edge ∉ s}) (bCyl : HilbertParameters)
    (hReg : SelectedStageParameterRegular hQ W S stage.val bCyl)
    (hRF : SelectedStageRigidFinite hQ W S stage.val bCyl)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    (IW : CompactContinuationFamily (E := E)
      (P.data (insert edge stage.val)) (Q.data p (endIndex edge stage.val 2)))
    (RW : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 2)) (P.data (insert edge stage.val)))
    (b : Fin 6 → HilbertParameters)
    (c : HilbertParameters × HilbertParameters × HilbertParameters)
    {L : Type} [Field L] (f : E → Lˣ) :
    let small := Fact.out (p := R < 1 / 8)
    let tag := endIndex edge stage.val 2
    let A := Q.data p tag
    let X := graphBranes G φ JainFirst.Floer.V2.Label.vertex
    let Y := nativeTraceEndStageBrane hR small edge tag
    let hU : Y.support = nativeTraceEndUpperSupport hR small edge tag :=
      (nativeTraceEndStageBrane_support hR small edge tag).trans
        (nativeTraceEndUpperSupport_eq_range hR small edge tag).symm
    let Ch := HamiltonianChord A G.vertexConstraint Y.support
    let ChP := HamiltonianChord A G.vertexConstraint (nativeTraceEndUpperSupport hR small edge tag)
    let e : Ch ≃ ChP := chordTransport (P₁ := A) (P₂ := A)
      (L₀ := G.vertexConstraint) (L₀' := G.vertexConstraint) rfl rfl hU
    let D := fun x y : Ch ↦ IsolatedStrip x y
    let DP := fun x y : ChP ↦ IsolatedStrip x y
    let isoD : ∀ x y, D x y ≃ DP (e x) (e y) :=
      fun x y ↦ (isolatedTransport (x := x) (y := y) rfl rfl hU).toEquiv
    let g := fun x : Ch ↦ stripWeight f
      (incomingNativeTraceEndGauge hQ W p stage.val stage.property (1 : Fin 2) (e x))
    let χ := compactPhysicalClassWeight G φ hR small edge tag f hU
    let wp := fun (x y : ChP) (d : DP x y) ↦
      (stripWeight f (-incomingPaperModuliEvaluation hQ W p stage.val
        stage.property (1 : Fin 2) d.val) : L)
    (∀ x : Ch, (e x).val = x.val) ∧
    (∀ (x y : Ch) (t : ℝ)
        (w : ContinuationStrip (selectedCompactRelativeData RW IW (b 5) (b 4) t c.1)
          (fun _ ↦ G.vertexConstraint) (fun _ ↦ Y.support) x.val y.val) (k : ℤ),
      Measured X (nativeStageBrane (insert edge stage.val)) RW IW (b 5) (b 4) c.1 δ x y t w k ↔
      Measured X Y RW IW (b 5) (b 4) c.1 δ x y t w k) ∧
    (∀ x y, Finite (D x y)) ∧ (∀ x y, Finite (DP x y)) ∧
    ∀ (v : ∀ x y, D x y → Strip A x y) (hn : ∀ x y d, (v x y d).Nonstationary),
      (∀ x y d, Quotient.mk (stripTranslation x y) ⟨v x y d, hn x y d⟩ = (d : D x y).val) →
      let wd := fun (x y : Ch) (d : D x y) ↦
        ((g y * χ (v x y d).toContinuation.polygonClass * (g x)⁻¹ : Lˣ) : L)
      (∀ x y d, wp (e x) (e y) (isoD x y d) = wd x y d) ∧
      ∀ [fd : ∀ x y, Fintype (D x y)] [fp : ∀ x y, Fintype (DP x y)] (x y : Ch),
        countMatrix D wd y x = weightedMatrix DP (fun {i o} d ↦ wp i o d) (e y) (e x) := by
  intro small tag A X Y hU Ch ChP e D DP isoD g χ wp
  have hp : ∀ x y, Finite (DP x y) :=
    ((selectedStageIsolatedFinite_all hQ W S stage.val bCyl hReg hRF).2.2
      stage.property).2 (1 : Fin 2)
  refine ⟨?_, ?_, ?_, hp, ?_⟩
  · exact fun x ↦ chordTransport_val rfl rfl hU x
  · intro x y t w k
    have high : Y = nativeStageBrane (insert edge stage.val) :=
      nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small (insert edge stage.val)
    have hk := congrArg
      (fun Z : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere) ↦
        Measured X Z RW IW (b 5) (b 4) c.1 δ x y t w k) high.symm
    exact ⟨hk.mp, hk.mpr⟩
  · intro x y
    let _ : Finite (DP (e x) (e y)) := hp (e x) (e y)
    exact Finite.of_injective (isoD x y) (isoD x y).injective
  intro v hn hv wd
  have hw (x y : Ch) (d : D x y) : wp (e x) (e y) (isoD x y d) = wd x y d := by
    let z : StripModuli (e x) (e y) := moduliTransport rfl rfl hU d.val
    have hz : (isoD x y d).val = z := isolatedTransport_val rfl rfl hU d
    have hχ := compactPhysicalAutonomousWeight_eq_nativeTraceEnd G φ hR small edge tag
      f hU A (v x y d) (hn x y d)
    rw [hv x y d] at hχ
    have heval := congrArg (fun n : E → ℤ ↦ stripWeight f (-n))
      (incomingFullModuli_paperEvaluation hQ W p stage.val stage.property bCyl (1 : Fin 2) z)
    have hscalar : stripWeight f (-incomingPaperModuliEvaluation hQ W p stage.val
        stage.property (1 : Fin 2) z) =
        g y * χ (v x y d).toContinuation.polygonClass * (g x)⁻¹ := by
      dsimp only [χ]
      rw [hχ]
      exact heval.symm.trans
        (incomingFullModuli_weight_eq_nativeTraceEnd hQ W p stage.val stage.property
          bCyl (1 : Fin 2) f z)
    have hz' := congrArg (fun q : StripModuli (e x) (e y) ↦
      stripWeight f (-incomingPaperModuliEvaluation hQ W p stage.val stage.property
        (1 : Fin 2) q)) hz
    have hval := congrArg (fun u : Lˣ ↦ (u : L)) (hz'.trans hscalar)
    exact hval
  refine ⟨hw, ?_⟩
  intro fd fp x y
  exact (weightedMatrix_congr_eq e D (fun {i o} d ↦ wd i o d)
    DP (fun {i o} d ↦ wp i o d) isoD hw x y).symm

end JainFirst.Unconditional.CompactCut

/-- info: 'JainFirst.Unconditional.CompactCut.incoming_held_cut_outer_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactCut.incoming_held_cut_outer_readback
