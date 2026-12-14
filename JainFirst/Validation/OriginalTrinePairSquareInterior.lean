module

public import JainFirst.Pairwise.PairSquareSupport
public import JainFirst.Pairwise.NativeLabelEquiv
public import JainFirst.Floer.StripQuotientClass
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.RetainedTrine
import JainFirst.Unconditional.NativeLimitUniqueness.StripNative
import JainFirst.Unconditional.NativeLimitUniqueness.Reading
import all JainFirst.Unconditional.Extraction.InteriorBuildings
import all JainFirst.Unconditional.Extraction.Interface
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripQuotientClass

/-! The interior field of the fixed-end square on the native, not the
global-labelled, translation quotient. The two full-convergence proofs
use exactly the same sequence of representatives. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.V4 NativeInterface.V2 Extraction NativeStripConvergence
  NativeInteriorLimitIdentity NativeRetainedUnaryGeometry
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeTorusWeights

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

/-- Exactly `PairSquare.Ends.interior` at a retained full chord.  In fact
uniqueness holds on the full quotient, so the proof does not consume any
extra property of the original index predicate or of the signed class. -/
theorem retained_pairSquare_interior
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)
    (i : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (idx : Floer.StripModuli (nativeLabelChord i) (nativeLabelChord i) → Prop) :
    ∀ A (u : ℕ → PairSquare.Fibre idx (fun q ↦ q.polygonClass) A)
      (x y : PairSquare.Fibre idx (fun q ↦ q.polygonClass) A),
      Tendsto u atTop (𝓝 x) → Tendsto u atTop (𝓝 y) → x = y := by
  intro A u x y hx hy
  let D := Trine.geometry F aL
  let e := ((Trine.quotientHomeomorph F aL i i).trans
    (nativeLabelModuliHomeomorph (x := i) (y := i))).symm
  let v (n : ℕ) := orbitRep D (e (u n).val)
  have read (q : PairSquare.Fibre idx (fun p ↦ p.polygonClass) A)
      (hq : Tendsto u atTop (𝓝 q)) :
      FullConverges D Trine.boundaryStructure ![false,true]
        (unaryInputs D false true i) i v
        (interiorBuilding D Trine.boundaryStructure (Trine.componentStable F aL)
          Nat.one_pos (e q.val)) := by
    rw [interiorBuilding_eq_singleLevel (D := D) (J := Trine.boundaryStructure)
      (a := false) (b := true) (input := i) (output := i)]
    refine (trine_oneLevelFullConverges_iff_moduli_tendsto hε hπ F aL i i v
      (orbitRep D (e q.val))).2 ?_
    rw [moduliPoint_orbitRep]
    rw [tendsto_subtype_rng] at hq
    exact ((e.continuous.tendsto q.val).comp hq).congr
      fun n ↦ (moduliPoint_orbitRep D (e (u n).val)).symm
  exact Subtype.ext (e.injective
    (interior_fullConverges_unique (D := D) (J := Trine.boundaryStructure)
      (a := false) (b := true) (input := i) (output := i)
      twoPointCharts_trineProduct (Trine.componentStable F aL)
      (Trine.markedStripData F aL false true)
      (trine_compactMassReadback (A := F.data aL)) Bool.false_ne_true
      Floer.UnaryStrip.canonicalDomain (Trine.label_closed false) (Trine.label_closed true)
      v (e x.val) (e y.val) (read x hx) (read y hy)))

end JainFirst.Unconditional.NativeLimitUniqueness

/-- info: 'JainFirst.Unconditional.NativeLimitUniqueness.retained_pairSquare_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeLimitUniqueness.retained_pairSquare_interior
