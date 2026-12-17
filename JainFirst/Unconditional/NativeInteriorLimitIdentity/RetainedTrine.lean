module

public import JainFirst.Unconditional.NativeInteriorLimitIdentity.Equivalence
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.RetainedEnergy
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
public import JainFirst.Unconditional.NativeStripConvergence.SphereCharts
public import JainFirst.Pairwise.NativeTrineSliceClosenessBodyMass
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.StripClassCore

/-! The interior identification for the exact selected local-S height
datum with its original two compact branes and complete four-chord
carrier. No additional choice of a local family is made. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer Floer.V4 NativeInterface.V2 Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000

local instance : IsManifold (trineArcBrane false).model ∞ (trineArcBrane false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (trineArcBrane true).model ∞ (trineArcBrane true).carrier :=
  trineArcBrane_isManifold true
local instance : (trineArcBrane false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (trineArcBrane true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (trineArcBrane false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (trineArcBrane true).carrier := trineArcBrane_compactSpace true

open NativeRetainedUnaryGeometry.Trine in
/-- Both convergence directions for the actual one-level building of
the same selected local member and any actual full chord pair. -/
theorem trine_oneLevelFullConverges_iff_moduli_tendsto
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (u : ℕ → (geometry F aL).Configurations ![false,true]
      (unaryInputs (geometry F aL) false true input) output)
    (v : (geometry F aL).Configurations ![false,true]
      (unaryInputs (geometry F aL) false true input) output) :
    FullConverges (geometry F aL) boundaryStructure ![false,true]
      (unaryInputs (geometry F aL) false true input) output u
      (Quotient.mk _ (stripChainBuilding (geometry F aL) boundaryStructure
        (componentStable F aL) (a := false) (b := true) (N := 0) ![output,input]
        (singleLevel (a := false) (b := true) v))) ↔
    Tendsto (fun n ↦ moduliPoint (geometry F aL) ![false,true]
        (unaryInputs (geometry F aL) false true input) output (u n)) atTop
      (𝓝 (moduliPoint (geometry F aL) ![false,true]
        (unaryInputs (geometry F aL) false true input) output v)) := by
  exact oneLevelFullConverges_iff_native_quotient_tendsto
    (D := geometry F aL) (J := boundaryStructure) (a := false) (b := true)
    (input := input) (output := output)
    trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion isSymplectic_trineProductForm
    (trineArcBrane_lagrangian false) (trineArcBrane_lagrangian true)
    (trineArcBrane_support false).symm (trineArcBrane_support true).symm
    (prescribedHeight_chordInitial_discrete ε (F.data aL) (F.height aL) hε hπ)
    (fun w z ↦ tendsto_trine_compactBodyMass_of_values w z)
    (retained_trine_energy_eq_of_class_eq hε hπ F aL)
    twoPointCharts_trineProduct (componentStable F aL)
    (markedStripData F aL false true) u v (Or.inl (by decide))

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.trine_oneLevelFullConverges_iff_moduli_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.trine_oneLevelFullConverges_iff_moduli_tendsto
