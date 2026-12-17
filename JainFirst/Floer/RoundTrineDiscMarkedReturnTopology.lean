module

public import JainFirst.Floer.RoundTrineDiscMarkedReturnCarrier
import all JainFirst.Floer.RoundTrineDiscMarkedModel

/-! Continuity and open partial homeomorphism construction for the actual marked return. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.NativeInterface.V2
open scoped ENNReal NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1350000

local notation "V" => TrineComplexCoordinates
local notation "R" => TrineSplitPlane

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Recovering the actual native graph state under the fixed continuous
return proves continuity even for a representative selected by choice. -/
theorem continuousOn_roundTrineMarkedPhysicalSection (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (e : RoundTrineDiscBoundaryChart hq i)
    (inv : triangle → RoundTrineDiscMarkedWeakZero hq i e)
    (solve : R → boundaryMapSet hq (triangleChartLagrangian i)) {A : Set R} (hS : ContinuousOn solve A)
    {N : Set triangle}
    (h : ∀ p ∈ N, roundTrineMarkedPhysicalEval hq i g e (inv p) = p ∧
      (inv p).val.val ∈ e.source ∧
      roundTrineMarkedPhysicalRead i g p ∈ A ∧
      solve (roundTrineMarkedPhysicalRead i g p) = e (inv p).val.val) :
    ContinuousOn inv N := by
  let ψ := trineRotatedAffineChart i g
  let Rphys := roundTrineMarkedPhysicalRead i g
  have hpS (p : triangle) (hp : p ∈ N) : p.val ∈ ψ.source := by
    rw [← (h p hp).1]
    exact roundTrineMarkedPhysicalEval_mem_chart hq i g e (inv p)
  have hc : ContinuousOn (solve ∘ Rphys) N :=
    hS.comp ((roundTrineMarkedPhysicalRead_continuousOn i g).mono hpS)
      (fun p hp ↦ (h p hp).2.2.1)
  have hComp : ContinuousOn (e.symm ∘ solve ∘ Rphys) N :=
    e.symm.continuousOn.comp hc (fun p hp ↦ by
      change solve (Rphys p) ∈ e.target
      rw [(h p hp).2.2.2]
      exact e.map_source (h p hp).2.1)
  have hVal : ContinuousOn (fun p : triangle ↦ (inv p).val.val) N :=
    hComp.congr fun p hp ↦ ((congrArg e.symm (h p hp).2.2.2).trans
      (e.left_inv (h p hp).2.1)).symm
  have hMid : ContinuousOn (fun p : triangle ↦ (inv p).val) N :=
    (Topology.IsInducing.subtypeVal.continuousOn_iff
      (f := fun p : triangle ↦ (inv p).val) (s := N)).2 hVal
  let B : Set (RoundTrineDiscCentreSlice hq i) := {x | triangleDiscNonlinearDbar hq i e x.val = 0}
  exact ((Topology.IsInducing.subtypeVal (t := B)).continuousOn_iff (f := inv) (s := N)).2 hMid

/-- An injective continuous coordinate and its continuous local section
give an open partial homeomorphism on the exact chosen neighbourhoods. -/
def roundDiscMarkedOpenChart {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
    (F : Z → Y) (inv : Y → Z) {U : Set Z} {N : Set Y}
    (hU : IsOpen U) (hN : IsOpen N) (hFC : ContinuousOn F U) (hIC : ContinuousOn inv N)
    (hInj : InjOn F U) (hInvMem : MapsTo inv N U) (hRight : ∀ p ∈ N, F (inv p) = p) :
    OpenPartialHomeomorph Z Y where
  toFun := F
  invFun := inv
  source := U ∩ F ⁻¹' N
  target := N
  map_source' := fun _ hx ↦ hx.2
  map_target' := fun p hp ↦ ⟨hInvMem hp, by
    change F (inv p) ∈ N
    rwa [hRight p hp]⟩
  left_inv' := fun x hx ↦ hInj (hInvMem hx.2) hx.1 (hRight (F x) hx.2)
  right_inv' := hRight
  open_source := hFC.isOpen_inter_preimage hU hN
  open_target := hN
  continuousOn_toFun := hFC.mono inter_subset_left
  continuousOn_invFun := hIC

end JainFirst.PaperFaithful.Pearl2
