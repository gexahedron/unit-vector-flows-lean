module

public import JainFirst.Floer.RoundTrineDiscMarkedPhysicalReadout
import all JainFirst.Floer.RoundTrineDiscWeakReturn
import all JainFirst.Floer.RoundTrineDiscMarkedModel
import all JainFirst.DiscLinearizationTrine

/-! Local actual marked weak zeros are determined by their physical evaluation. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.NativeInterface.V2
open scoped ENNReal NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 2400000

local notation "V" => TrineComplexCoordinates
local notation "R" => TrineSplitPlane

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Restrict the original graph to a true open marked-zero
neighbourhood in which the fixed weak return recovers each state
from its literal physical boundary evaluation. -/
theorem exists_roundTrineDiscMarkedReturnCarrier (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (e : RoundTrineDiscBoundaryChart hq i)
    (he₀ : 0 ∈ e.source) (he : e 0 = triangleBoundaryDisc hq i)
    (hFlat : ∀ x ∈ e.source, roundTrineDiscFlattenedGraph hq i (e x).val = x.val) :
    ∃ (hzero : triangleDiscNonlinearDbar hq i e 0 = 0)
      (U : Set (RoundTrineDiscMarkedWeakZero hq i e)) (A : Set R)
      (solve : R → boundaryMapSet hq (triangleChartLagrangian i)),
      IsOpen U ∧ (⟨0, hzero⟩ : RoundTrineDiscMarkedWeakZero hq i e) ∈ U ∧
      ContinuousOn solve A ∧ InjOn (roundTrineMarkedPhysicalEval hq i g e) U ∧
      ∀ x ∈ U,
        let a := roundTrineMarkedPhysicalRead i g (roundTrineMarkedPhysicalEval hq i g e x)
        x.val.val ∈ e.source ∧ a ∈ A ∧ solve a = e x.val.val := by
  obtain ⟨solve, Ua, A, hUa, hUa₀, hA, hA₀, _, hsolveC, hrecover⟩ :=
    exists_roundTrineDiscWeakFixedReturn hq i
  have hzero : triangleDiscNonlinearDbar hq i e 0 = 0 := by
    change dbarL (e 0).val = 0
    rw [he]
    exact dbarL_triangleDiscSobolev i
  let Z := RoundTrineDiscMarkedWeakZero hq i e
  let z₀ : Z := ⟨0, hzero⟩
  let G (x : Z) := e x.val.val
  let a (x : Z) := roundTrineWeakFirstRead hq i (G x)
  let F := roundTrineMarkedPhysicalEval hq i g e
  let Rphys := roundTrineMarkedPhysicalRead i g
  let D : Set Z := {x | x.val.val ∈ e.source}
  have hD : IsOpen D := e.open_source.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hG : ContinuousOn G D :=
    e.continuousOn.comp (continuous_subtype_val.comp continuous_subtype_val).continuousOn
      (fun _ hx ↦ hx)
  have ha : ContinuousOn a D := (continuous_roundTrineWeakFirstRead hq i).comp_continuousOn hG
  have hG₀ : G z₀ = triangleBoundaryDisc hq i := he
  have ha₀ : a z₀ = 0 := by
    change markedBoundaryReadout i
      (representativeL hq (G z₀).val (circleInclusion 1) - triangleDiscCoordinates i 1) = 0
    rw [hG₀, show (triangleBoundaryDisc hq i).val = triangleDiscSobolev i from rfl,
      representativeL_triangleDiscSobolev, show ((circleInclusion 1 : closedBall (0 : ℂ) 1) : ℂ) = 1 from rfl,
      sub_self, map_zero]
  let U := (D ∩ G ⁻¹' Ua) ∩ a ⁻¹' A
  have hU : IsOpen U := (ha.mono inter_subset_left).isOpen_inter_preimage
    (hG.isOpen_inter_preimage hD hUa) hA
  have hZ₀ : z₀ ∈ U := by
    refine ⟨⟨he₀, ?_⟩, ?_⟩
    · change G z₀ ∈ Ua
      rwa [hG₀]
    · change a z₀ ∈ A
      rwa [ha₀]
  have hsol (x : Z) (hx : x ∈ U) : solve (a x) = G x := by
    apply hrecover (a x) hx.2 (G x) hx.1.2
    · exact x.property
    · exact (roundTrineDiscMarkedSlice_mem_ker_iff_actualContact hq i (hFlat _ hx.1.1)).1 x.val.property
    · rfl
  have hARead (x : Z) : Rphys (F x) = a x := roundTrineMarkedPhysicalRead_eval hq i g e x
  have hInj : InjOn F U := by
    intro x hx y hy heq
    have hr : a x = a y := (hARead x).symm.trans ((congrArg Rphys heq).trans (hARead y))
    have hg : G x = G y := (hsol x hx).symm.trans ((congrArg solve hr).trans (hsol y hy))
    exact Subtype.ext (Subtype.ext (e.injOn hx.1.1 hy.1.1 hg))
  refine ⟨hzero, U, A, solve, hU, hZ₀, hsolveC, hInj, ?_⟩
  intro x hx
  change x.val.val ∈ e.source ∧ Rphys (F x) ∈ A ∧ solve (Rphys (F x)) = G x
  rw [hARead]
  exact ⟨hx.1.1, hx.2, hsol x hx⟩

end JainFirst.PaperFaithful.Pearl2
