module

public import JainFirst.Floer.RoundTrineDiscWeakReturn
public import JainFirst.Floer.RoundTrineDiscNativeMarkedCoverage
import all JainFirst.Floer.RoundTrineDiscNativeMarkedCoverage
import all JainFirst.Floer.RoundTrineDiscMarkedModel
import all JainFirst.Floer.RoundTrineDiscWeakReturn
import all JainFirst.DiscLinearizationTrine
import all JainFirst.Floer.Disc

/-! Literal physical evaluation and first-mark readout on the fixed round graph. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.NativeInterface.V2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 105000
set_option maxHeartbeats 1300000

local notation "V" => TrineComplexCoordinates
local notation "R" => TrineSplitPlane

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The actual physical boundary evaluation, lifted to the embedded trine. -/
def roundTrineMarkedPhysicalEval (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (e : RoundTrineDiscBoundaryChart hq i) (x : RoundTrineDiscMarkedWeakZero hq i e) : triangle :=
  let v := roundTrineWeakBoundaryValue hq i (e x.val.val)
  ⟨(trineRotatedAffineChart i g).symm v.val,
    (trineRotatedAffineChart_symm_mem_triangle i g v.val).2 v.property⟩

/-- The actual affine first-boundary coordinate of a physical marked point. -/
def roundTrineMarkedPhysicalRead (i : Fin 3) (g : TriangleRotationGroup) (p : triangle) : R :=
  markedBoundaryReadout i ((trineRotatedAffineChart i g) p.val - triangleDiscCoordinates i 1)

theorem roundTrineMarkedPhysicalEval_mem_chart (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (e : RoundTrineDiscBoundaryChart hq i) (x : RoundTrineDiscMarkedWeakZero hq i e) :
    (roundTrineMarkedPhysicalEval hq i g e x).val ∈ (trineRotatedAffineChart i g).source := by
  apply (trineRotatedAffineChart i g).map_target
  rw [trineRotatedAffineChart_target]
  trivial

theorem roundTrineMarkedPhysicalEval_affine (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (e : RoundTrineDiscBoundaryChart hq i) (x : RoundTrineDiscMarkedWeakZero hq i e) :
    trineRotatedAffineChart i g (roundTrineMarkedPhysicalEval hq i g e x).val =
      representativeL hq (e x.val.val).val (circleInclusion 1) := by
  apply (trineRotatedAffineChart i g).right_inv
  rw [trineRotatedAffineChart_target]
  trivial

theorem roundTrineMarkedPhysicalRead_eval (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (e : RoundTrineDiscBoundaryChart hq i) (x : RoundTrineDiscMarkedWeakZero hq i e) :
    roundTrineMarkedPhysicalRead i g (roundTrineMarkedPhysicalEval hq i g e x) =
      roundTrineWeakFirstRead hq i (e x.val.val) := by
  unfold roundTrineMarkedPhysicalRead
  rw [roundTrineMarkedPhysicalEval_affine]
  rfl

theorem roundTrineMarkedPhysicalEval_continuousOn (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (e : RoundTrineDiscBoundaryChart hq i) :
    ContinuousOn (roundTrineMarkedPhysicalEval hq i g e) {x | x.val.val ∈ e.source} := by
  let ψ := trineRotatedAffineChart i g
  let Z := RoundTrineDiscMarkedWeakZero hq i e
  have hC : ContinuousOn (fun x : Z ↦ e x.val.val) {x | x.val.val ∈ e.source} :=
    e.continuousOn.comp (continuous_subtype_val.comp continuous_subtype_val).continuousOn
      (fun _ hx ↦ hx)
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.2
  exact ψ.symm.contMDiffOn.continuousOn.comp (continuous_subtype_val.comp_continuousOn
    ((continuous_roundTrineWeakBoundaryValue hq i).comp_continuousOn hC))
    (fun x _ ↦ by
      change (roundTrineWeakBoundaryValue hq i (e x.val.val)).val ∈ (trineRotatedAffineChart i g).target
      rw [trineRotatedAffineChart_target]
      trivial)

theorem roundTrineMarkedPhysicalRead_continuousOn (i : Fin 3) (g : TriangleRotationGroup) :
    ContinuousOn (roundTrineMarkedPhysicalRead i g) {p : triangle | p.val ∈ (trineRotatedAffineChart i g).source} :=
  (markedBoundaryReadout i).continuous.comp_continuousOn
    (((trineRotatedAffineChart i g).contMDiffOn.continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ hp ↦ hp)).sub continuousOn_const)

theorem roundTrineActualMark_affine (i : Fin 3) (g : TriangleRotationGroup) :
    let ψ := trineRotatedAffineChart i g
    let p := roundTrineReferenceEvaluation i g
    p.val ∈ ψ.source ∧ ψ p.val = triangleDiscCoordinates i 1 := by
  let ψ := trineRotatedAffineChart i g
  let p := roundTrineReferenceEvaluation i g
  have hv : p.val = triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i 1)) := by
    change (triangleRotatedReference i g).map.val ((triangleRotatedReference i g).mark 0) = _
    rw [triangleRotatedReference_mark, triangleRotatedReference_apply]
  change p.val ∈ ψ.source ∧ ψ p.val = triangleDiscCoordinates i 1
  rw [hv]
  exact ⟨rotatedModel_mem_trineRotatedAffineChart i g 1, trineRotatedAffineChart_rotatedModel i g 1⟩

theorem roundTrineSection_map_mark (i : Fin 3) (p : triangle) :
    (triangleClassMarkedSection i p).map.val 1 = p.val := by
  have h := congrArg Subtype.val (triangleClassMarkedSection_eval i p)
  change (triangleClassMarkedSection i p).map.val ((triangleClassMarkedSection i p).mark 0) = p.val at h
  rwa [triangleClassMarkedSection_mark] at h

theorem roundTrineMarkedPhysicalEval_zero (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (e : RoundTrineDiscBoundaryChart hq i) (he : e 0 = triangleBoundaryDisc hq i)
    (hzero : triangleDiscNonlinearDbar hq i e 0 = 0) :
    roundTrineMarkedPhysicalEval hq i g e ⟨0, hzero⟩ = roundTrineReferenceEvaluation i g := by
  let ψ := trineRotatedAffineChart i g
  apply Subtype.ext
  apply ψ.injOn (roundTrineMarkedPhysicalEval_mem_chart hq i g e _) (roundTrineActualMark_affine i g).1
  rw [roundTrineMarkedPhysicalEval_affine]
  change representativeL hq (e 0).val (circleInclusion 1) = _
  rw [he, show (triangleBoundaryDisc hq i).val = triangleDiscSobolev i from rfl,
    representativeL_triangleDiscSobolev]
  exact (roundTrineActualMark_affine i g).2.symm

/-- The selected actual nearby representatives realize their prescribed physical
marked values on the original weak graph. -/
theorem eventually_roundTrineDiscMarkedPhysicalSection (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (e : RoundTrineDiscBoundaryChart hq i)
    (he₀ : 0 ∈ e.source) (he : e 0 = triangleBoundaryDisc hq i)
    (hFlat : ∀ x ∈ e.source, roundTrineDiscFlattenedGraph hq i (e x).val = x.val)
    (hzero : triangleDiscNonlinearDbar hq i e 0 = 0)
    (U : Set (RoundTrineDiscMarkedWeakZero hq i e)) (hU : IsOpen U)
    (hU₀ : (⟨0, hzero⟩ : RoundTrineDiscMarkedWeakZero hq i e) ∈ U) :
    ∀ᶠ p in 𝓝 (roundTrineReferenceEvaluation i g), ∃ x ∈ U,
      roundTrineMarkedPhysicalEval hq i g e x = p ∧
      MapsTo (triangleClassMarkedSection i p).map.val closedDisc (trineRotatedAffineChart i g).source ∧
      ∀ z : closedBall (0 : ℂ) 1, representativeL hq (e x.val.val).val z =
        trineRotatedAffineChart i g ((triangleClassMarkedSection i p).map.val z) := by
  filter_upwards [eventually_roundTrineNativeMarkedSection_inGraph hq i g e he₀ he hFlat
    hzero U hU hU₀] with p hp
  obtain ⟨hψ, x, hx, _, hxrep⟩ := hp
  have hm := roundTrineSection_map_mark i p
  let ψ := trineRotatedAffineChart i g
  have hs : p.val ∈ ψ.source := by rw [← hm]; exact hψ (by simp)
  have heq : roundTrineMarkedPhysicalEval hq i g e x = p := by
    apply Subtype.ext
    apply ψ.injOn (roundTrineMarkedPhysicalEval_mem_chart hq i g e x) hs
    rw [roundTrineMarkedPhysicalEval_affine]
    have h := hxrep (circleInclusion 1)
    change representativeL hq (e x.val.val).val (circleInclusion 1) =
      ψ ((triangleClassMarkedSection i p).map.val 1) at h
    rwa [hm] at h
  exact ⟨x, hx, heq, hψ, hxrep⟩

end JainFirst.PaperFaithful.Pearl2
