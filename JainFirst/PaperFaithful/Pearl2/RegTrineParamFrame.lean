module

public import JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
public import JainFirst.Native.BlockG2EndpointModels
public import JainFirst.DiscFrameTransportHemisphere
import all JainFirst.Native.BlockG2EndpointModels
import all JainFirst.DiscFrameTransport
import all JainFirst.DiscFrameTransportHemisphere
import all JainFirst.TriangleDiscRegularity
import all JainFirst.TriangleDiscRegularityShear
import all JainFirst.DiscSplit
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Explicit holomorphic frames for every Blaschke-parametrized triangle disc

The scalar Blaschke boundary-line identity already proved for hemisphere discs
normalizes the index-two summand of the triangle shear. The resulting rational
frame is holomorphic on an actual open neighbourhood of the closed disc. Its
pointwise inverse is holomorphic there as well. Frame transport then gives
index five and every single boundary-evaluation acceptance for the actual
parametrized triangle tangent planes. No Sobolev source-composition operator
or native raw-jet completion is constructed here.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open JainFirst.DiscSobolev JainFirst.Native.BlockG2
open scoped ComplexConjugate ContDiff ENNReal NNReal

namespace JainFirst.PaperFaithful.Pearl2

namespace Parametric

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

/-- CE03/AD03, adaptation. The actual holomorphic Blaschke source parameter
with a fixed unit phase. No assertion is made about values at its outside-disc pole. -/
@[expose] def sourceParameter (a : Complex.UnitDisc) (c : Circle) (z : ℂ) : ℂ :=
  (c : ℂ) * blaschkeFactor (a : ℂ) z

/-- CE03/AD03, adaptation. The source parameter restricts to the actual
unit circle, with its precise phase and Blaschke centre retained. -/
@[expose] def boundaryParameter (a : Complex.UnitDisc) (c : Circle) (w : Circle) : Circle :=
  ⟨sourceParameter a c w, mem_sphere_zero_iff_norm.2 (by
    rw [sourceParameter, norm_mul, c.norm_coe,
      norm_blaschkeFactor_eq_one a.norm_lt_one.le w.norm_coe, mul_one])⟩

private def denominator (a : Complex.UnitDisc) (z : ℂ) : ℂ := 1 - conj (a : ℂ) * z

private theorem denominator_ne_zero (a : Complex.UnitDisc) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : denominator a z ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.1 hz) a.norm_lt_one

private def poleFree (a : Complex.UnitDisc) : Set ℂ := {z | denominator a z ≠ 0}

private theorem isOpen_poleFree (a : Complex.UnitDisc) : IsOpen (poleFree a) :=
  isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const

private theorem closedBall_subset_poleFree (a : Complex.UnitDisc) :
    closedBall (0 : ℂ) 1 ⊆ poleFree a := fun _ hz ↦ denominator_ne_zero a hz

private theorem differentiableOn_sourceParameter (a : Complex.UnitDisc) (c : Circle) :
    DifferentiableOn ℂ (sourceParameter a c) (poleFree a) := by
  have he : sourceParameter a c = fun z : ℂ ↦
      (c : ℂ) * ((z - (a : ℂ)) / denominator a z) := by
    funext z
    rw [sourceParameter, blaschkeFactor_of_norm_lt_one a.norm_lt_one]
    rfl
  rw [he]
  exact (differentiableOn_const (c : ℂ)).mul
    ((differentiableOn_id.sub_const (a : ℂ)).div
      ((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const (conj (a : ℂ))).mul differentiableOn_id))
      fun _ hz ↦ hz)

/-- CE03/AD03, adaptation. The holomorphic scalar, nonzero on the closed disc,
that removes the denominator and fixed phase from the index-two boundary line. -/
def sourceMultiplier (a : Complex.UnitDisc) (c : Circle) (z : ℂ) : ℂ :=
  denominator a z ^ 2 * (c : ℂ)⁻¹

private theorem differentiable_sourceMultiplier (a : Complex.UnitDisc) (c : Circle) :
    Differentiable ℂ (sourceMultiplier a c) := by
  unfold sourceMultiplier denominator
  fun_prop

private theorem sourceMultiplier_ne_zero (a : Complex.UnitDisc) (c : Circle)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : sourceMultiplier a c z ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (denominator_ne_zero a hz)) (inv_ne_zero (Circle.coe_ne_zero c))

/-- CE03/AD03, adaptation. Multiplication by the square Blaschke denominator
with inverse phase carries the actual varying index-two boundary line onto the
standard source rotating line. The existing hemisphere identity supplies the geometry. -/
theorem map_rotatingLine_boundaryParameter (a : Complex.UnitDisc) (c : Circle)
    (w : Circle) :
    (rotatingLine 2 (boundaryParameter a c w)).map
        ((LinearMap.lsmul ℂ ℂ (sourceMultiplier a c w)).restrictScalars ℝ) =
      rotatingLine 2 w := by
  rw [rotatingLine_two_eq_span, Submodule.map_span, image_singleton]
  change (ℝ ∙ (sourceMultiplier a c w * (boundaryParameter a c w : ℂ))) =
    rotatingLine 2 w
  have he : sourceMultiplier a c w * (boundaryParameter a c w : ℂ) =
      denominator a w ^ 2 * blaschkeFactor (a : ℂ) w := by
    dsimp [sourceMultiplier, boundaryParameter, sourceParameter]
    field_simp [(Circle.coe_ne_zero c)]
  rw [he]
  simpa only [denominator, Submodule.map_span, image_singleton,
    LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, smul_eq_mul] using
    map_blaschkeBoundaryLine a w

private def diagonalMultiplier (a : Complex.UnitDisc) (c : Circle) (j : Fin 3)
    (z : ℂ) : ℂ := if j = 2 then sourceMultiplier a c z else 1

private theorem differentiable_diagonalMultiplier (a : Complex.UnitDisc) (c : Circle)
    (j : Fin 3) : Differentiable ℂ (diagonalMultiplier a c j) := by
  change Differentiable ℂ (fun z ↦ if j = 2 then sourceMultiplier a c z else (1 : ℂ))
  by_cases h : j = 2
  · simpa only [h, ite_true] using differentiable_sourceMultiplier a c
  · simpa only [h, ite_false] using
      (differentiable_const (1 : ℂ) : Differentiable ℂ (fun _ : ℂ ↦ (1 : ℂ)))

private theorem diagonalMultiplier_ne_zero (a : Complex.UnitDisc) (c : Circle)
    (j : Fin 3) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diagonalMultiplier a c j z ≠ 0 := by
  by_cases h : j = 2
  · simpa only [diagonalMultiplier, h, ite_true] using sourceMultiplier_ne_zero a c hz
  · simp only [diagonalMultiplier, h, ite_false, ne_eq, one_ne_zero, not_false_eq_true]

private def diagonalFrame (a : Complex.UnitDisc) (c : Circle) :
    HolomorphicDiscFrame (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  diagonalInvFrame (diagonalMultiplier a c) (differentiable_diagonalMultiplier a c)
    (fun j _ hz ↦ diagonalMultiplier_ne_zero a c j hz)

private theorem diagonalFrame_map (a : Complex.UnitDisc) (c : Circle) (w : Circle) :
    (splitRotatingPlanes triangleTwists w).map
        (((diagonalFrame a c).frame.toFun w).toLinearMap.restrictScalars ℝ) =
      splitRotatingPlanes triangleTwists (boundaryParameter a c w) := by
  apply diagonalInvFrame_map_pi (diagonalMultiplier a c)
    (differentiable_diagonalMultiplier a c)
    (fun j _ hz ↦ diagonalMultiplier_ne_zero a c j hz)
  intro j z
  have h₁ : ((LinearMap.lsmul ℂ ℂ (1 : ℂ)).restrictScalars ℝ) = LinearMap.id := by
    ext x
    simp
  fin_cases j
  · simp [diagonalMultiplier, triangleTwists, rotatingLine_zero_eq_span, h₁]
  · simp [diagonalMultiplier, triangleTwists, rotatingLine_zero_eq_span, h₁]
  · exact map_rotatingLine_boundaryParameter a c z

private def inverseShearFrame (a : Complex.UnitDisc) (c : Circle) :
    HolomorphicDiscFrame (Fin 3 → ℂ) TrineComplexCoordinates where
  frame :=
    { U := poleFree a
      isOpen_U := isOpen_poleFree a
      closedBall_subset := closedBall_subset_poleFree a
      toFun := fun z ↦ triangleShearInv (sourceParameter a c z)
      differentiableOn := by
        have h : Differentiable ℂ triangleShearInv := by
          unfold triangleShearInv
          fun_prop
        exact h.differentiableOn.comp (differentiableOn_sourceParameter a c)
          (mapsTo_univ _ _) }
  inv :=
    { U := poleFree a
      isOpen_U := isOpen_poleFree a
      closedBall_subset := closedBall_subset_poleFree a
      toFun := fun z ↦ triangleShear (sourceParameter a c z)
      differentiableOn := by
        have h : Differentiable ℂ triangleShear := by
          unfold triangleShear
          fun_prop
        exact h.differentiableOn.comp (differentiableOn_sourceParameter a c)
          (mapsTo_univ _ _) }
  inv_comp := fun z _ ↦ triangleShear_comp_triangleShearInv (sourceParameter a c z)
  comp_inv := fun z _ ↦ triangleShearInv_comp_triangleShear (sourceParameter a c z)

private def frameTrans {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (Φ : HolomorphicDiscFrame E F) (Ψ : HolomorphicDiscFrame F G) :
    HolomorphicDiscFrame E G where
  frame :=
    { U := Φ.frame.U ∩ Ψ.frame.U
      isOpen_U := Φ.frame.isOpen_U.inter Ψ.frame.isOpen_U
      closedBall_subset := fun _ hz ↦
        ⟨Φ.frame.closedBall_subset hz, Ψ.frame.closedBall_subset hz⟩
      toFun := fun z ↦ (Ψ.frame.toFun z).comp (Φ.frame.toFun z)
      differentiableOn := (Ψ.frame.differentiableOn.mono inter_subset_right).clm_comp
        (Φ.frame.differentiableOn.mono inter_subset_left) }
  inv :=
    { U := Ψ.inv.U ∩ Φ.inv.U
      isOpen_U := Ψ.inv.isOpen_U.inter Φ.inv.isOpen_U
      closedBall_subset := fun _ hz ↦
        ⟨Ψ.inv.closedBall_subset hz, Φ.inv.closedBall_subset hz⟩
      toFun := fun z ↦ (Φ.inv.toFun z).comp (Ψ.inv.toFun z)
      differentiableOn := (Φ.inv.differentiableOn.mono inter_subset_right).clm_comp
        (Ψ.inv.differentiableOn.mono inter_subset_left) }
  inv_comp := fun z hz ↦ by
    ext v
    change Φ.inv.toFun z (Ψ.inv.toFun z (Ψ.frame.toFun z (Φ.frame.toFun z v))) = v
    rw [Ψ.inv_apply_frame hz, Φ.inv_apply_frame hz]
  comp_inv := fun z hz ↦ by
    ext v
    change Ψ.frame.toFun z (Φ.frame.toFun z (Φ.inv.toFun z (Ψ.inv.toFun z v))) = v
    rw [Φ.frame_apply_inv hz, Ψ.frame_apply_inv hz]

private theorem frameTrans_map {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (Φ : HolomorphicDiscFrame E F) (Ψ : HolomorphicDiscFrame F G)
    (z : ℂ) (L : Submodule ℝ E) (L' : Submodule ℝ F) (L'' : Submodule ℝ G)
    (hΦ : L.map ((Φ.frame.toFun z).toLinearMap.restrictScalars ℝ) = L')
    (hΨ : L'.map ((Ψ.frame.toFun z).toLinearMap.restrictScalars ℝ) = L'') :
    L.map (((frameTrans Φ Ψ).frame.toFun z).toLinearMap.restrictScalars ℝ) = L'' := by
  change L.map (((Ψ.frame.toFun z).toLinearMap.restrictScalars ℝ).comp
    ((Φ.frame.toFun z).toLinearMap.restrictScalars ℝ)) = L''
  rw [Submodule.map_comp, hΦ, hΨ]

/-- CE03/AD03, adaptation. The explicit rational holomorphic frame for
the actual tangent planes of a Blaschke-parametrized cyclic triangle disc. -/
def trineMobiusFrame (i : Fin 3) (a : Complex.UnitDisc) (c : Circle) :
    HolomorphicDiscFrame (Fin 3 → ℂ) TrineComplexCoordinates :=
  frameTrans (frameTrans (diagonalFrame a c) (inverseShearFrame a c))
    (JainFirst.Native.BlockG2.constantFrame (triangleFactorRotation i))

/-- CE03/AD03, adaptation. The actual tangent boundary planes of the
parametrized cyclic model, in its holomorphic product target chart. -/
@[expose] def trineMobiusTangentPlanes (i : Fin 3) (a : Complex.UnitDisc) (c : Circle)
    (w : Circle) : Submodule ℝ TrineComplexCoordinates :=
  triangleTangentPlanesOf (triangleFactorRotation i) (boundaryParameter a c w)

/-- CE03/AD03, adaptation. The explicit frame carries the standard split
index-(0,0,2) boundary condition onto these actual parametrized tangent planes. -/
theorem trineMobiusFrame_map (i : Fin 3) (a : Complex.UnitDisc) (c : Circle) (w : Circle) :
    (splitRotatingPlanes triangleTwists w).map
        (((trineMobiusFrame i a c).frame.toFun w).toLinearMap.restrictScalars ℝ) =
      trineMobiusTangentPlanes i a c w := by
  have hS : (splitRotatingPlanes triangleTwists (boundaryParameter a c w)).map
      (((inverseShearFrame a c).frame.toFun w).toLinearMap.restrictScalars ℝ) =
        triangleTangentPlanes (boundaryParameter a c w) := by
    apply (inverseShearFrame a c).map_eq_of_forall_mem_iff (sphere_subset_closedBall w.property)
    intro x
    exact mem_triangleTangentPlanes_iff (boundaryParameter a c w) x
  have hD := frameTrans_map (diagonalFrame a c) (inverseShearFrame a c) w _ _ _
    (diagonalFrame_map a c w) hS
  exact frameTrans_map (frameTrans (diagonalFrame a c) (inverseShearFrame a c))
    (JainFirst.Native.BlockG2.constantFrame (triangleFactorRotation i)) w _ _ _ hD rfl

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)

/-- CE03/AD03, adaptation. Every Blaschke-parametrized cyclic triangle
has surjective actual tangent CR operator, Fredholm index five, and kernel
evaluation onto at every single actual boundary mark. -/
theorem trineMobiusTangent_regular (i : Fin 3) (a : Complex.UnitDisc) (c : Circle) :
    Surjective (boundaryDbarL hp id (trineMobiusTangentPlanes i a c)) ∧
      (boundaryDbarL hp id (trineMobiusTangentPlanes i a c)).IsFredholm ∧
      (boundaryDbarL hp id (trineMobiusTangentPlanes i a c)).index = 5 ∧
      ∀ z : Circle, NativeInterface.SingleEvaluationAcceptance
        (boundaryDbarL hp id (trineMobiusTangentPlanes i a c))
        (boundaryEvaluation hp (trineMobiusTangentPlanes i a c) z) := by
  have hs : Surjective (boundaryDbarL hp id (splitRotatingPlanes triangleTwists)) :=
    splitBoundaryDbarL_surjective hp triangleTwists neg_one_le_triangleTwists
  have hf := splitBoundaryDbarL_isFredholm_index hp triangleTwists
  obtain ⟨hs', hf'⟩ := (trineMobiusFrame i a c).boundaryDbarL_transport hp id
    (splitRotatingPlanes triangleTwists) (trineMobiusTangentPlanes i a c)
    (trineMobiusFrame_map i a c)
  obtain ⟨hFred, hindex⟩ := hf' hf.1
  refine ⟨hs' hs, hFred, hindex.trans ?_, fun z ↦ ?_⟩
  · simpa [splitBoundaryDbarL, Fintype.card_fin, sum_triangleTwists] using hf.2
  · apply singleEvaluation_acceptance_of_frame hp (trineMobiusFrame i a c)
      (splitRotatingPlanes triangleTwists) (trineMobiusTangentPlanes i a c)
      (trineMobiusFrame_map i a c) z
    have hk : (fun j : Fin 3 ↦ ((![(0 : ℕ), 0, 2] j : ℕ) : ℤ)) = triangleTwists := by
      funext j
      fin_cases j <;> rfl
    rw [← hk]
    exact split_singleEvaluation_acceptance hp ![0, 0, 2] z

end Parametric

end JainFirst.PaperFaithful.Pearl2
