module

public import JainFirst.Floer.GraphDiscPiDomain
public import JainFirst.Floer.RoundDiscProductConstantNative
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import all JainFirst.Floer.GraphDiscPiDomain
import all JainFirst.Floer.RoundDiscProductConstantNative

/-! Actual finite-dimensional coordinates for the constant totally-real
boundary operator. Both the boundary plane and complex structure are
transported by the same real-linear equivalence. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A real basis turns a pair of copies of the actual tangent space into
complex coordinates. The real part is the first copy and the imaginary
part is the second. -/
def graphRealPairCoordinates : (F × F) ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℂ) :=
  let b := (Module.finBasis ℝ F).equivFun
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x i ↦ Complex.equivRealProdCLM.symm (b x.1 i, b x.2 i)
    invFun := fun z ↦ (b.symm (fun i ↦ (z i).re), b.symm (fun i ↦ (z i).im))
    left_inv := by
      intro x
      apply Prod.ext
      · change b.symm (fun i ↦ (Complex.equivRealProdCLM.symm (b x.1 i, b x.2 i)).re) = x.1
        simpa only [Complex.equivRealProdCLM_symm_apply, Complex.add_re,
          Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, zero_mul, sub_self, add_zero] using b.symm_apply_apply x.1
      · change b.symm (fun i ↦ (Complex.equivRealProdCLM.symm (b x.1 i, b x.2 i)).im) = x.2
        simpa only [Complex.equivRealProdCLM_symm_apply, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, zero_add, add_zero] using b.symm_apply_apply x.2
    right_inv := by
      intro z
      funext i
      simp only [b.apply_symm_apply, Complex.equivRealProdCLM_symm_apply]
      exact Complex.re_add_im (z i)
    map_add' := by
      intro x y
      funext i
      simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
      exact Complex.equivRealProdCLM.symm.map_add (b x.1 i, b x.2 i) (b y.1 i, b y.2 i)
    map_smul' := by
      intro c x
      funext i
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, RingHom.id_apply]
      exact Complex.equivRealProdCLM.symm.map_smul c (b x.1 i, b x.2 i)
  }

@[simp] theorem graphRealPairCoordinates_re (x : F × F) (i : Fin (Module.finrank ℝ F)) :
    (graphRealPairCoordinates F x i).re = (Module.finBasis ℝ F).equivFun x.1 i := by
  rfl

@[simp] theorem graphRealPairCoordinates_im (x : F × F) (i : Fin (Module.finrank ℝ F)) :
    (graphRealPairCoordinates F x i).im = (Module.finBasis ℝ F).equivFun x.2 i := by
  rfl

/-- This exact coordinate change intertwines the adapted standard
structure with multiplication by i in every complex coordinate. -/
theorem graphRealPairCoordinates_standard (x : F × F) (i : Fin (Module.finrank ℝ F)) :
    graphRealPairCoordinates F (-x.2, x.1) i = Complex.I * graphRealPairCoordinates F x i := by
  apply Complex.ext <;> simp only [graphRealPairCoordinates_re, graphRealPairCoordinates_im,
    map_neg, Pi.neg_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add]

/-- The horizontal plane becomes exactly the finite product of the
original scalar real boundary lines. -/
theorem graphRealPairCoordinates_real_iff (z : ℂ) (x : F × F) :
    graphRealPairCoordinates F x ∈
      graphDiscPiPlanes (fun _ : Fin (Module.finrank ℝ F) ↦ roundDiscConstantPlanes) z ↔ x.2 = 0 := by
  rw [mem_graphDiscPiPlanes]
  simp only [roundDiscConstantPlanes_mem, graphRealPairCoordinates_im]
  constructor
  · intro h
    apply (Module.finBasis ℝ F).equivFun.injective
    rw [map_zero]
    exact funext h
  · intro h i
    rw [h, map_zero]
    rfl


/-- An injective half-dimensional tangent map that is horizontal in an
adapted chart has exactly the horizontal tangent image. -/
theorem graphLinearRange_horizontal_iff
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] F × F) (D : F →L[ℝ] E) (hD : Injective D)
    (h : ∀ w, (L (D w)).2 = 0) (v : E) :
    (L v).2 = 0 ↔ v ∈ D.range := by
  let a : F →L[ℝ] F := (ContinuousLinearMap.fst ℝ F F).comp
    (L.toContinuousLinearMap.comp D)
  have ha : Injective a := by
    intro x y he
    apply hD
    apply L.injective
    exact Prod.ext he ((h x).trans (h y).symm)
  have hs : Surjective a := LinearMap.injective_iff_surjective.1 ha
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := hs (L v).1
    refine ⟨w, L.injective (Prod.ext hw ?_)⟩
    exact (h w).trans hv.symm
  · rintro ⟨w, rfl⟩
    exact h w

end JainFirst.NativeInterface.V2
