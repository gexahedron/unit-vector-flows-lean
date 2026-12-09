module

public import TauCeti.Geometry.Symplectic.Cayley.Smooth
public import TauCeti.Geometry.Symplectic.AlmostComplex.StructureVariation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Exact tangent lift in the compatible Cayley chart

Every compatible infinitesimal variation at an arbitrary point of the Cayley
chart comes from a linear coordinate direction at the fixed reference.
The lift is algebraic and applies pointwise in a varying tangent bundle.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Op" => (V →L[ℝ] V)
local notation "Jm" J:max => (LinearMap.toContinuousLinearMap (AlmostComplexStructure.toLinearMap J))

private def forgetOperator : Op →ₗ[ℝ] Module.End ℝ V where
  toFun A := A.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear direction space containing the open compatible Cayley ball. -/
def compatibleCayleyDirections (σ : SymplecticForm V) (J₀ : AlmostComplexStructure V) :
    Submodule ℝ Op :=
  (J₀.tangentSpace ⊓ (σ.associatedBilinForm J₀).selfAdjointSubmodule).comap forgetOperator

omit [FiniteDimensional ℝ V] in
theorem mem_compatibleCayleyDirections {σ : SymplecticForm V} {J₀ : AlmostComplexStructure V}
    {A : Op} :
    A ∈ compatibleCayleyDirections σ J₀ ↔
      A.toLinearMap ∈ J₀.tangentSpace ∧ (σ.associatedBilinForm J₀).IsSelfAdjoint A.toLinearMap :=
  Iff.rfl

omit [FiniteDimensional ℝ V] in
private theorem cayleyBall_directions {σ : SymplecticForm V} {J₀ : AlmostComplexStructure V}
    {A : Op} (hA : A.toLinearMap ∈ σ.compatibleCayleyBall J₀) :
    A ∈ compatibleCayleyDirections σ J₀ := by
  obtain ⟨hCa, hCs⟩ := SymplecticForm.mem_compatibleCayleyBall.1 hA
  exact mem_compatibleCayleyDirections.2 ⟨AlmostComplexStructure.mem_tangentSpace.2
    (eq_neg_iff_add_eq_zero.1 (SymplecticForm.mem_cayleyBall.1 hCa).1), hCs⟩

omit [FiniteDimensional ℝ V] in
/-- The inverse chart, viewed on ordinary endomorphisms near a true coefficient. -/
def compatibleCayleyFormula (j C : Op) : Op :=
  j * (1 + C) * Ring.inverse (1 - C)

/-- The sum of two tame complex structures is invertible, including in the
continuous endomorphism ring. -/
theorem isUnit_complex_add_of_tames {σ : SymplecticForm V} {J₀ J : AlmostComplexStructure V}
    (h₀ : σ.Tames J₀) (hJ : σ.Tames J) : IsUnit (Jm J + Jm J₀) := by
  let j : Op := Jm J₀
  let k : Op := Jm J
  have hjj : j * j = -1 := J₀.toContinuousLinearMap_mul_self
  have hj : IsUnit j :=
    ⟨⟨j, -j, by rw [mul_neg, hjj, neg_neg], by rw [neg_mul, hjj, neg_neg]⟩, rfl⟩
  have hk : IsUnit (1 - j * k) := by
    let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
    have he (g : Module.End ℝ V) : e g = LinearMap.toContinuousLinearMap g := rfl
    have hm := (h₀.isUnit_one_sub_mul hJ).map e
    rw [map_sub, map_one, map_mul, he, he] at hm
    exact hm
  change IsUnit (k + j)
  have he : j * (1 - j * k) = k + j := by
    rw [mul_sub, mul_one, ← mul_assoc, hjj, neg_one_mul, sub_neg_eq_add, add_comm]
  rw [← he]
  exact hj.mul hk

/-- At any genuine compatible Cayley coefficient, its inverse differential
hits every compatible tangent direction. The lifted direction is the
smooth rational expression `(J + J₀)⁻¹ Y (1 - C)`. -/
theorem compatibleCayley_tangentLift {σ : SymplecticForm V} {J₀ : AlmostComplexStructure V}
    (h₀ : σ.Compatible J₀) (C : Op) (hC : C.toLinearMap ∈ σ.compatibleCayleyBall J₀)
    (Y : Op)
    (hY : Y.toLinearMap ∈ σ.compatibleTangentSpace
      (h₀.compatibleCayleyEquiv.symm ⟨C.toLinearMap, hC⟩).val) :
    let j : Op := Jm J₀
    let J := (h₀.compatibleCayleyEquiv.symm ⟨C.toLinearMap, hC⟩).val
    let k : Op := Jm J
    let B := Ring.inverse (k + j) * Y * (1 - C)
    B ∈ compatibleCayleyDirections σ J₀ ∧ fderiv ℝ (compatibleCayleyFormula j) C B = Y := by
  let j : Op := Jm J₀
  let J := (h₀.compatibleCayleyEquiv.symm ⟨C.toLinearMap, hC⟩).val
  let k : Op := Jm J
  let c (t : ℝ) := J.tangentPath Y t
  let d (t : ℝ) : Op := LinearMap.toContinuousLinearMap (J₀.cayley (c t))
  let F (t : ℝ) : Op := Jm (c t)
  have hJ : σ.Compatible J := (h₀.compatibleCayleyEquiv.symm ⟨C.toLinearMap, hC⟩).property
  have hc (t : ℝ) : σ.Compatible (c t) := hJ.tangentPath hY t
  have hc₀ : c 0 = J := J.tangentPath_zero Y
  have hF₀ : F 0 = k := congrArg (fun x ↦ Jm x) hc₀
  have hd₀ : d 0 = C := by
    change LinearMap.toContinuousLinearMap (J₀.cayley (c 0)) = C
    rw [LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap, hc₀]
    simpa only [SymplecticForm.Compatible.compatibleCayleyEquiv_apply_coe] using
      congrArg Subtype.val ((h₀.compatibleCayleyEquiv).apply_symm_apply ⟨C.toLinearMap, hC⟩)
  have hdC (t : ℝ) : (d t).toLinearMap ∈ σ.compatibleCayleyBall J₀ := by
    change J₀.cayley (c t) ∈ σ.compatibleCayleyBall J₀
    simpa only [← h₀.compatibleCayleyEquiv_apply_coe ⟨c t, hc t⟩] using
      (h₀.compatibleCayleyEquiv ⟨c t, hc t⟩).property
  have hFd : HasDerivAt F Y 0 :=
    AlmostComplexStructure.hasDerivAt_tangentPath (SymplecticForm.compatibleTangentSpace_le_tangentSpace hY)
  have hdSmooth : ContDiffAt ℝ ∞ d 0 := by
    apply ContMDiffAt.contDiffAt
    apply h₀.tames.contMDiffAt_cayley (I := 𝓘(ℝ)) (hJp := (hc 0).tames)
    exact (J.contDiff_tangentPath Y (n := ∞)).contDiffAt.contMDiffAt
  let d' := deriv d 0
  have hdD : HasDerivAt d d' 0 := (hdSmooth.differentiableAt (by simp)).hasDerivAt
  let S := compatibleCayleyDirections σ J₀
  have hdS : d' ∈ S := by
    apply (S.isClosed_of_finiteDimensional).closure_subset_iff.2
      (show (Submodule.span ℝ (d '' (univ : Set ℝ)) : Set Op) ⊆ S from
        Submodule.span_le.2 (by rintro _ ⟨t, _, rfl⟩; exact cayleyBall_directions (hdC t)))
    exact range_deriv_subset_closure_span_image d dense_univ (mem_range_self 0)
  have hCF : ∀ t, F t = compatibleCayleyFormula j (d t) := by
    intro t
    have hl : (h₀.compatibleCayleyEquiv.symm ⟨(d t).toLinearMap, hdC t⟩).val = c t := by
      have he : (⟨(d t).toLinearMap, hdC t⟩ : σ.compatibleCayleyBall J₀) =
          h₀.compatibleCayleyEquiv ⟨c t, hc t⟩ := by
        apply Subtype.ext
        simp [d]
      rw [he, Equiv.symm_apply_apply]
    calc
      F t = Jm ((h₀.compatibleCayleyEquiv.symm ⟨(d t).toLinearMap, hdC t⟩).val) :=
        congrArg (fun x ↦ Jm x) hl.symm
      _ = compatibleCayleyFormula j (d t) :=
        h₀.compatibleCayleyEquiv_symm_apply_toContinuousLinearMap _ (hdC t)
  have hIdentity : (fun t ↦ F t * (1 - d t)) = fun t ↦ j * (1 + d t) := by
    funext t
    rw [hCF, compatibleCayleyFormula, mul_assoc, Ring.inverse_mul_cancel _
      (SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
        (SymplecticForm.compatibleCayleyBall_subset_cayleyBall (hdC t))), mul_one]
  have hDL := hFd.mul ((hasDerivAt_const 0 (1 : Op)).sub hdD)
  have hDR := ((hasDerivAt_const 0 j).mul ((hasDerivAt_const 0 (1 : Op)).add hdD))
  change HasDerivAt (fun t ↦ F t * (1 - d t)) (Y * (1 - d 0) + F 0 * (0 - d')) 0 at hDL
  change HasDerivAt (fun t ↦ j * (1 + d t)) (0 * (1 + d 0) + j * (0 + d')) 0 at hDR
  rw [hIdentity] at hDL
  have hSlope := hDL.unique hDR
  simp only [hd₀, hF₀, zero_sub, zero_add, zero_mul, mul_neg] at hSlope
  have hmult : (k + j) * d' = Y * (1 - C) := by
    rw [add_mul, ← hSlope]
    abel
  have hUnit : IsUnit (k + j) := isUnit_complex_add_of_tames h₀.tames hJ.tames
  have hdLift : d' = Ring.inverse (k + j) * Y * (1 - C) := by
    rw [mul_assoc, ← hmult, ← mul_assoc, Ring.inverse_mul_cancel _ hUnit, one_mul]
  have hFormula : DifferentiableAt ℝ (compatibleCayleyFormula j) C := by
    have hUnitC : IsUnit (1 - C) := SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall hC)
    unfold compatibleCayleyFormula
    have hI : ContDiffAt ℝ 1 (fun x : Op ↦ 1 - x) C := contDiffAt_const.sub contDiffAt_id
    have hL : ContDiffAt ℝ 1 (fun x : Op ↦ j * (1 + x)) C :=
      contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)
    exact (hL.mul (hI.inverse hUnitC)).differentiableAt one_ne_zero
  have hSlopeInv : fderiv ℝ (compatibleCayleyFormula j) C d' = Y := by
    have h' : HasDerivAt (compatibleCayleyFormula j ∘ d)
        (fderiv ℝ (compatibleCayleyFormula j) C d') 0 := by
      apply HasFDerivAt.comp_hasDerivAt
      · rw [hd₀]
        exact hFormula.hasFDerivAt
      · exact hdD
    exact h'.unique (hFd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hCF t).symm))
  exact ⟨hdLift ▸ hdS, hdLift ▸ hSlopeInv⟩

end JainFirst.Native.Slice.Block.F3
