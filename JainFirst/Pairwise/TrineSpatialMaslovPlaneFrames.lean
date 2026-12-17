module

public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import JainFirst.Native.StripAnalysis.StripUnitaryPlaneFrame
public import TauCeti.Geometry.Symplectic.Lagrangian.TotallyReal
public import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.Geometry.Symplectic.CompatibleMetric

/-!
# Real symplectic changes of the trine boundary frames

A real symplectic change need not itself be complex-linear. Its action on the
real columns of an actual Lagrangian boundary basis nevertheless extends
uniquely to an invertible complex frame. The construction uses exactly those
columns, preserving the represented plane and continuity of the frame.
-/

@[expose] public noncomputable section

open Complex Function Matrix Module Set TauCeti WithLp
open scoped Matrix.Norms.Elementwise RealInnerProductSpace unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local instance trineMaslovRealInnerProduct (n : ℕ) : InnerProductSpace ℝ (H n) :=
  InnerProductSpace.rclikeToReal ℂ (H n)

/-- The compatible reference for the imaginary Hermitian form in the exact
Euclidean fibre, independent of how that form was read from the strip. -/
theorem trineMaslovStandard_compatible {n : ℕ} (form : SymplecticForm (H n))
    (hform : ∀ v w, (inner ℂ v w).im = form v w) :
    form.Compatible (AlmostComplexStructure.ofComplexModule (H n)) := by
  have hg (v w : H n) : form v (AlmostComplexStructure.ofComplexModule (H n) w) = ⟪v, w⟫ := by
    change form v (AlmostComplexStructure.ofComplexModule (H n) w) = (inner ℂ v w).re
    rw [← hform, AlmostComplexStructure.ofComplexModule_apply, inner_smul_right, Complex.mul_im]
    simp
  exact .of_tames (form.invariant_of_apply_apply_eq_inner hg)
    (fun v hv ↦ (real_inner_self_pos.2 hv).trans_eq (hg v v).symm)

local notation "R" n:max => realSubspace (Fin n)

/-- The real plane spanned by the columns of a complex Euclidean frame. -/
abbrev trineMaslovFramePlane {n : ℕ} (A : H n ≃L[ℂ] H n) : Submodule ℝ (H n) :=
  (R n).map (A.toLinearEquiv.toLinearMap.restrictScalars ℝ)

private theorem realSubspace_eq_span_single {n : ℕ} :
    R n = Submodule.span ℝ (range (fun j : Fin n ↦ EuclideanSpace.single j (1 : ℂ))) := by
  classical
  have hM : (1 : Mat n).realImage = R n := by
    ext x
    rw [Matrix.mem_realImage]
    constructor
    · rintro ⟨v, hv, h⟩
      simpa only [map_one, one_apply_eq_self, ← h] using hv
    · intro hx
      exact ⟨x, hx, by simp only [map_one, one_apply_eq_self]⟩
  rw [← hM, realImage_eq_span_columns]
  congr 1
  apply congrArg range
  funext j
  rw [EuclideanSpace.single]
  congr 1
  funext i
  by_cases hi : i = j
  · subst i
    simp
  · simp [hi]

/-- The real change acts on the actual real columns. Scalar extension only
happens after these columns are chosen. -/
def trineMaslovTransportMatrix {n : ℕ} (S : H n ≃L[ℝ] H n) (A : H n ≃L[ℂ] H n) : Mat n :=
  fun i j ↦ S (A (EuclideanSpace.single j 1)) i

/-- The resulting real image is the exact changed trace plane. -/
theorem trineMaslovTransportMatrix_realImage {n : ℕ} (S : H n ≃L[ℝ] H n)
    (A : H n ≃L[ℂ] H n) :
    (trineMaslovTransportMatrix S A).realImage = (trineMaslovFramePlane A).map S.toLinearMap := by
  rw [realImage_eq_span_columns]
  change Submodule.span ℝ (range (fun j ↦
    (toLp 2 (fun i ↦ (trineMaslovTransportMatrix S A) i j) : H n))) =
      ((R n).map (A.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map S.toLinearMap
  rw [realSubspace_eq_span_single, Submodule.map_span, Submodule.map_span]
  congr 1
  rw [← Set.range_comp, ← Set.range_comp]
  apply congrArg range
  funext j
  rfl

/-- A symplectic change preserves the full half-dimensional Lagrangian plane,
so the complexified column matrix is nonsingular. -/
theorem trineMaslovTransportMatrix_det_ne_zero {n : ℕ} (form : SymplecticForm (H n))
    (hform : ∀ v w, (inner ℂ v w).im = form v w)
    (S : H n ≃L[ℝ] H n) (A : H n ≃L[ℂ] H n)
    (hS : ∀ v w, form (S v) (S w) = form v w)
    (hA : ∀ v ∈ trineMaslovFramePlane A, ∀ w ∈ trineMaslovFramePlane A, form v w = 0) :
    (trineMaslovTransportMatrix S A).det ≠ 0 := by
  let P := trineMaslovFramePlane A
  let Q := P.map S.toLinearMap
  have hIso : form.IsIsotropic Q := by
    apply SymplecticForm.isIsotropic_iff.mpr
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact (hS v w).trans (hA v hv w hw)
  have hR : finrank ℝ (R n) = finrank ℂ (H n) :=
    (isMaximalTotallyReal_realSubspace (n := Fin n)).finrank_eq_finrank_complex
  have hP : finrank ℝ (R n) = finrank ℝ P :=
    ((R n).equivMapOfInjective (A.toLinearEquiv.toLinearMap.restrictScalars ℝ) A.injective).finrank_eq
  have hQ : finrank ℝ P = finrank ℝ Q :=
    (P.equivMapOfInjective S.toLinearMap S.injective).finrank_eq
  have hDim : 2 * finrank ℝ Q = finrank ℝ (H n) := by
    rw [← hQ, ← hP, hR, finrank_real_eq_two_mul_finrank_complex]
  have hLag := hIso.isLagrangian_of_finrank hDim
  apply Matrix.isMaximalTotallyReal_realImage_iff.mp
  rw [trineMaslovTransportMatrix_realImage]
  have hJ : (AlmostComplexStructure.ofComplexModule (H n)).toLinearMap =
      (LinearMap.lsmul ℂ (H n) Complex.I).restrictScalars ℝ := by
    apply LinearMap.ext
    intro x
    exact AlmostComplexStructure.ofComplexModule_apply x
  rw [← hJ]
  exact hLag.isMaximalTotallyReal_of_compatible (trineMaslovStandard_compatible form hform)

/-- The complex extension of the changed boundary frame over its real locus. -/
def trineMaslovTransportFrame {n : ℕ} (S : H n ≃L[ℝ] H n) (A : H n ≃L[ℂ] H n)
    (h : (trineMaslovTransportMatrix S A).det ≠ 0) : H n ≃L[ℂ] H n :=
  (trineMaslovTransportMatrix S A).toEuclideanCLE h

/-- The actual new complex frame spans exactly the transported boundary plane. -/
theorem trineMaslovTransportFrame_plane {n : ℕ} (S : H n ≃L[ℝ] H n)
    (A : H n ≃L[ℂ] H n) (h : (trineMaslovTransportMatrix S A).det ≠ 0) :
    trineMaslovFramePlane (trineMaslovTransportFrame S A h) =
      (trineMaslovFramePlane A).map S.toLinearMap := by
  change (R n).map
    (((trineMaslovTransportMatrix S A).toEuclideanCLE h).toLinearEquiv.toLinearMap.restrictScalars ℝ) = _
  rw [← Matrix.realImage_eq_map_toEuclideanCLE h]
  exact trineMaslovTransportMatrix_realImage S A

/-- The complexification is continuous in the actual real change and in the
complex frame. No continuity of choices of bases or determinants is assumed. -/
theorem continuous_trineMaslovTransportFrame {X : Type*} [TopologicalSpace X] {n : ℕ}
    (S : X → H n ≃L[ℝ] H n) (A : X → H n ≃L[ℂ] H n)
    (hS : Continuous fun x ↦ (S x : H n →L[ℝ] H n))
    (hA : Continuous fun x ↦ (A x : H n →L[ℂ] H n))
    (h : ∀ x, (trineMaslovTransportMatrix (S x) (A x)).det ≠ 0) :
    Continuous fun x ↦ (trineMaslovTransportFrame (S x) (A x) (h x) : H n →L[ℂ] H n) := by
  have hM : Continuous fun x ↦ trineMaslovTransportMatrix (S x) (A x) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (EuclideanSpace.proj i).continuous.comp
      (hS.clm_apply (hA.clm_apply (continuous_const (y := EuclideanSpace.single j 1))))
  refine (Matrix.continuous_toEuclideanCLM.comp hM).congr fun x ↦ ?_
  apply ContinuousLinearMap.ext
  intro v
  exact (Matrix.toEuclideanCLE_apply _ _ v).symm

end JainFirst.Pairwise.TrineAmbient
