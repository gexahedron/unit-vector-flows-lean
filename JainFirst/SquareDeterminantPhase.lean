module

public import JainFirst.FramedSquareThomWinding
public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.RealImage
public import JainFirst.Native.StripAnalysis.StripComplexFrameWinding
import all JainFirst.DiscBoundaryWinding
import all JainFirst.SquareBoundaryWinding
import all JainFirst.FramedSquareThomWinding
import all JainFirst.DeterminantSquareSection

/-!
# Actual tangent-plane phases along a framed square

The positive ray of a tangent determinant section determines its normalized
phase. Reading that section in the determinant frame of an extending ambient
frame gives exactly the Maslov phase of the actual boundary plane in that
frame. In unitary coordinates it is the squared determinant of the boundary
frame.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Matrix Matrix.UnitaryGroup TauCeti
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Square" => I × I
local notation "Q" => squareBoundaryPair

/-- Normalizing any vector in the positive determinant ray gives its actual
Maslov phase. -/
theorem puncturedComplexDirection_eq_maslovPhase_of_mem_ray {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {L₀ L : Submodule ℝ F}
    (h₀ : IsComplexRealForm L₀) (hL : IsComplexRealForm L)
    (z : ↥({(0 : ℂ)}ᶜ : Set ℂ)) (hz : (z : ℂ) ∈ determinantSquareRay h₀ hL) :
    (puncturedComplexDirection z : ℂ) = h₀.maslovPhase hL := by
  obtain ⟨r, hr, he⟩ := hz
  change 0 < r at hr
  change r • h₀.maslovPhase hL = (z : ℂ) at he
  change (complSingletonHomotopyEquivSphere (0 : ℂ) z : ℂ) = _
  rw [coe_complSingletonHomotopyEquivSphere_apply, sub_zero, ← he, norm_smul,
    h₀.norm_maslovPhase, mul_one, Real.norm_eq_abs, abs_of_pos hr,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

variable {X : TopCat.{0}} {κ F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (C : VectorBundleCore ℂ X F κ) (u : C(Square, X))
  (φ : Square → F ≃L[ℂ] F)
  (hφ : Continuous fun q : Square × F ↦ (⟨u q.1, φ q.1 q.2⟩ : C.TotalSpace))

/-- The boundary coordinate is the actual tangent-plane Maslov phase as soon
as the supplied ambient frame carries that plane to the tangent plane of the
section. No phase identity is assumed. -/
theorem determinantSquareCoefficientPhase_eq_maslovPhase
    (s : Q ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hproj : ∀ q, (TopPair.Hom.fst s q).proj = u q)
    {L₀ L L' : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (hL : IsComplexRealForm L) (hL' : IsComplexRealForm L')
    (q : (Q).snd)
    (hplanes : L.map (((φ ((Q).map q)).toLinearEquiv : F →ₗ[ℂ] F).restrictScalars ℝ) = L')
    (hray : (TopPair.Hom.fst s ((Q).map q)).2 ∈ determinantSquareRay h₀ hL') :
    (scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (squaredDeterminantCore C) s
        (squaredDeterminantFrame C u φ hφ) (squaredDeterminantFrameVector_ne_zero C u φ)
        hproj) q : ℂ) = h₀.maslovPhase hL := by
  apply puncturedComplexDirection_eq_maslovPhase_of_mem_ray h₀ hL
  change @Div.div ℂ inferInstance (TopPair.Hom.fst s ((Q).map q)).2
    (LinearMap.det ((φ ((Q).map q)).toLinearEquiv : F →ₗ[ℂ] F) ^ 2) ∈ determinantSquareRay h₀ hL
  exact div_detSq_mem_determinantSquareRay h₀ hL hL'
    (φ ((Q).map q)).toLinearEquiv hplanes hray

/-- An arbitrary complex boundary frame gives the squared normalized
determinant used by the relative operator formula. -/
theorem determinantSquareCoefficientPhase_eq_complexFrameSquaredPhase
    (s : Q ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hproj : ∀ q, (TopPair.Hom.fst s q).proj = u q)
    {L₀ L : Submodule ℝ F} (h₀ : IsComplexRealForm L₀) (hL : IsComplexRealForm L)
    (A : F ≃L[ℂ] F) (q : (Q).snd)
    (hplanes : (L₀.map (A.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ ((Q).map q)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = L)
    (hray : (TopPair.Hom.fst s ((Q).map q)).2 ∈ determinantSquareRay h₀ hL) :
    scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (squaredDeterminantCore C) s
        (squaredDeterminantFrame C u φ hφ) (squaredDeterminantFrameVector_ne_zero C u φ)
        hproj) q = Native.StripAnalysis.complexFrameSquaredPhase A := by
  apply Circle.ext
  rw [determinantSquareCoefficientPhase_eq_maslovPhase C u φ hφ s hproj h₀
    (h₀.map_linearEquiv A.toLinearEquiv) hL q hplanes hray]
  exact (h₀.maslovPhase_map A.toLinearEquiv).trans
    (Native.StripAnalysis.coe_complexFrameSquaredPhase A).symm

section Unitary

variable {n : ℕ} (C₀ : VectorBundleCore ℂ X (EuclideanSpace ℂ (Fin n)) κ)
  (u₀ : C(Square, X))
  (φ₀ : Square → EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
  (hφ₀ : Continuous fun q : Square × EuclideanSpace ℂ (Fin n) ↦
    (⟨u₀ q.1, φ₀ q.1 q.2⟩ : C₀.TotalSpace))

/-- For an actual unitary frame of the coordinate tangent plane, the
normalized section coordinate is its squared determinant. -/
theorem determinantSquareCoefficientPhase_eq_detCircle_sq
    (s : Q ⟶ thomPair ℂ (squaredDeterminantCore C₀).Fiber)
    (hproj : ∀ q, (TopPair.Hom.fst s q).proj = u₀ q)
    (A : Matrix.unitaryGroup (Fin n) ℂ)
    {L : Submodule ℝ (EuclideanSpace ℂ (Fin n))} (hL : IsComplexRealForm L)
    (q : (Q).snd)
    (hplanes : (A : Matrix (Fin n) (Fin n) ℂ).realImage.map
      (((φ₀ ((Q).map q)).toLinearEquiv :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)).restrictScalars ℝ) = L)
    (hray : (TopPair.Hom.fst s ((Q).map q)).2 ∈
      determinantSquareRay (isMaximalTotallyReal_realSubspace (n := Fin n)) hL) :
    scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (squaredDeterminantCore C₀) s
        (squaredDeterminantFrame C₀ u₀ φ₀ hφ₀)
        (squaredDeterminantFrameVector_ne_zero C₀ u₀ φ₀) hproj) q = detCircle A ^ 2 := by
  have hA := Matrix.isMaximalTotallyReal_realImage_iff.2 (UnitaryGroup.det_isUnit A).ne_zero
  apply Subtype.ext
  rw [determinantSquareCoefficientPhase_eq_maslovPhase C₀ u₀ φ₀ hφ₀ s hproj
    (isMaximalTotallyReal_realSubspace (n := Fin n)) hA hL q hplanes hray]
  simp only [Circle.coe_pow, coe_detCircle]
  exact maslovPhase_eq_det_sq A hA rfl

end Unitary

end JainFirst
