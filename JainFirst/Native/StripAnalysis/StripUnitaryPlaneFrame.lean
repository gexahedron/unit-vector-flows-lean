module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean
public import Mathlib.Analysis.Matrix.Normed

/-! Smooth orthonormalization of exact Lagrangian plane frames gives unitary matrices. -/

public noncomputable section

open Complex Function Matrix Module Set TauCeti WithLp
open scoped ContDiff Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

/-- The real image of a complex matrix really is the real span of its columns,
in the Euclidean norm used to orthonormalize the plane. -/
theorem realImage_eq_span_columns {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.realImage = Submodule.span ℝ (range fun j ↦ (toLp 2 fun i ↦ M i j : EuclideanSpace ℂ (Fin n))) := by
  apply Submodule.ext
  intro v
  rw [Matrix.mem_realImage_iff_exists_mulVec, Submodule.mem_span_range_iff_exists_fun]
  have h (a : Fin n → ℝ) :
      (toLp 2 (M *ᵥ fun k ↦ (a k : ℂ)) : EuclideanSpace ℂ (Fin n)) =
        ∑ j, a j • (toLp 2 fun i ↦ M i j : EuclideanSpace ℂ (Fin n)) := by
    ext i
    change (M *ᵥ fun k ↦ (a k : ℂ)) i =
      (∑ j, a j • (toLp 2 fun i ↦ M i j : EuclideanSpace ℂ (Fin n))) i
    simp [Matrix.mulVec, dotProduct, Complex.real_smul, mul_comm]
  exact exists_congr fun a ↦ by rw [h]

/-- A smooth injective real frame of an isotropic half-dimensional plane in
the complex Euclidean fibre has a smooth unitary frame of that exact plane.
Any exact constant part of the frame remains constant. -/
theorem exists_smooth_unitary_of_realPlaneFrame {n : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))
    (hA : ContDiff ℝ ∞ A) (hi : ∀ s, Injective (A s))
    (hIso : ∀ s, ∀ x ∈ (A s).range, ∀ y ∈ (A s).range, (inner ℂ x y).im = 0) :
    ∃ U : ℝ → Matrix.unitaryGroup (Fin n) ℂ,
      ContDiff ℝ ∞ (fun s ↦ (U s : Matrix (Fin n) (Fin n) ℂ)) ∧
      (∀ s, (U s : Matrix (Fin n) (Fin n) ℂ).realImage = (A s).range) ∧
      ∀ s t, A s = A t → U s = U t := by
  classical
  let E := EuclideanSpace ℂ (Fin n)
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let a (s : ℝ) (i : Fin n) := A s (b i)
  have hCol (i : Fin n) : ContDiff ℝ ∞ (fun s ↦ a s i) := hA.clm_apply contDiff_const
  have hLI (s : ℝ) : LinearIndependent ℝ (a s) :=
    b.toBasis.linearIndependent.map' (A s).toLinearMap (LinearMap.ker_eq_bot.mpr (hi s))
  let w (s : ℝ) := InnerProductSpace.gramSchmidtNormed ℝ (a s)
  have hw (i : Fin n) : ContDiff ℝ ∞ (fun s ↦ w s i) :=
    ContDiff.gramSchmidtNormed i (fun j _ ↦ hCol j) (fun s ↦ (hLI s).linearIndepOn _)
  have hwspan (s : ℝ) : Submodule.span ℝ (range (w s)) = (A s).range := by
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
    change Submodule.span ℝ (range ((A s).toLinearMap ∘ b)) = (A s).range
    rw [Set.range_comp, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis,
      Basis.span_eq, Submodule.map_top]
  have hwR (s : ℝ) : Orthonormal ℝ (w s) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal (hLI s)
  have hwMem (s : ℝ) (i : Fin n) : w s i ∈ (A s).range :=
    hwspan s ▸ Submodule.subset_span (mem_range_self i)
  have hwC (s : ℝ) : Orthonormal ℂ (w s) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hr := orthonormal_iff_ite.mp (hwR s) i j
    have him := hIso s _ (hwMem s i) _ (hwMem s j)
    apply Complex.ext
    · change (inner ℂ (w s i) (w s j)).re = _
      change (inner ℂ (w s i) (w s j)).re = _ at hr
      rw [hr]
      split_ifs <;> simp
    · rw [him]
      split_ifs <;> simp
  let M (s : ℝ) : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ w s j i
  have hM (s : ℝ) : M s ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext i j
    have hij := orthonormal_iff_ite.mp (hwC s) i j
    rw [PiLp.inner_apply] at hij
    rw [show star (M s) = (M s)ᴴ from rfl]
    simpa only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.inner_apply', starRingEnd_apply, Matrix.one_apply] using hij
  let U (s : ℝ) : Matrix.unitaryGroup (Fin n) ℂ := ⟨M s, hM s⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    exact ((EuclideanSpace.proj i : E →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp (hw j)
  · intro s
    change (M s).realImage = (A s).range
    rw [realImage_eq_span_columns]
    convert hwspan s using 4
  · intro s t h
    apply Subtype.ext
    have he : a s = a t := funext fun i ↦ DFunLike.congr_fun h (b i)
    change M s = M t
    simp [M, w, he]

end JainFirst.Native.StripAnalysis

