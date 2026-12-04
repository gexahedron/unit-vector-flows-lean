module

public import JainFirst.Floer.GraphDiscSectionRegularity
public import TauCeti.Analysis.Fredholm.Restriction
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Removing exactly the two marked-source directions

The normalization retains its actual bounded slice and two actual kernel
vectors.  Their explicitly prescribed slice coordinates give a projection
which leaves the CR equation unchanged. Consequently the restricted
operator is onto and its Fredholm index drops by exactly two.

This is the linear source normalization used in marked-disc charts; it
does not by itself construct a nonlinear conformal-quotient chart.
-/

@[expose] public noncomputable section

open Function Module Set TauCeti
open scoped Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The two source vectors and their exact slice, attached to one
retained full operator. -/
structure GraphDiscSliceNormalization (A : X →L[ℝ] Y) where
  slice : X →L[ℝ] (ℝ × ℝ)
  orbit₀ : X
  orbit₁ : X
  kernel₀ : A orbit₀ = 0
  kernel₁ : A orbit₁ = 0
  slice₀ : slice orbit₀ = (1, 0)
  slice₁ : slice orbit₁ = (0, 1)

namespace GraphDiscSliceNormalization

variable {A : X →L[ℝ] Y} (N : GraphDiscSliceNormalization A)

/-- The retained slice has precisely the two prescribed source coordinates. -/
theorem slice_surjective : Surjective N.slice := by
  intro z
  refine ⟨z.1 • N.orbit₀ + z.2 • N.orbit₁, ?_⟩
  rw [map_add, map_smul, map_smul, N.slice₀, N.slice₁]
  exact Prod.ext (by simp) (by simp)

/-- Subtracting the exact source directions preserves the original
operator value and produces a point of the same slice kernel. -/
theorem recovery (x : X) : ∃ y : N.slice.ker, A y.val = A x := by
  let y := x - (N.slice x).1 • N.orbit₀ - (N.slice x).2 • N.orbit₁
  have hy : y ∈ N.slice.ker := by
    change N.slice y = 0
    simp only [y, map_sub, map_smul, N.slice₀, N.slice₁]
    exact Prod.ext (by simp) (by simp)
  refine ⟨⟨y, hy⟩, ?_⟩
  simp only [y, map_sub, map_smul, N.kernel₀, N.kernel₁, smul_zero, sub_zero]

/-- Fredholmness holds for the actual restriction to the retained
closed slice, without an independent sliced-operator assumption. -/
theorem sliced_fredholm (hA : A.IsFredholm) :
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := N.slice.ker) (F := Y)
      (A.comp N.slice.ker.subtypeL) := by
  let : FiniteDimensional ℝ (X ⧸ N.slice.ker) :=
    (N.slice.toLinearMap.quotKerEquivOfSurjective N.slice_surjective).symm.finiteDimensional
  exact hA.comp (N.slice.ker.isFredholm_subtypeL N.slice.isClosed_ker)

/-- The original index drops by exactly the two source directions. -/
theorem sliced_index (hA : A.IsFredholm) :
    ContinuousLinearMap.index (𝕜 := ℝ) (E := N.slice.ker) (F := Y)
      (A.comp N.slice.ker.subtypeL) = A.index - 2 := by
  let e := N.slice.toLinearMap.quotKerEquivOfSurjective N.slice_surjective
  let : FiniteDimensional ℝ (X ⧸ N.slice.ker) := e.symm.finiteDimensional
  have hcodim : finrank ℝ (X ⧸ N.slice.ker) = 2 := by
    rw [e.finrank_eq]
    simp
  have hinc := N.slice.ker.isFredholm_subtypeL N.slice.isClosed_ker
  have hi := hA.index_comp hinc
  change ContinuousLinearMap.index (𝕜 := ℝ) (E := N.slice.ker) (F := Y)
      (A.comp N.slice.ker.subtypeL) = A.index +
    ContinuousLinearMap.index (𝕜 := ℝ) (E := N.slice.ker) (F := X) N.slice.ker.subtypeL at hi
  have hi' : ContinuousLinearMap.index (𝕜 := ℝ) (E := N.slice.ker) (F := X)
      N.slice.ker.subtypeL = -2 := by
    rw [ContinuousLinearMap.index_of_injective (𝕜 := ℝ) (E := N.slice.ker) (F := X)
      N.slice.ker.subtypeL Subtype.val_injective, Submodule.toLinearMap_subtypeL,
      Submodule.range_subtype, hcodim]
    norm_num
  simpa only [hi', sub_eq_add_neg] using hi

/-- Removing the source directions loses no CR right-hand side. -/
theorem sliced_surjective (hA : Surjective A) :
    Surjective (A.comp N.slice.ker.subtypeL) := by
  intro v
  obtain ⟨x, hx⟩ := hA v
  obtain ⟨y, hy⟩ := N.recovery x
  exact ⟨y, hy.trans hx⟩

/-- The three properties concern the same operator and same source slice. -/
theorem sliced_regular (hF : A.IsFredholm) (hS : Surjective A) :
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := N.slice.ker) (F := Y)
      (A.comp N.slice.ker.subtypeL) ∧
    ContinuousLinearMap.index (𝕜 := ℝ) (E := N.slice.ker) (F := Y)
      (A.comp N.slice.ker.subtypeL) = A.index - 2 ∧
    Surjective (A.comp N.slice.ker.subtypeL) :=
  ⟨N.sliced_fredholm hF, N.sliced_index hF, N.sliced_surjective hS⟩

/-- The restricted operator is the derivative of the same nonlinear
section on the actual source slice. -/
theorem residual_hasFDerivAt {f : X → Y} (hf : HasFDerivAt f A 0) :
    HasFDerivAt (fun x : N.slice.ker ↦ f x.val)
      (A.comp N.slice.ker.subtypeL) 0 := by
  change HasFDerivAt (f ∘ N.slice.ker.subtypeL)
    (A.comp N.slice.ker.subtypeL) (0 : N.slice.ker)
  exact hf.comp (0 : N.slice.ker) N.slice.ker.subtypeL.hasFDerivAt

variable {X' Y' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- Carry the same slice and same two vectors through the original
bounded source and target coordinate maps. -/
def conjugate (e : X' ≃L[ℝ] X) (f : Y ≃L[ℝ] Y') :
    GraphDiscSliceNormalization
      (f.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)) where
  slice := N.slice.comp e.toContinuousLinearMap
  orbit₀ := e.symm N.orbit₀
  orbit₁ := e.symm N.orbit₁
  kernel₀ := by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    e.apply_symm_apply, N.kernel₀, map_zero]
  kernel₁ := by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    e.apply_symm_apply, N.kernel₁, map_zero]
  slice₀ := by simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    e.apply_symm_apply] using N.slice₀
  slice₁ := by simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    e.apply_symm_apply] using N.slice₁

end GraphDiscSliceNormalization

end JainFirst.NativeInterface.V2
