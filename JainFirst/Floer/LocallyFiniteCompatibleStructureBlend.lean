module

public import JainFirst.Floer.CompatibleStructureGluing
public import JainFirst.StripCayleyAtlas
import all JainFirst.StripCayleyAtlas
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CayleyPath
import Mathlib.Topology.LocallyFinite

/-! Compatible Cayley interpolation with arbitrary pointwise finite simplex weights. -/

open Bundle Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M ι X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (h₀ : σ.Compatible J₀) (J : ι → X → SmoothAlmostComplexStructure I M)
  (hJ : ∀ i x, σ.Compatible (J i x)) (a : ι → X → ℝ)
  (ha : ∀ i x, 0 ≤ a i x) (hs : ∀ x, ∑ᶠ i, a i x = 1)
  (hf : ∀ x, (support (fun i ↦ a i x)).Finite)

private def blendSupport (x : X) : Finset ι := (hf x).toFinset

private theorem mem_blendSupport {x : X} {i : ι} : i ∈ blendSupport a hf x ↔ a i x ≠ 0 :=
  Set.Finite.mem_toFinset _

include hs in
private theorem sum_blendSupport (x : X) : ∑ i : blendSupport a hf x, a i x = 1 := by
  rw [Finset.sum_coe_sort (blendSupport a hf x) (fun i ↦ a i x)]
  exact (finsum_eq_sum_of_support_subset (fun i ↦ a i x)
    (fun _ h ↦ (mem_blendSupport a hf).2 h)).symm.trans (hs x)

/-- Blend the actual compatible structures using their finite nonzero weights at the chosen point. -/
def locallyFiniteCompatibleStructureBlend (x : X) : SmoothAlmostComplexStructure I M :=
  compatibleStructureBlend (ι := blendSupport a hf x) h₀ (fun i ↦ J i x) (fun i ↦ hJ i x)
    (fun i ↦ a i x) (fun i ↦ ha i x) (sum_blendSupport a hs hf x)

theorem locallyFiniteCompatibleStructureBlend_compatible (x : X) :
    σ.Compatible (locallyFiniteCompatibleStructureBlend h₀ J hJ a ha hs hf x) := by
  unfold locallyFiniteCompatibleStructureBlend
  exact compatibleStructureBlend_compatible _ _ _ _ _ _

private theorem finsum_blendSupport_smul {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (x : X) (u : ι → F) : ∑ i : blendSupport a hf x, a i x • u i = ∑ᶠ i, a i x • u i := by
  rw [Finset.sum_coe_sort (blendSupport a hf x) (fun i ↦ a i x • u i), eq_comm]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply (mem_blendSupport a hf).2
  intro h
  exact hi (show a i x • u i = 0 by rw [h, zero_smul])

/-- The actual weighted structure has the locally finite sum as its Cayley coordinate. -/
theorem locallyFiniteCompatibleStructureBlend_cayley (x : X) (y : M) :
    (J₀.almostComplexStructureAt y).cayley
      ((locallyFiniteCompatibleStructureBlend h₀ J hJ a ha hs hf x).almostComplexStructureAt y) =
      ∑ᶠ i, a i x • (J₀.almostComplexStructureAt y).cayley ((J i x).almostComplexStructureAt y) := by
  rw [locallyFiniteCompatibleStructureBlend,compatibleStructureBlend_cayley]
  exact finsum_blendSupport_smul a hf x (fun i ↦
    (J₀.almostComplexStructureAt y).cayley ((J i x).almostComplexStructureAt y))

/-- All structures with a nonzero weight can agree with one field on a collar or a component cut. -/
theorem locallyFiniteCompatibleStructureBlend_eq_of_support (x : X)
    {K : SmoothAlmostComplexStructure I M} (hK : σ.Compatible K) (h : ∀ i, a i x ≠ 0 → J i x = K) :
    locallyFiniteCompatibleStructureBlend h₀ J hJ a ha hs hf x = K := by
  unfold locallyFiniteCompatibleStructureBlend
  exact compatibleStructureBlend_eq_of_support _ _ _ _ _ _ hK (fun i hi ↦ h i hi)

/-- The reference is preserved at each target point where every active structure is the reference. -/
theorem locallyFiniteCompatibleStructureBlend_endomorphism_eq_ref (x : X) (y : M)
    (h : ∀ i, a i x ≠ 0 → (J i x).toEndomorphism y = J₀.toEndomorphism y) :
    (locallyFiniteCompatibleStructureBlend h₀ J hJ a ha hs hf x).toEndomorphism y =
      J₀.toEndomorphism y := by
  unfold locallyFiniteCompatibleStructureBlend
  exact compatibleStructureBlend_endomorphism_eq_ref _ _ _ _ _ _ y (fun i hi ↦ h i hi)

/-- The actual inverse Cayley formula and its unit denominator on each tangent fibre. -/
theorem locallyFiniteCompatibleStructureBlend_toEndomorphism (x : X) (y : M) :
    let C := ∑ᶠ i, a i x • cayleyFormula (J₀.toEndomorphism y) ((J i x).toEndomorphism y)
    (locallyFiniteCompatibleStructureBlend h₀ J hJ a ha hs hf x).toEndomorphism y =
      UREG.inverseCayleyFormula (J₀.toEndomorphism y) C ∧ IsUnit (1 - C) := by
  let B := locallyFiniteCompatibleStructureBlend h₀ J hJ a ha hs hf x
  have hB := (locallyFiniteCompatibleStructureBlend_compatible h₀ J hJ a ha hs hf x).compatibleAt y
  have hc : (J₀.almostComplexStructureAt y).cayley (B.almostComplexStructureAt y) =
      ∑ i : blendSupport a hf x, a i x • (J₀.almostComplexStructureAt y).cayley ((J i x).almostComplexStructureAt y) := by
    unfold B locallyFiniteCompatibleStructureBlend
    exact compatibleStructureBlend_cayley _ _ _ _ _ _ y
  have h := h₀.toContinuousLinearMap_eq_of_cayley_eq_sum y hB.tames
    (L := fun i : blendSupport a hf x ↦ J i x) (a := fun i ↦ a i x) hc
  have he : LinearMap.toContinuousLinearMap (B.almostComplexStructureAt y).toLinearMap = B.toEndomorphism y :=
    ContinuousLinearMap.coe_injective (B.almostComplexStructureAt_toLinearMap y)
  rw [he, finsum_blendSupport_smul a hf x (fun i ↦
    cayleyFormula (J₀.toEndomorphism y) ((J i x).toEndomorphism y))] at h
  simpa only [UREG.inverseCayleyFormula, B] using h

end JainFirst.Floer

