module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CayleyPath
import Mathlib.Analysis.Convex.Combination

/-! Finite simplex weights preserve compatibility in the compatible Cayley coordinates. -/

public noncomputable section

open Bundle Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (h₀ : σ.Compatible J₀) {ι : Type*} [Fintype ι]
  (J : ι → SmoothAlmostComplexStructure I M) (hJ : ∀ i, σ.Compatible (J i))
  (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (haSum : ∑ i, a i = 1)

private def compatibleBlendAt (x : M) :
    {K : AlmostComplexStructure (TangentSpace I x) // (h₀.isNondegenerate.symplecticFormAt x).Compatible K} :=
  (h₀.compatibleAt x).compatibleCayleyEquiv.symm
    ⟨∑ i, a i • (J₀.almostComplexStructureAt x).cayley ((J i).almostComplexStructureAt x),
      (h₀.compatibleAt x).tames.convex_compatibleCayleyBall.sum_mem
        (fun i _ ↦ ha i) haSum (fun i _ ↦
          ((h₀.compatibleAt x).cayley_mem_compatibleCayleyBall_iff ((hJ i).compatibleAt x).tames).2
            ((hJ i).compatibleAt x))⟩

private theorem compatibleBlendAt_cayley (x : M) :
    (J₀.almostComplexStructureAt x).cayley (compatibleBlendAt h₀ J hJ a ha haSum x).val =
      ∑ i, a i • (J₀.almostComplexStructureAt x).cayley ((J i).almostComplexStructureAt x) := by
  rw [compatibleBlendAt, ← (h₀.compatibleAt x).compatibleCayleyEquiv_apply_coe, Equiv.apply_symm_apply]

/-- Blend compatible structures with the given simplex weights in their Cayley coordinates. -/
def compatibleStructureBlend : SmoothAlmostComplexStructure I M where
  toEndomorphism := ⟨fun x ↦ LinearMap.toContinuousLinearMap (compatibleBlendAt h₀ J hJ a ha haSum x).val.toLinearMap,
    fun x ↦ h₀.contMDiffAt_of_cayley_eq_sum (b := id) (L := fun i _ ↦ J i) (a := fun i _ ↦ a i)
      (fun y ↦ (compatibleBlendAt h₀ J hJ a ha haSum y).property.tames) (fun i _ ↦ (hJ i).tames)
      (compatibleBlendAt_cayley h₀ J hJ a ha haSum) contMDiffAt_id
      (fun _ ↦ contMDiffAt_const) (fun i ↦ (J i).toEndomorphism.contMDiff x)⟩
  square_neg x := by
    ext v
    exact (compatibleBlendAt h₀ J hJ a ha haSum x).val.apply_apply v

private theorem almostComplexAt_compatibleStructureBlend (x : M) :
    (compatibleStructureBlend h₀ J hJ a ha haSum).almostComplexStructureAt x =
      (compatibleBlendAt h₀ J hJ a ha haSum x).val := by
  apply AlmostComplexStructure.toLinearMap_injective
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  exact LinearMap.coe_toContinuousLinearMap _

theorem compatibleStructureBlend_compatible : σ.Compatible (compatibleStructureBlend h₀ J hJ a ha haSum) := by
  apply h₀.isNondegenerate.compatible_iff.mpr
  intro x
  rw [almostComplexAt_compatibleStructureBlend]
  exact (compatibleBlendAt h₀ J hJ a ha haSum x).property

theorem compatibleStructureBlend_cayley (x : M) :
    (J₀.almostComplexStructureAt x).cayley ((compatibleStructureBlend h₀ J hJ a ha haSum).almostComplexStructureAt x) =
      ∑ i, a i • (J₀.almostComplexStructureAt x).cayley ((J i).almostComplexStructureAt x) := by
  rw [almostComplexAt_compatibleStructureBlend]
  exact compatibleBlendAt_cayley h₀ J hJ a ha haSum x

/-- At a simplex vertex the blended structure is exactly the chosen structure. -/
theorem compatibleStructureBlend_eq_single (i : ι) (h₁ : a i = 1) (hz : ∀ j, j ≠ i → a j = 0) :
    compatibleStructureBlend h₀ J hJ a ha haSum = J i := by
  apply SmoothAlmostComplexStructure.ext_almostComplexStructureAt
  intro x
  apply (h₀.compatibleAt x).eq_of_cayley_eq
    ((compatibleStructureBlend_compatible h₀ J hJ a ha haSum).compatibleAt x).tames ((hJ i).compatibleAt x).tames
  rw [compatibleStructureBlend_cayley, Finset.sum_eq_single i]
  · rw [h₁, one_smul]
  · intro j _ hj
    rw [hz j hj, zero_smul]
  · simp

/-- The blend keeps the reference structure at each target point where all participating
structures keep it. This is a pointwise statement on the actual tangent-endomorphism fibre. -/
theorem compatibleStructureBlend_endomorphism_eq_ref (x : M)
    (h : ∀ i, a i ≠ 0 → (J i).toEndomorphism x = J₀.toEndomorphism x) :
    (compatibleStructureBlend h₀ J hJ a ha haSum).toEndomorphism x = J₀.toEndomorphism x := by
  have he (i : ι) (hi : a i ≠ 0) : (J i).almostComplexStructureAt x = J₀.almostComplexStructureAt x := by
    apply AlmostComplexStructure.toLinearMap_injective
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap, h i hi]
  have hblend : (compatibleStructureBlend h₀ J hJ a ha haSum).almostComplexStructureAt x =
      J₀.almostComplexStructureAt x := by
    apply (h₀.compatibleAt x).eq_of_cayley_eq
      ((compatibleStructureBlend_compatible h₀ J hJ a ha haSum).compatibleAt x).tames (h₀.compatibleAt x).tames
    rw [compatibleStructureBlend_cayley, AlmostComplexStructure.cayley_self]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : a i = 0
    · rw [hi, zero_smul]
    · rw [he i hi, AlmostComplexStructure.cayley_self, smul_zero]
  ext v
  simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
    congrArg (fun K : AlmostComplexStructure (TangentSpace I x) ↦ K v) hblend

omit J hJ a ha haSum in
/-- Smooth dependence of the whole finite blend along a smooth family of target points. -/
theorem compatibleStructureBlend_contMDiffAt {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    (J : ι → N → SmoothAlmostComplexStructure I M) (hJ : ∀ i y, σ.Compatible (J i y))
    (a : ι → N → ℝ) (ha : ∀ i y, 0 ≤ a i y) (haSum : ∀ y, ∑ i, a i y = 1)
    {b : N → M} {y₀ : N} (hb : ContMDiffAt IN I ∞ b y₀)
    (haSmooth : ∀ i, ContMDiffAt IN 𝓘(ℝ) ∞ (a i) y₀)
    (hJSmooth : ∀ i, ContMDiffAt IN (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (b y) ((J i y).toEndomorphism (b y))) y₀) :
    ContMDiffAt IN (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (b y) ((compatibleStructureBlend h₀ (fun i ↦ J i y) (fun i ↦ hJ i y)
          (fun i ↦ a i y) (fun i ↦ ha i y) (haSum y)).toEndomorphism (b y))) y₀ := by
  exact h₀.contMDiffAt_of_cayley_eq_sum (L := J) (a := a)
    (fun y ↦ (compatibleBlendAt h₀ (fun i ↦ J i y) (fun i ↦ hJ i y)
      (fun i ↦ a i y) (fun i ↦ ha i y) (haSum y) (b y)).property.tames)
    (fun i y ↦ (hJ i y).tames) (fun y ↦ compatibleBlendAt_cayley h₀ (fun i ↦ J i y)
      (fun i ↦ hJ i y) (fun i ↦ a i y) (fun i ↦ ha i y) (haSum y) (b y)) hb haSmooth hJSmooth

end JainFirst.Floer

