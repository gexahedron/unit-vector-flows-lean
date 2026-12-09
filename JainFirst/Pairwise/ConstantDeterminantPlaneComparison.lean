module

public import JainFirst.LineSectionPairHomotopy
import all JainFirst.LineSectionPairHomotopy
public import JainFirst.RelativeLineWindingNaturality
public import JainFirst.DeterminantSquareMapRay
import all JainFirst.DeterminantSquareSection

/-!
# Actual determinant winding under a constant map of boundary planes

SOURCE-ONLY, UNCOMPILED. A fixed complex-linear change of the actual boundary
planes multiplies their squared determinant rays by one fixed nonzero scalar.
That scalar is a genuine complex line bundle automorphism, so it preserves the
positive Thom winding. This lemma asks only for geometric plane maps; it asks
for no Maslov, index, Chern, degree or winding equality. A stage application
must derive its constant plane map from the actual native immersions.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Set TauCeti

namespace JainFirst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Actual pair maps over the same base have equal winding when a single
constant complex map carries all their actual boundary planes to one another.
No assertion that this matrix is a global tangent-bundle map is needed: its
determinant scalar is itself a global complex LINE bundle automorphism. -/
theorem complexLineSectionWinding_pair_eq_of_constantPlaneMap
    {P : TopPair.{0}} {B ι F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (C : VectorBundleCore ℂ B ℂ ι) (g : C(P.fst, B))
    (f t : P ⟶ thomPair ℂ C.Fiber)
    (hpf : ∀ x, (TopPair.Hom.fst f x).proj = g x)
    (hpt : ∀ x, (TopPair.Hom.fst t x).proj = g x)
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (L₁ L₂ : P.snd → Submodule ℝ F)
    (hL₁ : ∀ x, IsComplexRealForm (L₁ x))
    (hL₂ : ∀ x, IsComplexRealForm (L₂ x))
    (htR : ∀ x, thomPairFibreCoordinate C t (P.map x) ∈
      determinantSquareRay h₀ (hL₁ x))
    (hfR : ∀ x, thomPairFibreCoordinate C f (P.map x) ∈
      determinantSquareRay h₀ (hL₂ x))
    (A : F ≃L[ℂ] F)
    (hA : ∀ x, (L₁ x).map
      (A.toLinearEquiv.toLinearMap.restrictScalars ℝ) = L₂ x) :
    complexLineSectionWinding f = complexLineSectionWinding t := by
  let c : ℂ := LinearMap.det (A.toLinearEquiv : F →ₗ[ℂ] F) ^ 2
  have hc : c ≠ 0 :=
    pow_ne_zero 2 A.toLinearEquiv.isUnit_det'.ne_zero
  let φ : ∀ b : B, C.Fiber b ≃L[ℂ] C.Fiber ((ContinuousMap.id B) b) :=
    fun _ ↦ ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ) (Units.mk0 c hc)
  have hφ : Continuous fun z : C.TotalSpace ↦
      (⟨(ContinuousMap.id B) z.proj, φ z.proj z.2⟩ : C.TotalSpace) := by
    change Continuous fun z : C.TotalSpace ↦ (⟨z.proj, c • z.2⟩ : C.TotalSpace)
    exact (continuous_const (y := c)).smul_totalSpace continuous_id
  let k : P ⟶ thomPair ℂ C.Fiber :=
    t ≫ complexLineThomPairMap (ContinuousMap.id B) φ hφ
  have hpk : ∀ x, (TopPair.Hom.fst k x).proj = g x := by
    intro x
    dsimp only [k]
    erw [TopPair.Hom.fst_comp, TopCat.comp_app,
      complexLineThomPairMap_fst_apply]
    exact hpt x
  have hk (x : P.fst) : thomPairFibreCoordinate C k x =
      c * thomPairFibreCoordinate C t x := by
    dsimp only [k]
    erw [thomPairFibreCoordinate, TopPair.Hom.fst_comp, TopCat.comp_app,
      complexLineThomPairMap_fst_apply]
    rfl
  have hkR : ∀ x, thomPairFibreCoordinate C k (P.map x) ∈
      determinantSquareRay h₀ (hL₂ x) := by
    intro x
    rw [hk]
    have h := mul_mem_determinantSquareRay_map h₀ (hL₁ x) A.toLinearEquiv (htR x)
    simpa only [c, hA x] using h
  exact (complexLineSectionWinding_pair_eq_of_determinantRays C g f k hpf hpk
    h₀ L₂ hL₂ hfR hkR).trans
      (complexLineSectionWinding_naturality (ContinuousMap.id B) φ hφ t)

end JainFirst
