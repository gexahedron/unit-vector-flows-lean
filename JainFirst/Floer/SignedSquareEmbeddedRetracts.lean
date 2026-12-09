module

public import JainFirst.Floer.SignedSquareCloseHomotopy
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.TubularNeighborhood.DeformationRetract
import TauCeti.Geometry.Manifold.TubularNeighborhood.WholeBundle.Basic

/-!
# Actual retracts for compact embedded boundary conditions

One Euclidean embedding of the compact target supplies the ambient
projection. Embedding the two labels with that same map gives separate
projections onto the actual labelled subspaces, whether or not they meet.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem exists_euclidean_retraction {F E H N : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace N] [CompactSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    {i : N → F} (hi : ContMDiff I 𝓘(ℝ, F) ∞ i)
    (hD : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) i x)) (hI : Injective i) :
    ∃ (U : Set F) (R : C(U, N)) (h : ∀ x, i x ∈ U),
      IsOpen U ∧ ∀ x, R ⟨i x, h x⟩ = x := by
  obtain ⟨f, T, -⟩ := exists_isTubularNeighborhood_wholeNormalBundle_subset
    (hi.of_le (by norm_num)) hD hI isOpen_univ (subset_univ _)
  exact ⟨_, T.retraction, T.f_mem_range, T.isOpenEmbedding.isOpen_range, T.retraction_apply_f⟩

variable {E H M E₀ H₀ N₀ E₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [CompactSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [CompactSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : N₀ → M} {j₁ : N₁ → M}

/-- The three tubular retractions exist for the actual ranges of the two
compact smooth embeddings; the statement does not postulate compatible
tubular choices or require disjoint boundary conditions. -/
theorem exists_squareNeighborhoodRetracts_of_smoothEmbedding
    (hj₀ : IsSmoothEmbedding I₀ I ∞ j₀) (hj₁ : IsSmoothEmbedding I₁ I ∞ j₁) :
    ∃ n : ℕ, Nonempty (SquareNeighborhoodRetracts M (EuclideanSpace ℝ (Fin n))
      (range j₀) (range j₁)) := by
  obtain ⟨n, e, he, hemb, heD⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let F := EuclideanSpace ℝ (Fin n)
  obtain ⟨U, P, hp, hU, hfix⟩ := exists_euclidean_retraction he heD hemb.injective
  have hj₀Smooth := hj₀.isImmersion.contMDiff
  have hj₁Smooth := hj₁.isImmersion.contMDiff
  have he₀ : ContMDiff I₀ 𝓘(ℝ, F) ∞ (e ∘ j₀) := he.comp hj₀Smooth
  have he₁ : ContMDiff I₁ 𝓘(ℝ, F) ∞ (e ∘ j₁) := he.comp hj₁Smooth
  have heD₀ (x : N₀) : Injective (mfderiv I₀ 𝓘(ℝ, F) (e ∘ j₀) x) := by
    rw [mfderiv_comp x (he.mdifferentiable (by simp) _) (hj₀Smooth.mdifferentiable (by simp) _)]
    exact (heD _).comp (hj₀.isImmersion.mfderiv_injective (by simp) x)
  have heD₁ (x : N₁) : Injective (mfderiv I₁ 𝓘(ℝ, F) (e ∘ j₁) x) := by
    rw [mfderiv_comp x (he.mdifferentiable (by simp) _) (hj₁Smooth.mdifferentiable (by simp) _)]
    exact (heD _).comp (hj₁.isImmersion.mfderiv_injective (by simp) x)
  obtain ⟨U₀, P₀, h₀, hU₀, hfix₀⟩ := exists_euclidean_retraction he₀ heD₀
    (hemb.injective.comp hj₀.isEmbedding.injective)
  obtain ⟨U₁, P₁, h₁, hU₁, hfix₁⟩ := exists_euclidean_retraction he₁ heD₁
    (hemb.injective.comp hj₁.isEmbedding.injective)
  let S₀ : C(U₀, range j₀) := ⟨fun y ↦ ⟨j₀ (P₀ y), mem_range_self _⟩,
    (hj₀Smooth.continuous.comp P₀.continuous).subtype_mk _⟩
  let S₁ : C(U₁, range j₁) := ⟨fun y ↦ ⟨j₁ (P₁ y), mem_range_self _⟩,
    (hj₁Smooth.continuous.comp P₁.continuous).subtype_mk _⟩
  let domain : Bool → Set F := Bool.rec U₀ U₁
  let side : ∀ b, C(↥(domain b), ↥(squareRetractLabel (range j₀) (range j₁) b)) :=
    fun b ↦ by
      cases b
      · exact S₀
      · exact S₁
  have hs₀ (x : range j₀) : e x.val ∈ U₀ := by
    rcases x with ⟨_, z, rfl⟩
    exact h₀ z
  have hs₁ (x : range j₁) : e x.val ∈ U₁ := by
    rcases x with ⟨_, z, rfl⟩
    exact h₁ z
  have hs (b : Bool) (x : squareRetractLabel (range j₀) (range j₁) b) : e x.val ∈ domain b :=
    (by cases b <;> first | exact hs₀ x | exact hs₁ x)
  refine ⟨n, ⟨{
    embedding := ⟨e, he.continuous⟩
    ambientDomain := U
    ambientOpen := hU
    ambient := P
    ambient_mem := hp
    ambient_fix := hfix
    sideDomain := domain
    sideOpen := fun b ↦ by cases b <;> first | exact hU₀ | exact hU₁
    side := side
    side_mem := hs
    side_fix := ?_ }⟩⟩
  intro b
  cases b
  · rintro ⟨_, z, rfl⟩
    exact Subtype.ext (congrArg j₀ (hfix₀ z))
  · rintro ⟨_, z, rfl⟩
    exact Subtype.ext (congrArg j₁ (hfix₁ z))

end JainFirst.Floer
