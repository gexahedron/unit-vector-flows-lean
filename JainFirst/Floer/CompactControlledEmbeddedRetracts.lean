module

public import JainFirst.Floer.CompactControlledSquareHomotopy
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Actual square retractions for noncompact embedded branes

Keep one supplied finite-dimensional ambient embedding of the target.
Compose the two literal smooth brane embeddings with that same embedding,
and take genuine tubular retractions to each of the three images. Neither
the target nor either brane is assumed compact or closed. The separate
compact-image homotopy theorem takes closedness only to obtain its uniform
comparison constant on a prescribed compact set.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem compactControlled_noncompact_retraction
    {E H N F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [Nonempty N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : SmoothEmbedding I 𝓘(ℝ, F) ∞ N F) :
    ∃ (U : Set F) (P : C(U, N)) (h : ∀ x, e x ∈ U),
      IsOpen U ∧ ∀ x, P ⟨e x, h x⟩ = x := by
  obtain ⟨U, hU, heU, _, r, hr, hfix⟩ :=
    e.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let P : C(U, N) :=
    ⟨fun y ↦ r y, continuousOn_iff_continuous_domRestrict.1 hr.continuousOn⟩
  exact ⟨U, P, fun x ↦ heU ⟨x, rfl⟩, hU, hfix⟩

private def compactControlled_comp_ambientEmbedding
    {E H M E₀ H₀ N₀ F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : SmoothEmbedding I 𝓘(ℝ, F) ∞ M F)
    (j : SmoothEmbedding I₀ I ∞ N₀ M) : SmoothEmbedding I₀ 𝓘(ℝ, F) ∞ N₀ F := by
  refine {
    toContMDiffMap := ⟨e ∘ j, e.contMDiff.comp j.contMDiff⟩
    isSmoothEmbedding_toFun := ⟨?_, e.isEmbedding.comp j.isEmbedding⟩ }
  apply (e.contMDiff.comp j.contMDiff).isImmersion_of_injective_mfderiv (by simp)
  intro x
  rw [mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _)
    (j.contMDiff.mdifferentiable (by simp) _)]
  exact (e.isImmersion.mfderiv_injective (by simp) _).comp
    (j.isImmersion.mfderiv_injective (by simp) x)

variable {E H M E₀ H₀ N₀ E₁ H₁ N₁ F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [Nonempty N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [Nonempty N₁]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Construct the three actual tubular retractions using exactly the
supplied ambient embedding and the two literal brane embeddings. This
does not assume a homotopy, a relative-class identity, compactness or
closedness of any of the three manifolds. -/
theorem exists_squareNeighborhoodRetracts_of_ambientEmbedding
    (e : SmoothEmbedding I 𝓘(ℝ, F) ∞ M F)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M) :
    ∃ R : SquareNeighborhoodRetracts M F (range j₀) (range j₁),
      R.embedding = e.toContinuousMap := by
  obtain ⟨U, P, hp, hU, hfix⟩ := compactControlled_noncompact_retraction e
  let e₀ := compactControlled_comp_ambientEmbedding e j₀
  let e₁ := compactControlled_comp_ambientEmbedding e j₁
  obtain ⟨U₀, P₀, h₀, hU₀, hfix₀⟩ := compactControlled_noncompact_retraction e₀
  obtain ⟨U₁, P₁, h₁, hU₁, hfix₁⟩ := compactControlled_noncompact_retraction e₁
  let S₀ : C(U₀, range j₀) := ⟨fun y ↦ ⟨j₀ (P₀ y), mem_range_self _⟩,
    (j₀.contMDiff.continuous.comp P₀.continuous).subtype_mk _⟩
  let S₁ : C(U₁, range j₁) := ⟨fun y ↦ ⟨j₁ (P₁ y), mem_range_self _⟩,
    (j₁.contMDiff.continuous.comp P₁.continuous).subtype_mk _⟩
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
  refine ⟨{
    embedding := e.toContinuousMap
    ambientDomain := U
    ambientOpen := hU
    ambient := P
    ambient_mem := hp
    ambient_fix := hfix
    sideDomain := domain
    sideOpen := fun b ↦ by cases b <;> first | exact hU₀ | exact hU₁
    side := side
    side_mem := hs
    side_fix := ?_ }, rfl⟩
  intro b
  cases b
  · rintro ⟨_, z, rfl⟩
    exact Subtype.ext (congrArg j₀ (hfix₀ z))
  · rintro ⟨_, z, rfl⟩
    exact Subtype.ext (congrArg j₁ (hfix₁ z))

/-- The compact-controlled comparison's actual retraction package is
available for the supplied ambient and brane embeddings. -/
theorem nonempty_squareNeighborhoodRetracts_of_ambientEmbedding
    (e : SmoothEmbedding I 𝓘(ℝ, F) ∞ M F)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M) :
    Nonempty (SquareNeighborhoodRetracts M F (range j₀) (range j₁)) := by
  obtain ⟨R, _⟩ := exists_squareNeighborhoodRetracts_of_ambientEmbedding e j₀ j₁
  exact ⟨R⟩

end JainFirst.Floer
