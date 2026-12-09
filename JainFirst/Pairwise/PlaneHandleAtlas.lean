module

public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Immersion.ModelChange
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-! Smooth atlases for a closed subset covered by open Lagrangian pieces. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold

set_option autoImplicit false

namespace JainFirst.Pairwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

section Gluing

variable {F H' A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {U : A → Type*} [∀ a, TopologicalSpace (U a)] [∀ a, ChartedSpace H' (U a)]
  [∀ a, IsManifold J ∞ (U a)]

/-- A closed subset covered by relatively open Lagrangian embeddings inherits a smooth atlas.
Its inclusion in the ambient manifold is a proper Lagrangian embedding. -/
theorem exists_lagrangianSubsetAtlas_of_openPieces
    (S : Set M) (hS : IsClosed S) (φ : ∀ a, U a → S)
    (hφ : ∀ a, IsOpenEmbedding (φ a)) (hcover : ∀ s, ∃ a x, φ a x = s)
    (hL : ∀ a, hσ.IsLagrangianEmbedding J ((Subtype.val : S → M) ∘ φ a)) :
    ∃ c : ChartedSpace H' S,
      letI := c
      IsManifold J ∞ S ∧ hσ.IsLagrangianEmbedding J (Subtype.val : S → M) ∧
        IsProperMap (Subtype.val : S → M) := by
  let g : S → M := Subtype.val
  have hdeck := exists_contMDiffAt_transition_of_isImmersion hφ
    (g := g) (fun a ↦ (hL a).isImmersion)
  let c : ChartedSpace H' S := chartedSpaceOfIsOpenEmbedding hφ hcover
  let : ChartedSpace H' S := c
  let : IsManifold J ∞ S := isManifold_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck
  have hlocal (a : A) : IsLocalDiffeomorph J J ∞ (φ a) :=
    isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck a
  refine ⟨c, inferInstance, ⟨?_, IsEmbedding.subtypeVal, ?_⟩, hS.isProperMap_subtypeVal⟩
  · refine isImmersion_iff_forall_isImmersionAt.2 fun s ↦ ?_
    obtain ⟨a, x, rfl⟩ := hcover s
    exact (isImmersionAt_comp_isLocalDiffeomorphAt_iff (hlocal a x)).1
      ((hL a).isImmersion.isImmersionAt x)
  · refine SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.2 fun s ↦ ?_
    obtain ⟨a, x, rfl⟩ := hcover s
    change (hσ.symplecticFormAt (g (φ a x))).IsLagrangian (mfderiv J I g (φ a x)).range
    rw [← (hlocal a x).range_mfderiv_comp (g := g) (by simp)]
    exact SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.1 (hL a).isLagrangianMap x

end Gluing

/-- A boundaryless Lagrangian piece can be read locally in any linearly equivalent model.
The new parametrization is still open into the subset and covers the given point. -/
theorem exists_lagrangianModelPatch_of_openEmbedding
    {F F' H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (S : Set M) (φ : N → S) (hφ : IsOpenEmbedding φ)
    (hL : hσ.IsLagrangianEmbedding J ((Subtype.val : S → M) ∘ φ))
    (e : F ≃L[ℝ] F') (x : N) :
    ∃ (V : Opens F') (ψ : V → S), IsOpenEmbedding ψ ∧ φ x ∈ range ψ ∧
      hσ.IsLagrangianEmbedding 𝓘(ℝ, F') ((Subtype.val : S → M) ∘ ψ) := by
  let c := extChartPartialDiffeomorph J ∞ x
  let p := c.trans (e.toPartialDiffeomorph (n := ∞))
  let W : Opens N := ⟨p.source, p.open_source⟩
  let V : Opens F' := ⟨p.target, p.open_target⟩
  let μ : V ≃ₘ⟮𝓘(ℝ, F'), J⟯ W := p.toDiffeomorphSourceTarget.symm
  have hx : x ∈ p.source := by
    rw [PartialDiffeomorph.trans_source]
    refine ⟨(mem_extChartPartialDiffeomorph_source J ∞ x).2 BoundarylessManifold.isInteriorPoint, ?_⟩
    change c x ∈ (e.toPartialDiffeomorph (n := ∞)).toPartialEquiv.source
    rw [ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
    exact mem_univ _
  let ψ : V → S := φ ∘ (Subtype.val : W → N) ∘ μ
  refine ⟨V, ψ, hφ.comp (W.isOpenEmbedding'.comp μ.toHomeomorph.isOpenEmbedding), ?_, ?_⟩
  · exact ⟨μ.symm ⟨x, hx⟩, congrArg (fun y : W ↦ φ y) (μ.apply_symm_apply ⟨x, hx⟩)⟩
  let g : W → M := ((Subtype.val : S → M) ∘ φ) ∘ Subtype.val
  have hg : hσ.IsLagrangianEmbedding J g := hL.comp_subtype_val W
  have he : e.symm '' range 𝓘(ℝ, F') = range J := by
    rw [J.range_eq_univ, (𝓘(ℝ, F')).range_eq_univ, image_univ]
    exact e.symm.surjective.range_eq
  change hσ.IsLagrangianEmbedding 𝓘(ℝ, F') (g ∘ μ)
  refine ⟨?_, hg.isEmbedding.comp μ.toHomeomorph.isEmbedding, ?_⟩
  · exact isImmersion_iff_forall_isImmersionAt.2 fun y ↦
      isImmersionAt_comp_diffeomorph_of_image_range_eq e.symm he μ le_rfl
        (hg.isImmersion.isImmersionAt (μ y))
  · refine SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.2 fun y ↦ ?_
    change (hσ.symplecticFormAt (g (μ y))).IsLagrangian (mfderiv 𝓘(ℝ, F') I (g ∘ μ) y).range
    rw [(μ.isLocalDiffeomorph y).range_mfderiv_comp (by simp)]
    exact SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.1 hg.isLagrangianMap (μ y)

/-- Pointwise plane patches give the atlas on the plane handle and the proper embedding of its
closed carrier. -/
theorem exists_planeHandleAtlas (S : Set M) (hS : IsClosed S)
    (hpatch : ∀ s : S, ∃ (V : Opens (ℝ × ℝ)) (φ : V → S),
      IsOpenEmbedding φ ∧ s ∈ range φ ∧
        hσ.IsLagrangianEmbedding 𝓘(ℝ, ℝ × ℝ) ((Subtype.val : S → M) ∘ φ)) :
    ∃ c : ChartedSpace (ℝ × ℝ) S,
      letI := c
      IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ S ∧
        hσ.IsLagrangianEmbedding 𝓘(ℝ, ℝ × ℝ) (Subtype.val : S → M) ∧
        IsProperMap (Subtype.val : S → M) := by
  classical
  choose V φ hφ hcover hL using hpatch
  exact exists_lagrangianSubsetAtlas_of_openPieces hσ S hS φ hφ
    (fun s ↦ ⟨s, hcover s⟩) hL

end JainFirst.Pairwise
