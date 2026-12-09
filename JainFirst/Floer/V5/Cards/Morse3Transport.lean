module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Transport of adapted Morse--Smale models

The pullback of an adapted pseudo-gradient along a smooth diffeomorphism is adapted
to the pulled-back function. The diffeomorphism conjugates the complete flows and
carries their stable and unstable sets to each other. Transversality therefore pulls
back as well. These are focused backports of the corresponding newer Tau Ceti proofs,
with a tangent-cone argument using the API of the pinned version.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] TangentSpace

namespace JainFirst.Floer.V5.Morse3

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  {f : N → ℝ} {Y : (y : N) → TangentSpace 𝓘(ℝ, E) y}

/-- A diffeomorphism preserves the index at a critical point of a smooth function. -/
theorem index_comp (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
    {p : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f (e p))
    (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (e p) = 0) :
    manifoldMorseIndex 𝓘(ℝ, E) (f ∘ e) p =
      manifoldMorseIndex 𝓘(ℝ, E) f (e p) :=
  (e.isLocalDiffeomorph p).manifoldMorseIndex_comp (by simp) hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.2 hp)

private def pullbackChart (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
    {p : M} (φ : MorseChart E f (e p)) : MorseChart E (f ∘ e) p where
  toChart := e.toHomeomorph.transOpenPartialHomeomorph φ.toChart
  mem_maximalAtlas := e.transOpenPartialHomeomorph_mem_maximalAtlas φ.mem_maximalAtlas
  mem_source := φ.mem_source
  apply_self := φ.apply_self
  coord := φ.coord
  weight := φ.weight
  weight_eq_neg_one_or_eq_one := φ.weight_eq_neg_one_or_eq_one
  ncard_weight_neg := by
    rw [φ.ncard_weight_neg, index_comp e
      ((φ.contMDiffAt φ.mem_source).of_le (by simp))
      ((φ.mfderiv_eq_zero_iff φ.mem_source).2 rfl)]
  eq_quadratic y hy := by
    exact φ.eq_quadratic (e y) hy

/-- Pulling back a field and its function preserves the exact linear normal form. -/
theorem adapted_mpullback [CompleteSpace E] (hY : IsAdaptedPseudoGradient f Y)
    (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) :
    IsAdaptedPseudoGradient (f ∘ e) (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e Y) where
  contMDiff := hY.contMDiff.mpullback_vectorField e.contMDiff
    (fun _ ↦ e.isInvertible_mfderiv (by simp)) le_rfl
  mvfderiv_apply_lt_zero x hx := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ e) x _ < 0
    rw [e.mfderiv_comp_diffeomorph (by simp), ContinuousLinearMap.comp_apply,
      e.mfderiv_apply_mpullback (by simp)]
    refine hY.mvfderiv_apply_lt_zero (e x) fun h ↦ hx ?_
    rw [e.mfderiv_comp_diffeomorph (by simp), h, ContinuousLinearMap.zero_comp]
  exists_morseChart x hx := by
    have hx' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (e x) = 0 := by
      rw [e.mfderiv_comp_diffeomorph (by simp)] at hx
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := (e.isInvertible_mfderiv (x := x) (by simp)).surjective v
      exact congrArg (fun L ↦ L w) hx
    obtain ⟨φ, hφ⟩ := hY.exists_morseChart (e x) hx'
    refine ⟨pullbackChart e φ, fun y hy ↦ ?_⟩
    dsimp only [pullbackChart]
    change φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.toChart ∘ e) y
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e Y y)) = _
    rw [e.mfderiv_comp_diffeomorph (by simp), ContinuousLinearMap.comp_apply,
      e.mfderiv_apply_mpullback (by simp)]
    exact hφ (e y) hy

set_option allowUnsafeReducibility true in
attribute [local semireducible] TangentSpace

section CompleteFlow

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
  [CompactSpace N] [T2Space N] {g : M → ℝ}
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  (hX : IsAdaptedPseudoGradient g X) (hY : IsAdaptedPseudoGradient f Y)
  (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
  (he : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x (X x) = Y (e x))

include he in
/-- A diffeomorphism intertwining adapted fields conjugates their complete flows. -/
theorem flow_apply (t : ℝ) (p : M) : hY.flow t (e p) = e (hX.flow t p) := by
  rw [hX.flow_apply, hY.flow_apply, ← flowOf_apply, ← flowOf_apply]
  exact (e.apply_flowOf (by simp) (hY.contMDiff.of_le (by simp)) he t p).symm

include he in
/-- Stable sets pull back under a diffeomorphism intertwining the fields. -/
theorem preimage_stable (p : M) :
    e ⁻¹' hY.flow.stableSet (e p) = hX.flow.stableSet p := by
  ext y
  exact e.toHomeomorph.isInducing.map_mem_stableSet_iff fun t z ↦
    (flow_apply hX hY e he t z).symm

include he in
/-- Unstable sets pull back under a diffeomorphism intertwining the fields. -/
theorem preimage_unstable (p : M) :
    e ⁻¹' hY.flow.unstableSet (e p) = hX.flow.unstableSet p := by
  ext y
  exact e.toHomeomorph.isInducing.map_mem_unstableSet_iff fun t z ↦
    (flow_apply hX hY e he t z).symm

set_option allowUnsafeReducibility true in
attribute [local reducible] TangentSpace

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] in
private theorem map_span_tangent_le {S : Set N} {y : N} :
    Submodule.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y : E →L[ℝ] E).toLinearMap
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S y)) ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (e.symm '' S) (e.symm y)) := by
  rw [Submodule.map_span]
  apply Submodule.span_mono
  exact (e.symm.mdifferentiable (by simp) y).hasMFDerivAt.hasMFDerivWithinAt
    |>.mapsTo_mtangentConeAt.image_subset

include he in
/-- Morse--Smale transversality pulls back along a smooth conjugacy of adapted fields. -/
theorem morseSmale_pullback (hs : hY.IsMorseSmale) : hX.IsMorseSmale := by
  refine IsAdaptedPseudoGradient.IsMorseSmale.of_forall fun a b y _ _ hy ↦ ?_
  rw [← preimage_unstable hX hY e he, ← preimage_stable hX hY e he] at hy ⊢
  have ht := hs.span_mtangentConeAt_sup_eq_top hy
  have hu := map_span_tangent_le e (S := hY.flow.unstableSet (e a)) (y := e y)
  have hv := map_span_tangent_le e (S := hY.flow.stableSet (e b)) (y := e y)
  have hle := sup_le_sup hu hv
  rw [← Submodule.map_sup, ht, Submodule.map_top,
    LinearMap.range_eq_top.2 (e.symm.isInvertible_mfderiv (by simp)).surjective] at hle
  rw [eq_top_iff]
  simpa only [e.symm_image_eq_preimage, e.symm_apply_apply] using hle

end CompleteFlow

/-- A Morse--Smale adapted field remains Morse--Smale after pullback. -/
theorem morseSmale_mpullback [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    [CompactSpace N] [T2Space N] (hY : IsAdaptedPseudoGradient f Y)
    (hs : hY.IsMorseSmale) (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) :
    (adapted_mpullback hY e).IsMorseSmale :=
  morseSmale_pullback (adapted_mpullback hY e) hY e
    (e.mfderiv_apply_mpullback (by simp) Y) hs

/-- Uniqueness among all critical points of index zero transports with the function. -/
theorem unique_index_zero_comp (hf : IsMorse 𝓘(ℝ, E) f)
    (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) {p₀ : N}
    (hu : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f p = 0 → p = p₀)
    (p : M) (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ e) p = 0)
    (hi : manifoldMorseIndex 𝓘(ℝ, E) (f ∘ e) p = 0) : p = e.symm p₀ := by
  have hc := mem_criticalPoints_iff_mfderiv_eq_zero.1
    ((e.isLocalDiffeomorph p).mem_criticalPoints_comp_iff (by simp) |>.1
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 hp))
  rw [index_comp e (hf.contMDiff.of_le (by simp) _) hc] at hi
  exact e.injective ((hu (e p) hc hi).trans (e.apply_symm_apply p₀).symm)

end JainFirst.Floer.V5.Morse3
