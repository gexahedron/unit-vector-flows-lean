module

public import JainFirst.Floer.V5.Cards.Morse3Transport
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Metric
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.ModelTransport
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all TauCeti.Geometry.Manifold.Morse.Lemma

/-!
# Morse data under changes of the vector-space model

Smooth diffeomorphisms may have different, isomorphic model spaces. Their differential
identifies the critical Hessians, so the Morse index is unchanged. A Morse chart pulls
back after an invertible linear change of its target and a reindexing of its weights.
This is needed when finite products are split or reassembled.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5.Morse3

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] {f : N → ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- The Morse index is unchanged under a diffeomorphism with different model spaces. -/
theorem index_comp_models (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) {p : M}
    (hf : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 f (e p))
    (hp : mfderiv 𝓘(ℝ, F) 𝓘(ℝ) f (e p) = 0) :
    manifoldMorseIndex 𝓘(ℝ, E) (f ∘ e) p =
      manifoldMorseIndex 𝓘(ℝ, F) f (e p) := by
  let D := e.mfderivToContinuousLinearEquiv (by simp) p
  let Q := (criticalHessian 𝓘(ℝ, F) f (e p)).toBilinForm.toQuadraticMap
  have hQ : (criticalHessian 𝓘(ℝ, E) (f ∘ e) p).toBilinForm.toQuadraticMap =
      Q.comp D.toLinearEquiv.toLinearMap := by
    ext v
    change criticalHessian 𝓘(ℝ, E) (f ∘ e) p v v =
      criticalHessian 𝓘(ℝ, F) f (e p) (D v) (D v)
    have hD : (D : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, F) (e p)) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e p := e.mfderivToContinuousLinearEquiv_coe (by simp)
    rw [show D v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e p v from congrArg (fun T ↦ T v) hD]
    exact criticalHessian_comp_apply rfl hf (e.contMDiff.of_le (by simp) p)
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 hp) v v
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian,
    manifoldMorseIndex_eq_sigNeg_criticalHessian, hQ]
  exact (QuadraticMap.Equivalent.sigNeg_eq
    ⟨QuadraticMap.isometryEquivOfCompLinearEquiv Q D.toLinearEquiv⟩).symm

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- A Morse function pulls back along a diffeomorphism with different model spaces. -/
theorem isMorse_comp_models (hf : IsMorse 𝓘(ℝ, F) f)
    (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) : IsMorse 𝓘(ℝ, E) (f ∘ e) := by
  rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints]
  refine ⟨(hf.contMDiff.comp e.contMDiff).contMDiffOn, fun p _ hp ↦ ?_⟩
  have hp' := ((e.isLocalDiffeomorph p).mem_criticalPoints_comp_iff (by simp)).1 hp
  have hnd := hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hp'
  have H := hnd.isInvertible_criticalHessian
  refine IsManifoldNondegenerateCriticalPoint.of_nondegenerate_criticalHessian
    ((hf.contMDiff.comp e.contMDiff).of_le (by simp) p) hp fun v hv ↦ ?_
  apply (e.isInvertible_mfderiv (x := p) (by simp)).injective
  apply H.injective
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨w, rfl⟩ := (e.isInvertible_mfderiv (x := p) (by simp)).surjective u
  simpa only [map_zero, zero_apply] using
    (criticalHessian_comp_apply rfl (hf.contMDiff.of_le (by simp) (e p))
      (e.contMDiff.of_le (by simp) p) hp' v w).symm.trans (hv w)

set_option allowUnsafeReducibility true in
attribute [local reducible] TangentSpace

private def modelPullbackChart (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (L : E ≃L[ℝ] F) {p : M} (φ : MorseChart F f (e p)) :
    MorseChart E (f ∘ e) p := by
  let c := e.toHomeomorph.transOpenPartialHomeomorph
    (φ.toChart.trans L.symm.toHomeomorph.toOpenPartialHomeomorph)
  let s := finCongr L.toLinearEquiv.finrank_eq
  refine
    { toChart := c
      mem_maximalAtlas := ?_
      mem_source := by simp [c]
      apply_self := by simp [c]
      coord := (L.toLinearEquiv.trans φ.coord).trans (LinearEquiv.funCongrLeft ℝ ℝ s)
      weight := φ.weight ∘ s
      weight_eq_neg_one_or_eq_one := fun i ↦ φ.weight_eq_neg_one_or_eq_one (s i)
      ncard_weight_neg := ?_
      eq_quadratic := ?_ }
  · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    constructor
    · exact (L.symm.contDiff.contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas φ.mem_maximalAtlas).comp
          e.contMDiff.contMDiffOn fun _ h ↦ h.1))
    · exact e.symm.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas φ.mem_maximalAtlas).comp
          L.contDiff.contMDiff.contMDiffOn fun _ h ↦ h.2)
  · rw [index_comp_models e ((φ.contMDiffAt φ.mem_source).of_le (by simp))
      ((φ.mfderiv_eq_zero_iff φ.mem_source).2 rfl), ← φ.ncard_weight_neg]
    change (s ⁻¹' {i | φ.weight i < 0}).ncard = _
    exact ncard_preimage_of_injective_subset_range s.injective (by simp)
  · intro y hy
    rw [Function.comp_apply, φ.eq_quadratic (e y) hy.1]
    congr 2
    rw [← Equiv.sum_comp s]
    apply Finset.sum_congr rfl
    intro i _
    simp [c, s]

omit [FiniteDimensional ℝ F] in
/-- An adapted pseudo-gradient pulls back even when the two model spaces differ. -/
theorem adapted_mpullback_models {Y : (y : N) → TangentSpace 𝓘(ℝ, F) y}
    (hY : IsAdaptedPseudoGradient f Y) (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    IsAdaptedPseudoGradient (f ∘ e) (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, F) e Y) where
  contMDiff := hY.contMDiff.mpullback_vectorField e.contMDiff
    (fun _ ↦ e.isInvertible_mfderiv (by simp)) le_rfl
  mvfderiv_apply_lt_zero x hx := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ e) x _ < 0
    rw [e.mfderiv_comp_diffeomorph (by simp), ContinuousLinearMap.comp_apply,
      e.mfderiv_apply_mpullback (by simp)]
    refine hY.mvfderiv_apply_lt_zero (e x) fun h ↦ hx ?_
    rw [e.mfderiv_comp_diffeomorph (by simp), h, ContinuousLinearMap.zero_comp]
  exists_morseChart x hx := by
    have hx' : mfderiv 𝓘(ℝ, F) 𝓘(ℝ) f (e x) = 0 := by
      rw [e.mfderiv_comp_diffeomorph (by simp)] at hx
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := (e.isInvertible_mfderiv (x := x) (by simp)).surjective v
      exact congrArg (fun D ↦ D w) hx
    obtain ⟨φ, hφ⟩ := hY.exists_morseChart (e x) hx'
    let L : E ≃L[ℝ] F := e.mfderivToContinuousLinearEquiv (by simp) x
    refine ⟨modelPullbackChart e L φ, fun y hy ↦ ?_⟩
    have hD : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (L.symm ∘ φ.toChart ∘ e) y
        (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, F) e Y y) =
          L.symm (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) φ.toChart (e y) (Y (e y))) := by
      have hLs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ L.symm := L.symm.contDiff.contMDiff
      have hfe : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (φ.toChart ∘ (e : M → N)) y :=
        (φ.mdifferentiableAt_toChart hy.1).comp y (e.mdifferentiable (by simp) y)
      rw [mfderiv_comp y (hLs.mdifferentiable (by simp) _) hfe,
        e.mfderiv_comp_diffeomorph (by simp)]
      simp only [ContinuousLinearMap.comp_apply, e.mfderiv_apply_mpullback (by simp)]
      simp only [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_symm_apply]
    dsimp only [modelPullbackChart]
    change (fun i ↦ φ.coord (L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (L.symm ∘ φ.toChart ∘ e) y _)) i) ∘ finCongr L.toLinearEquiv.finrank_eq = _
    rw [hD, L.apply_symm_apply, hφ (e y) hy.1]
    funext i
    simp

set_option allowUnsafeReducibility true in
attribute [local semireducible] TangentSpace

section Flow

variable [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {g : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : (y : N) → TangentSpace 𝓘(ℝ, F) y}
  (hX : IsAdaptedPseudoGradient g X) (hY : IsAdaptedPseudoGradient f Y)
  (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
  (he : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e x (X x) = Y (e x))

include he in
/-- A diffeomorphism with different models conjugates the adapted flows it intertwines. -/
theorem flow_apply_models (t : ℝ) (p : M) : hY.flow t (e p) = e (hX.flow t p) := by
  rw [hX.flow_apply, hY.flow_apply, ← flowOf_apply, ← flowOf_apply]
  exact (e.apply_flowOf (by simp) (hY.contMDiff.of_le (by simp)) he t p).symm

include he in
/-- The stable sets are preserved by a conjugacy with different models. -/
theorem preimage_stable_models (p : M) :
    e ⁻¹' hY.flow.stableSet (e p) = hX.flow.stableSet p := by
  ext y
  exact e.toHomeomorph.isInducing.map_mem_stableSet_iff fun t z ↦
    (flow_apply_models hX hY e he t z).symm

include he in
/-- The unstable sets are preserved by a conjugacy with different models. -/
theorem preimage_unstable_models (p : M) :
    e ⁻¹' hY.flow.unstableSet (e p) = hX.flow.unstableSet p := by
  ext y
  exact e.toHomeomorph.isInducing.map_mem_unstableSet_iff fun t z ↦
    (flow_apply_models hX hY e he t z).symm

set_option allowUnsafeReducibility true in
attribute [local reducible] TangentSpace

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] in
private theorem map_span_tangent_le_models {S : Set N} {y : N} :
    Submodule.map (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) e.symm y : F →L[ℝ] E).toLinearMap
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, F) S y)) ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (e.symm '' S) (e.symm y)) := by
  rw [Submodule.map_span]
  apply Submodule.span_mono
  exact (e.symm.mdifferentiable (by simp) y).hasMFDerivAt.hasMFDerivWithinAt
    |>.mapsTo_mtangentConeAt.image_subset

include he in
/-- Morse--Smale transversality is invariant under changes of the model space. -/
theorem morseSmale_pullback_models (hs : hY.IsMorseSmale) : hX.IsMorseSmale := by
  refine IsAdaptedPseudoGradient.IsMorseSmale.of_forall fun a b y _ _ hy ↦ ?_
  rw [← preimage_unstable_models hX hY e he,
    ← preimage_stable_models hX hY e he] at hy ⊢
  have ht := hs.span_mtangentConeAt_sup_eq_top hy
  have hu := map_span_tangent_le_models e (S := hY.flow.unstableSet (e a)) (y := e y)
  have hv := map_span_tangent_le_models e (S := hY.flow.stableSet (e b)) (y := e y)
  have hle := sup_le_sup hu hv
  rw [← Submodule.map_sup, ht, Submodule.map_top,
    LinearMap.range_eq_top.2 (e.symm.isInvertible_mfderiv (by simp)).surjective] at hle
  rw [eq_top_iff]
  simpa only [e.symm_image_eq_preimage, e.symm_apply_apply] using hle

/-- The pullback construction preserves Morse--Smale transversality. -/
theorem morseSmale_mpullback_models (hs : hY.IsMorseSmale) :
    (adapted_mpullback_models hY e).IsMorseSmale :=
  morseSmale_pullback_models (adapted_mpullback_models hY e) hY e
    (e.mfderiv_apply_mpullback (by simp) Y) hs

end Flow

end JainFirst.Floer.V5.Morse3
