module

public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Normal
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Riemannian
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-!
# The compatible metric and the Lagrangian normal bundle

First ingredient of Weinstein's Lagrangian neighbourhood theorem (McDuff–Salamon, *Introduction
to Symplectic Topology*, 3rd ed., Theorem 3.4.13 and Corollary 3.4.14; Cannas da Silva,
*Lectures on Symplectic Geometry*, Lecture 9). In the proof one chooses an almost complex
structure `K` compatible with `σ` and the metric `g = σ(·, K ·)`. For a Lagrangian submanifold
`L`, the `g`-orthogonal complement of `TL` is `K(TL)`, which is again Lagrangian. Hence the
normal exponential map of `g`, read through the identification `ν(L) ≅ T*L` given by `σ`, has a
differential along the zero section which pulls `σ` back to the canonical form.

* `compatibleMetric hK`: the smooth Riemannian metric `g(u, w) = σ(u, K w)` of a compatible pair
  (`compatibleMetric_inner`).
* `eval₂_normalRepresentative_normalRepresentative`: for the metric `g`, the orthogonal
  representatives of normal vectors of a Lagrangian embedding span an isotropic subspace:
  `σ(n v, n w) = 0`.
-/

@[expose] public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ProductModel

open TauCeti TauCeti.Manifold

set_option autoImplicit false

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {σ : SmoothTwoForm J N} {K : SmoothAlmostComplexStructure J N}

/-- The bilinear section `(u, w) ↦ σ(u, K w)` of a two-form and an almost complex structure. -/
def compatibleBilinearSection (σ : SmoothTwoForm J N) (K : SmoothAlmostComplexStructure J N) :
    BilinearSection J F (fun y : N ↦ TangentSpace J y) ℝ ∞ :=
  σ.flatComp (-K).toEndomorphism

omit [FiniteDimensional ℝ F] in
theorem apply_apply_eq_neg (y : N) (u : TangentSpace J y) : K y (K y u) = -u := by
  simp

omit [FiniteDimensional ℝ F] in
theorem compatibleBilinearSection_apply (hK : σ.Compatible K) (y : N) (u w : TangentSpace J y) :
    compatibleBilinearSection σ K y u w = σ.eval₂ y u (K y w) := by
  have h := SmoothTwoForm.invariant_iff.1 hK.invariant y (K y u) w
  rw [apply_apply_eq_neg, SmoothBundleForm.eval₂_neg_left] at h
  simp only [compatibleBilinearSection, SmoothTwoForm.flatComp_apply,
    ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_apply,
    SmoothAlmostComplexStructure.neg_toEndomorphism, ContMDiffSection.coe_neg,
    Pi.neg_apply, neg_apply]
  rw [SmoothBundleForm.eval₂_neg_left, ← h, neg_neg]

omit [FiniteDimensional ℝ F] in
theorem compatibleBilinearSection_mem (hK : σ.Compatible K) :
    compatibleBilinearSection σ K ∈ positiveDefiniteBilinearSections J ∞ F
      (fun y : N ↦ TangentSpace J y) := by
  refine (mem_positiveDefiniteBilinearSections _).2
    ⟨(mem_symmetricBilinearSections _).2 fun y u w ↦ ?_, fun y u hu ↦ ?_⟩
  · rw [compatibleBilinearSection_apply hK, compatibleBilinearSection_apply hK]
    have h := SmoothTwoForm.invariant_iff.1 hK.invariant y u (K y w)
    rw [apply_apply_eq_neg, SmoothBundleForm.eval₂_neg_right] at h
    rw [← h, SmoothBundleForm.eval₂_swap, neg_neg]
  · rw [compatibleBilinearSection_apply hK]
    exact SmoothTwoForm.tames_iff.1 hK.tames y u hu

/-- **The compatible metric** `g(u, w) = σ(u, K w)` of a compatible pair, as a smooth Riemannian
metric on the tangent bundle. -/
def compatibleMetric (hK : σ.Compatible K) :
    Bundle.ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection _ (compatibleBilinearSection_mem hK)

theorem compatibleMetric_inner (hK : σ.Compatible K) (y : N) (u w : TangentSpace J y) :
    (compatibleMetric hK).inner y u w = σ.eval₂ y u (K y w) := by
  rw [compatibleMetric, Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    compatibleBilinearSection_apply hK]

section Riemannian

variable (hK : σ.Compatible K)

/-- With the compatible metric, the inner product is `σ(u, K w)`. -/
theorem inner_compatibleMetric (y : N) (u w : TangentSpace J y) :
    letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨(compatibleMetric hK).toRiemannianMetric⟩
    inner ℝ u w = σ.eval₂ y u (K y w) :=
  compatibleMetric_inner hK y u w

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]

/-- **Normal representatives of a Lagrangian embedding are isotropic for the compatible metric.**
For the metric `σ(·, K ·)` the orthogonal complement of the tangent image of a Lagrangian
embedding is its image under `K`, which is again Lagrangian; so `σ` vanishes on pairs of normal
representatives. -/
theorem eval₂_normalRepresentative_normalRepresentative (f : SmoothEmbedding I J ∞ Q N)
    (hf : hK.isNondegenerate.IsLagrangianMap I f) (x : Q)
    (v w : f.NormalSpace x (by simp)) :
    letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) :=
      ⟨(compatibleMetric hK).toRiemannianMetric⟩
    σ.eval₂ (f x) (f.normalRepresentative x (by simp) v)
      (f.normalRepresentative x (by simp) w) = 0 := by
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) :=
    ⟨(compatibleMetric hK).toRiemannianMetric⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  -- `K` sends a normal representative into the tangent image.
  have hKn (a : f.NormalSpace x hn) :
      K (f x) (f.normalRepresentative x hn a) ∈ f.tangentRange x hn := by
    refine f.mem_tangentRange_of_pairingCovector_eq_zero hf.isCoisotropicMap hn x
      (ContinuousLinearMap.ext fun u ↦ ?_)
    rw [SmoothEmbedding.pairingCovector_apply_apply, ← inner_compatibleMetric hK,
      real_inner_comm, f.inner_normalRepresentative_mfderiv x hn a u]
    rfl
  obtain ⟨a, ha⟩ := (f.mem_tangentRange_iff x hn _).1 (hKn v)
  obtain ⟨b, hb⟩ := (f.mem_tangentRange_iff x hn _).1 (hKn w)
  have h := SmoothTwoForm.invariant_iff.1 hK.invariant (f x)
    (f.normalRepresentative x hn v) (f.normalRepresentative x hn w)
  rw [← ha, ← hb] at h
  rw [← h]
  exact SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.1 hf.isIsotropicMap x a b

end Riemannian

end JainFirst.Unconditional.ProductModel
