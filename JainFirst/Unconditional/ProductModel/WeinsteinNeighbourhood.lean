module

public import JainFirst.Unconditional.ProductModel.WeinsteinModel
public import JainFirst.Unconditional.ProductModel.WeinsteinMoser

/-!
# Weinstein's Lagrangian neighbourhood theorem

McDuff–Salamon, *Introduction to Symplectic Topology*, 3rd ed., Theorem 3.4.13 (Lagrangian
neighbourhood theorem) and Corollary 3.4.14 (Weinstein): a compact Lagrangian submanifold `L` of
a symplectic manifold has a neighbourhood symplectomorphic to a neighbourhood of the zero section
of `T*L` with its canonical form, by a map restricting to the inclusion on `L`.

The proof follows the published one (also Cannas da Silva, *Lectures on Symplectic Geometry*,
Lecture 9):

1. Choose an almost complex structure `K` compatible with `σ` and the metric `g = σ(·, K ·)`
   (`compatibleMetric`). The `g`-orthogonal complement of `TL` is `K(TL)`, a Lagrangian
   complement (`eval₂_normalRepresentative_normalRepresentative`).
2. Identify the normal bundle with `T*L` by `σ` (Tau Ceti's
   `SmoothEmbedding.normalBundleDiffeomorphOfIsLagrangianMap`) and compose with the normal
   exponential map of `g`, a diffeomorphism near the zero section (Tau Ceti's
   `SmoothEmbedding.exists_partialDiffeomorph_normalExp_subset`). This model map
   (`weinsteinModel`) pulls `σ` back to the canonical form at every point of the zero section
   (`eval₂_mfderiv_weinsteinModel_zeroSection`).
3. The relative Moser theorem makes the two forms agree on a neighbourhood of the zero section
   (`exists_weinsteinChart_of_firstOrder`).

## Main result

* `exists_weinsteinChart`: for a compact Lagrangian embedding `f : Q → N` into a symplectic
  manifold with a compatible almost complex structure, there are an open neighbourhood `U` of the
  zero section of `T*Q` and a map `Ψ : T*Q → N`, smooth and injective on `U`, open on `U`, equal
  to `f` on the zero section, which pulls `σ` back to `CotangentBundle.symplecticForm` at every
  point of `U`.

The compatible almost complex structure is the one chosen in the published proof. Its existence
on every symplectic manifold is Tau Ceti's `SmoothTwoForm.IsNondegenerate.exists_compatible`
(module `Symplectic.Manifold.AlmostComplex.Polar`, not built in this project); for the graph
branes the product structure `J₀` is used (`Native.Slice.Block.productStructure_compatible`).
-/

@[expose] public noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ProductModel

open TauCeti TauCeti.Bundle

set_option autoImplicit false

variable {E H Q F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  {σ : SmoothTwoForm J N}

/-- **Weinstein's Lagrangian neighbourhood theorem** (McDuff–Salamon, *Introduction to
Symplectic Topology*, Theorem 3.4.13 and Corollary 3.4.14). A compact Lagrangian embedding `f`
into a symplectic manifold `(N, σ)` with a compatible almost complex structure `K` extends to a
map `Ψ` of an open neighbourhood `U` of the zero section of `T*Q`, smooth, injective and open
there, which pulls `σ` back to the canonical symplectic form of `T*Q` at every point of `U`. -/
theorem exists_weinsteinChart [Nonempty Q] [CompactSpace Q] [SecondCountableTopology N]
    (hσ : σ.IsSymplectic) {K : SmoothAlmostComplexStructure J N} (hK : σ.Compatible K)
    (f : SmoothEmbedding I J ∞ Q N) (hf : hσ.isNondegenerate.IsLagrangianMap I f) :
    ∃ (U : Set (CotangentBundle I Q)) (Ψ : CotangentBundle I Q → N),
      IsOpen U ∧ (∀ q, (⟨q, 0⟩ : CotangentBundle I Q) ∈ U) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J ∞ Ψ U ∧ InjOn Ψ U ∧ IsOpen (Ψ '' U) ∧
      (∀ q, Ψ ⟨q, 0⟩ = f q) ∧
      ∀ z ∈ U, ∀ v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z,
        σ.eval₂ (Ψ z) (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J Ψ z v)
            (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J Ψ z w) =
          (CotangentBundle.symplecticForm I Q).eval₂ z v w := by
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) :=
    ⟨(compatibleMetric hK).toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y) :=
    Bundle.instIsContMDiffRiemannianBundle (compatibleMetric hK)
  have hiso := eval₂_normalRepresentative_normalRepresentative hK f hf
  have hn := infty_ne_zero
  have hdim := finrank_dual_eq_codim f hf
  have : T2Space Q := f.isEmbedding.t2Space
  have : SecondCountableTopology Q := f.isEmbedding.isInducing.secondCountableTopology
  have : IsManifold I (∞ + 1) Q := inferInstanceAs (IsManifold I ∞ Q)
  let := f.normalSpaceFiberBundle hn hdim
  -- The normal exponential is a diffeomorphism near the zero section of the normal bundle.
  have hΦx := f.exists_partialDiffeomorph_normalExp_subset
    (P := E →L[ℝ] ℝ) (m := ∞) hn (by simp) (by simp) hdim isOpen_univ (subset_univ _)
  refine hΦx.elim fun Φ hΦ' ↦ ?_
  have hzΦ := hΦ'.1
  have hΦ := hΦ'.2.2.2.2
  let L := normalCotangentDiffeomorph f hf
  -- `S`: the covectors sent into the source of this diffeomorphism.
  let S : Opens (CotangentBundle I Q) :=
    ⟨L.symm ⁻¹' Φ.source, Φ.open_source.preimage L.symm.continuous⟩
  have hS0 (q : Q) : (⟨q, 0⟩ : CotangentBundle I Q) ∈ S := by
    change L.symm (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q) ∈ Φ.source
    rw [normalCotangentDiffeomorph_symm_zeroSection f hf q]
    exact hzΦ q
  have hW : weinsteinModel f hf = Φ ∘ L.symm := by
    funext z
    simp only [Function.comp_apply, hΦ]
    rfl
  have hWS : ContMDiffOn (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J ∞ (weinsteinModel f hf) S := by
    rw [hW]
    exact Φ.contMDiffOn.comp L.symm.contMDiff.contMDiffOn fun z hz ↦ hz
  have hinj : InjOn (weinsteinModel f hf) S := by
    intro a ha b hb hab
    rw [hW] at hab
    exact L.symm.injective (Φ.toOpenPartialHomeomorph.injOn ha hb hab)
  have hopen (T : Set (CotangentBundle I Q)) (hTS : T ⊆ S) (hT : IsOpen T) :
      IsOpen (weinsteinModel f hf '' T) := by
    rw [hW, image_comp]
    exact Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (L.symm.toHomeomorph.isOpenMap _ hT) (image_subset_iff.2 hTS)
  have hfirst (q : Q) (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (⟨q, 0⟩ : CotangentBundle I Q)) :=
    eval₂_mfderiv_weinsteinModel_zeroSection f hf hiso q v w
  have hM := exists_weinsteinChart_of_firstOrder hσ S hS0 (weinsteinModel f hf) hWS hinj hopen
    hfirst
  refine hM.elim fun U hU ↦ hU.elim fun Ψ hΨ ↦ ⟨U, Ψ, hΨ.1, hΨ.2.1, hΨ.2.2.1, hΨ.2.2.2.1,
    hΨ.2.2.2.2.1, fun q ↦ (hΨ.2.2.2.2.2.1 q).trans (weinsteinModel_zeroSection f hf q),
    hΨ.2.2.2.2.2.2⟩

end JainFirst.Unconditional.ProductModel
