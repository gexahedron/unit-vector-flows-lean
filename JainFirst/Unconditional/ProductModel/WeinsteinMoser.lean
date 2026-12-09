module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser
public import TauCeti.Geometry.Symplectic.Manifold.Opens
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
public import TauCeti.Topology.FiberBundle.Countable
public import TauCeti.Topology.FiberBundle.Separation

/-!
# The relative Moser step of the Lagrangian neighbourhood theorem

McDuff–Salamon, *Introduction to Symplectic Topology*, 3rd ed., proof of Theorem 3.4.13 (and
Corollary 3.4.14, Weinstein's Lagrangian neighbourhood theorem); Cannas da Silva, *Lectures on
Symplectic Geometry*, Lecture 9 (Weinstein), via the relative Moser theorem (Theorem 7.4).

Let `Ψ₀ : T*Q → N` be a map, smooth, injective and open on an open neighbourhood `S` of the zero
section of the cotangent bundle of a compact manifold `Q`, which pulls a symplectic form `σ` back
to the canonical form `ω = CotangentBundle.symplecticForm` at every zero covector, as full
bilinear forms. The relative Moser theorem (Tau Ceti's
`SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq`, applied on the open
submanifold `S` to `ω` and `Ψ₀^* σ`) gives a diffeomorphism `Φ` of `S` fixing the zero section with
`Φ^*(Ψ₀^* σ) = ω` near the zero section. Then `Ψ₀ ∘ Φ` is a Weinstein chart
(`exists_weinsteinChart_of_firstOrder`).

* `zeroSectionEmbedding`: the zero section, corestricted to an open neighbourhood, as a smooth
  embedding.
-/


@[expose] public noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ProductModel

open TauCeti TauCeti.Bundle

set_option autoImplicit false

variable {E H Q F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [I.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {σ : SmoothTwoForm J N}

/-- The zero section of `T*Q`, corestricted to an open set containing it, is a smooth
embedding. -/
def zeroSectionEmbedding (S : Opens (CotangentBundle I Q))
    (hS : ∀ q : Q, (⟨q, 0⟩ : CotangentBundle I Q) ∈ S) :
    SmoothEmbedding I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ Q S :=
  let g₀ : Q → S := fun q ↦ ⟨⟨q, 0⟩, hS q⟩
  have hg₀ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ g₀ :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff S g₀).mp
      (contMDiff_zeroSection ℝ (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ))
  have hdg₀ (q : Q) (u : TangentSpace I q) :
      mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) g₀ q u =
        mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ)) q u := by
    have h := mfderiv_comp_apply (I' := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) q
      ((contMDiff_subtype_val (U := S) (n := ∞)).mdifferentiableAt (by simp))
      (hg₀.mdifferentiableAt (by simp)) u
    rw [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      Manifold.tangentSpaceOpenEquiv_apply] at h
    exact h.symm
  ⟨⟨g₀, hg₀⟩, ⟨hg₀.isImmersion_of_injective_mfderiv (by simp) fun q a b hab ↦ by
      rw [hdg₀, hdg₀, mfderiv_zeroSection] at hab
      exact congrArg Prod.fst hab,
    (Function.LeftInverse.isEmbedding (f := fun z : S ↦ z.1.proj) (g := g₀)
      (fun q ↦ rfl) ((FiberBundle.continuous_proj _ _).comp continuous_subtype_val)
      hg₀.continuous)⟩⟩

@[simp]
theorem zeroSectionEmbedding_apply (S : Opens (CotangentBundle I Q))
    (hS : ∀ q : Q, (⟨q, 0⟩ : CotangentBundle I Q) ∈ S) (q : Q) :
    zeroSectionEmbedding S hS q = ⟨⟨q, 0⟩, hS q⟩ :=
  rfl

set_option maxHeartbeats 800000 in
/-- **The relative Moser step of the Lagrangian neighbourhood theorem** (McDuff–Salamon,
*Introduction to Symplectic Topology*, 3rd ed., proof of Theorem 3.4.13). Let `Ψ₀ : T*Q → N` be
smooth and injective on an open neighbourhood `S` of the zero section, open on open subsets of
`S`, and pull `σ` back to the canonical form at every zero covector, as full bilinear forms.
Then, after precomposing with a diffeomorphism of `S` which fixes the zero section (the relative
Moser theorem, Tau Ceti's
`SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq`), the map pulls `σ` back
to the canonical form on a whole open neighbourhood `U` of the zero section. -/
theorem exists_weinsteinChart_of_firstOrder [T2Space Q] [SecondCountableTopology Q]
    [CompactSpace Q] (hσ : σ.IsSymplectic) (S : Opens (CotangentBundle I Q))
    (hS : ∀ q : Q, (⟨q, 0⟩ : CotangentBundle I Q) ∈ S)
    (Ψ₀ : CotangentBundle I Q → N) (hΨ₀ : ContMDiffOn (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J ∞ Ψ₀ S)
    (hinj : InjOn Ψ₀ S)
    (hopen : ∀ T ⊆ (S : Set (CotangentBundle I Q)), IsOpen T → IsOpen (Ψ₀ '' T))
    (hfirst : ∀ (q : Q) (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (⟨q, 0⟩ : CotangentBundle I Q)),
      σ.eval₂ (Ψ₀ ⟨q, 0⟩) (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J Ψ₀ ⟨q, 0⟩ v)
          (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J Ψ₀ ⟨q, 0⟩ w) =
        (CotangentBundle.symplecticForm I Q).eval₂ ⟨q, 0⟩ v w) :
    ∃ (U : Set (CotangentBundle I Q)) (Ψ : CotangentBundle I Q → N),
      IsOpen U ∧ (∀ q, (⟨q, 0⟩ : CotangentBundle I Q) ∈ U) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J ∞ Ψ U ∧ InjOn Ψ U ∧ IsOpen (Ψ '' U) ∧
      (∀ q, Ψ ⟨q, 0⟩ = Ψ₀ ⟨q, 0⟩) ∧
      ∀ z ∈ U, ∀ v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z,
        σ.eval₂ (Ψ z) (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J Ψ z v)
            (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J Ψ z w) =
          (CotangentBundle.symplecticForm I Q).eval₂ z v w := by
  classical
  have hψ : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J ∞ (fun z : S ↦ Ψ₀ z) :=
    hΨ₀.comp_contMDiff contMDiff_subtype_val fun z ↦ z.2
  -- On `S` the differential of `Ψ₀ ∘ val` is that of `Ψ₀`.
  have hdψ (z : S) (u : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J (fun z : S ↦ Ψ₀ z) z u =
        mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J Ψ₀ z u := by
    have hd : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J Ψ₀ z :=
      (hΨ₀.contMDiffAt (S.isOpen.mem_nhds z.2)).mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply (I' := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z hd
      ((contMDiff_subtype_val (U := S) (n := ∞)).mdifferentiableAt (by simp)) u
    rw [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      Manifold.tangentSpaceOpenEquiv_apply] at h
    exact h
  -- The two closed forms on `S`: the canonical form and the pullback of `σ`.
  set σ₀ : SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) S :=
    SmoothForm.mpullback (Subtype.val : S → CotangentBundle I Q) contMDiff_subtype_val
      (CotangentBundle.symplecticForm I Q) with hσ₀
  set σ₁ : SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) S :=
    SmoothForm.mpullback (fun z : S ↦ Ψ₀ z) hψ σ with hσ₁
  have h₀ : σ₀.IsClosed :=
    CotangentBundle.isSymplectic_symplecticForm.isClosed.mpullback _ _
  have h₁ : σ₁.IsClosed := hσ.isClosed.mpullback _ _
  -- They agree, as full bilinear forms, along the zero section.
  have heq (q : Q) : σ₁.1 (zeroSectionEmbedding S hS q) = σ₀.1 (zeroSectionEmbedding S hS q) := by
    ext v
    have hv : v = ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hv, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply, hσ₀, hσ₁,
      SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, hdψ, hdψ,
      Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_apply]
    exact hfirst q (v 0) (v 1)
  have hnd (q : Q) : (σ₀.bilinFormAt (zeroSectionEmbedding S hS q)).Nondegenerate :=
    (SmoothTwoForm.nondegenerate_bilinFormAt_mpullback_subtype_val_iff _).2
      (CotangentBundle.isSymplectic_symplecticForm.isNondegenerate.nondegenerate_bilinFormAt _)
  -- The relative Moser theorem on `S`.
  have hM := SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq
      (zeroSectionEmbedding S hS) h₀ h₁ hnd heq
  refine hM.elim fun Φm hΦ ↦ ?_
  have hΦmg := hΦ.1
  have hΦm := hΦ.2.2.1
  have hOx := (hasBasis_nhdsSet (range (zeroSectionEmbedding S hS))).mem_iff.1 hΦm
  refine hOx.elim fun O hO' ↦ ?_
  have hO := hO'.1.1
  have hgO := hO'.1.2
  have hOeq := hO'.2
  -- The Weinstein chart: `Ψ₀` after the Moser diffeomorphism, on `O`.
  let Ψ : CotangentBundle I Q → N := fun z ↦ if h : z ∈ S then Ψ₀ (Φm ⟨z, h⟩) else Ψ₀ z
  have hΨS (z : S) : Ψ z = Ψ₀ (Φm z) := by
    simp [Ψ]
  have hΨsmooth : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J ∞ fun z : S ↦ Ψ z := by
    simp only [hΨS]
    exact hψ.comp Φm.contMDiff
  have hΨat (z : S) : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J ∞ Ψ z :=
    contMDiffAt_subtype_iff.1 (hΨsmooth z)
  refine ⟨Subtype.val '' O, Ψ, S.isOpen.isOpenMap_subtype_val O hO,
    fun q ↦ ⟨zeroSectionEmbedding S hS q, hgO (mem_range_self q), rfl⟩, ?_, ?_, ?_,
    fun q ↦ ?_, ?_⟩
  · rintro _ ⟨z, _hz, rfl⟩
    exact (hΨat z).contMDiffWithinAt
  · rintro _ ⟨a, _ha, rfl⟩ _ ⟨b, _hb, rfl⟩ hab
    rw [hΨS, hΨS] at hab
    exact congrArg Subtype.val (Φm.injective (Subtype.ext (hinj (Φm a).2 (Φm b).2 hab)))
  · have himg : Ψ '' (Subtype.val '' O) = Ψ₀ '' (Subtype.val '' (Φm '' O)) := by
      simp only [image_image, hΨS]
    rw [himg]
    refine hopen _ ?_ (S.isOpen.isOpenMap_subtype_val _ (Φm.toHomeomorph.isOpenMap _ hO))
    rintro _ ⟨z, _hz, rfl⟩
    exact z.2
  · rw [show (⟨q, 0⟩ : CotangentBundle I Q) = (zeroSectionEmbedding S hS q : S) from rfl, hΨS,
      hΦmg q]
  · rintro _ ⟨z, hz, rfl⟩ v w
    -- The differential of the chart is that of `Ψ₀ ∘ Φm`, read on `S`.
    have hd (u : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
        mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J Ψ z u =
          mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J (fun x : S ↦ Ψ₀ x) (Φm z)
            (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Φm z u) := by
      have h1 := mfderiv_comp_apply (I' := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z
        ((hΨat z).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (U := S) (n := ∞)).mdifferentiableAt (by simp)) u
      rw [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        Manifold.tangentSpaceOpenEquiv_apply] at h1
      have hcomp : (Ψ ∘ Subtype.val : S → N) = (fun x : S ↦ Ψ₀ x) ∘ Φm := funext hΨS
      have h2 := mfderiv_comp_apply z (hψ.mdifferentiableAt (by simp) (x := Φm z))
        (Φm.contMDiff.mdifferentiableAt (by simp) (x := z)) u
      rw [← hcomp] at h2
      rw [← h1, h2]
    have hz' := hOeq hz
    rw [mem_ofPred_eq] at hz'
    have h := congrArg (· ![(Manifold.tangentSpaceOpenEquiv (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z).symm v,
      (Manifold.tangentSpaceOpenEquiv (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z).symm w]) hz'
    rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply, hσ₀, hσ₁,
      SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
      Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
    rw [Manifold.tangentSpaceOpenEquiv_symm_apply, Manifold.tangentSpaceOpenEquiv_symm_apply] at h
    rw [hd v, hd w, hΨS z]
    exact h

end JainFirst.Unconditional.ProductModel
