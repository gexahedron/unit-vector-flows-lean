module

public import JainFirst.Unconditional.ProductModel.CompatibleMetric
public import JainFirst.Unconditional.ProductModel.ZeroSectionDerivative
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Coordinates
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville


/-!
# The Weinstein model map of a Lagrangian embedding

Second ingredient of Weinstein's Lagrangian neighbourhood theorem (McDuff–Salamon, *Introduction
to Symplectic Topology*, 3rd ed., Theorem 3.4.13 and Corollary 3.4.14; Cannas da Silva,
*Lectures on Symplectic Geometry*, Lecture 9). For a Lagrangian embedding `f : Q → N` and a
Riemannian metric on `N`, the **Weinstein model map** `T*Q → N` sends a covector `α` at `q` to the
normal vector `ν_α` with `σ(df ·, n(ν_α)) = α` (Tau Ceti's
`SmoothEmbedding.normalBundleDiffeomorphOfIsLagrangianMap`), and then to `exp_{f q}(n(ν_α))`, the
normal exponential map (`SmoothEmbedding.normalExp`). Here `n` is the orthogonal representative.

* `weinsteinModel_zeroSection`: the zero section is sent to `f`.
* `mfderiv_weinsteinModel_zeroSection`: along the zero section, in the canonical splitting
  `T_{0_q}(T*Q) = T_q Q × T*_q Q`, the differential is `(u, α) ↦ df u + n(ν_α)`.
* `eval₂_mfderiv_weinsteinModel_zeroSection`: if the normal representatives span isotropic
  subspaces (true for the metric of a compatible almost complex structure,
  `eval₂_normalRepresentative_normalRepresentative`), the model map pulls `σ` back to the
  canonical symplectic form `CotangentBundle.symplecticForm` at every zero covector, as full
  bilinear forms. This is the hypothesis of the relative Moser theorem in the proof of Theorem
  3.4.13.
-/

@[expose] public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ProductModel

open TauCeti TauCeti.Bundle

set_option autoImplicit false

variable {E H Q F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace Q] [ChartedSpace H Q]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {σ : SmoothTwoForm J N} {hσ : σ.IsNondegenerate}

section Linear

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

omit [FiniteDimensional ℝ E] in
/-- **The linear Weinstein identity along the zero section.** For a Lagrangian embedding whose
normal representatives span isotropic subspaces, `σ(df u + n(ν_α), df w + n(ν_β)) = β u - α w`,
where `ν_α` is the normal vector corresponding to the covector `α` (`σ(df ·, n(ν_α)) = α`). -/
theorem eval₂_add_normalRepresentative (f : SmoothEmbedding I J ∞ Q N)
    (hf : hσ.IsLagrangianMap I f)
    (hiso : ∀ (q : Q) (v w : f.NormalSpace q (by simp)),
      σ.eval₂ (f q) (f.normalRepresentative q (by simp) v)
        (f.normalRepresentative q (by simp) w) = 0)
    (q : Q) (u w : TangentSpace I q) (α β : TangentSpace I q →L[ℝ] ℝ) :
    σ.eval₂ (f q)
        (mfderiv I J f q u + f.normalRepresentative q (by simp)
          ((f.normalSpaceEquivOfIsLagrangianMap hf (by simp) q).symm α))
        (mfderiv I J f q w + f.normalRepresentative q (by simp)
          ((f.normalSpaceEquivOfIsLagrangianMap hf (by simp) q).symm β)) =
      β u - α w := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  -- The pairing of a tangent vector with the representative of `ν_α` is `α`.
  have hpair (γ : TangentSpace I q →L[ℝ] ℝ) (a : TangentSpace I q) :
      σ.eval₂ (f q) (mfderiv I J f q a)
        (f.normalRepresentative q hn ((f.normalSpaceEquivOfIsLagrangianMap hf hn q).symm γ)) =
        γ a := by
    rw [← SmoothEmbedding.pairingCovector_apply_apply,
      ← SmoothEmbedding.normalSpaceEquivOfIsLagrangianMap_normalClass f hf hn,
      SmoothEmbedding.normalClass_normalRepresentative, ContinuousLinearEquiv.apply_symm_apply]
  rw [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_add_right, hiso, hpair,
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.1 hf.isIsotropicMap q u w,
    SmoothBundleForm.eval₂_swap, hpair]
  ring

end Linear

/-- `∞ ≠ 0` in `ℕ∞ω`; a fixed proof term for the smoothness index of the normal bundle. -/
theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

section Tubular

variable [I.Boundaryless] [J.Boundaryless] [T2Space N] [IsManifold I ∞ Q]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

omit [I.Boundaryless] [T2Space N] in
/-- `∞ + 1 = ∞` in `ℕ∞ω`, so a smooth manifold is `C^(∞ + 1)`. -/
local instance isManifold_infty_add_one : IsManifold I (∞ + 1) Q :=
  inferInstanceAs (IsManifold I ∞ Q)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [J.Boundaryless] [T2Space N] [IsManifold I ∞ Q]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- The model fibre `E →L[ℝ] ℝ` of the cotangent bundle has the codimension of a Lagrangian
embedding. -/
theorem finrank_dual_eq_codim [Nonempty Q] (f : SmoothEmbedding I J ∞ Q N)
    (hf : hσ.IsLagrangianMap I f) :
    Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ F - Module.finrank ℝ E :=
  f.finrank_continuousLinearMap_eq_sub_of_isLagrangianMap hf infty_ne_zero

/-- The cotangent identification of the normal bundle, as a smooth diffeomorphism. -/
abbrev normalCotangentDiffeomorph [Nonempty Q] (f : SmoothEmbedding I J ∞ Q N)
    (hf : hσ.IsLagrangianMap I f) :
    letI := f.normalSpaceFiberBundle infty_ne_zero (finrank_dual_eq_codim f hf)
    TotalSpace (E →L[ℝ] ℝ) (fun x ↦ f.NormalSpace x infty_ne_zero) ≃ₘ^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ),
      I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ CotangentBundle I Q :=
  letI := f.normalSpaceFiberBundle infty_ne_zero (finrank_dual_eq_codim f hf)
  f.normalBundleDiffeomorphOfIsLagrangianMap (m := ∞) hf infty_ne_zero (by simp) (by simp)
    (finrank_dual_eq_codim f hf)

/-- **The Weinstein model map** `T*Q → N`: a covector is sent to the normal vector it
corresponds to, and then by the normal exponential map of the metric. -/
def weinsteinModel [Nonempty Q] (f : SmoothEmbedding I J ∞ Q N) (hf : hσ.IsLagrangianMap I f)
    (z : CotangentBundle I Q) : N :=
  letI := f.normalSpaceFiberBundle infty_ne_zero (finrank_dual_eq_codim f hf)
  f.normalExp (P := E →L[ℝ] ℝ) infty_ne_zero ((normalCotangentDiffeomorph f hf).symm z)

omit [I.Boundaryless] [J.Boundaryless] [T2Space N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
theorem normalCotangentDiffeomorph_symm_zeroSection [Nonempty Q] (f : SmoothEmbedding I J ∞ Q N)
    (hf : hσ.IsLagrangianMap I f) (q : Q) :
    letI := f.normalSpaceFiberBundle infty_ne_zero (finrank_dual_eq_codim f hf)
    (normalCotangentDiffeomorph f hf).symm
        (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q) =
      zeroSection (E →L[ℝ] ℝ) (fun x ↦ f.NormalSpace x infty_ne_zero) q := by
  let := f.normalSpaceFiberBundle infty_ne_zero (finrank_dual_eq_codim f hf)
  rw [SmoothEmbedding.normalBundleDiffeomorphOfIsLagrangianMap_symm_apply]
  change (⟨q, (f.normalSpaceEquivOfIsLagrangianMap hf infty_ne_zero q).symm 0⟩ :
    TotalSpace (E →L[ℝ] ℝ) (fun x ↦ f.NormalSpace x infty_ne_zero)) = ⟨q, 0⟩
  rw [map_zero]

omit [I.Boundaryless] in
/-- The Weinstein model map sends the zero section to the embedding. -/
theorem weinsteinModel_zeroSection [Nonempty Q] (f : SmoothEmbedding I J ∞ Q N)
    (hf : hσ.IsLagrangianMap I f) (q : Q) :
    weinsteinModel f hf (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q) =
      f q := by
  rw [weinsteinModel, normalCotangentDiffeomorph_symm_zeroSection f hf q,
    SmoothEmbedding.normalExp_zeroSection]

omit [I.Boundaryless] in
/-- **The differential of the Weinstein model map along the zero section**: in the canonical
splitting `T_{0_q}(T*Q) = T_q Q × T*_q Q`, it sends `(u, α)` to `df u + n(ν_α)`, where `ν_α` is
the normal vector corresponding to `α` and `n` its orthogonal representative. -/
theorem mfderiv_weinsteinModel_zeroSection [Nonempty Q] (f : SmoothEmbedding I J ∞ Q N)
    (hf : hσ.IsLagrangianMap I f) (q : Q) (u : TangentSpace I q)
    (α : TangentSpace I q →L[ℝ] ℝ) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J (weinsteinModel f hf)
        (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q)
        ((zeroSectionTangentEquiv (I := I) q).symm (u, α)) =
      mfderiv I J f q u + f.normalRepresentative q infty_ne_zero
        ((f.normalSpaceEquivOfIsLagrangianMap hf infty_ne_zero q).symm α) := by
  have hn := infty_ne_zero
  have hdim := finrank_dual_eq_codim f hf
  have h2 : (1 : ℕ∞ω) + 1 ≤ ∞ := by norm_cast
  have : IsManifold I (1 + 1) Q := .of_le (n := ∞) h2
  have : IsManifold I 1 Q := .of_le (n := ∞) (by norm_cast)
  have : IsManifold J (1 + 1) N := .of_le (n := ∞) h2
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := f.normalSpaceContMDiffVectorBundle (m := 1) hn h2 hdim
  let L := normalCotangentDiffeomorph f hf
  have hexp : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J (f.normalExp (P := E →L[ℝ] ℝ) hn)
      (zeroSection (E →L[ℝ] ℝ) (fun x ↦ f.NormalSpace x hn) q) :=
    ((f.contMDiffOn_normalExp (m := 1) hn h2 hdim).contMDiffAt
      ((f.isOpen_normalExpDomain hn hdim).mem_nhds
        (f.zeroSection_mem_normalExpDomain hn q))).mdifferentiableAt one_ne_zero
  have hL : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.symm
      (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q) :=
    L.symm.contMDiff.mdifferentiableAt (by simp)
  have hcomp : weinsteinModel f hf = f.normalExp (P := E →L[ℝ] ℝ) hn ∘ L.symm := rfl
  rw [hcomp, mfderiv_comp_apply_of_eq _ hexp hL (normalCotangentDiffeomorph_symm_zeroSection f hf q),
    mfderiv_zeroSection_of_fiberwise_linear (I := I) L.symm
      (fun b ↦ (f.normalSpaceEquivOfIsLagrangianMap hf hn b).symm.toLinearEquiv.toLinearMap)
      (fun b v ↦ SmoothEmbedding.normalBundleDiffeomorphOfIsLagrangianMap_symm_apply f hf hn
        (by simp) (by simp) hdim ⟨b, v⟩) q hL u α]
  exact f.mfderiv_normalExp_zeroSection_apply hn h2 hdim q u _

omit [I.Boundaryless] in
/-- **The Weinstein model map is symplectic to first order along the zero section**: if the
normal representatives span isotropic subspaces (as for the compatible metric), then at every
zero covector the model map pulls `σ` back to the canonical symplectic form of `T*Q`. -/
theorem eval₂_mfderiv_weinsteinModel_zeroSection [Nonempty Q] (f : SmoothEmbedding I J ∞ Q N)
    (hf : hσ.IsLagrangianMap I f)
    (hiso : ∀ (q : Q) (v w : f.NormalSpace q infty_ne_zero),
      σ.eval₂ (f q) (f.normalRepresentative q infty_ne_zero v)
        (f.normalRepresentative q infty_ne_zero w) = 0)
    (q : Q) (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q)) :
    σ.eval₂ (weinsteinModel f hf (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q))
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J (weinsteinModel f hf)
          (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q) v)
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J (weinsteinModel f hf)
          (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q) w) =
      (CotangentBundle.symplecticForm I Q).eval₂
        (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q) v w := by
  obtain ⟨⟨u, α⟩, rfl⟩ := (zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
    (V := fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q).symm.surjective v
  obtain ⟨⟨w, β⟩, rfl⟩ := (zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
    (V := fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q).symm.surjective w
  rw [mfderiv_weinsteinModel_zeroSection, mfderiv_weinsteinModel_zeroSection,
    weinsteinModel_zeroSection, eval₂_add_normalRepresentative f hf hiso,
    CotangentBundle.eval₂_symplecticForm, zeroSectionTangentEquiv_symm_apply,
    zeroSectionTangentEquiv_symm_apply, CotangentBundle.continuousLinearMapAt_trivializationAt_self,
    CotangentBundle.continuousLinearMapAt_trivializationAt_self]
  exact (strongDualCotangentSymplecticForm_apply (V := E) (u, α) (w, β)).symm

end Tubular

end JainFirst.Unconditional.ProductModel
