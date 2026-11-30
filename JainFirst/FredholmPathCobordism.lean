module

public import JainFirst.RegularFredholmLevelSet
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Boundary
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The level set of a transverse path

A regular equation with the path time included as a state variable has a manifold of solutions.
If the two endpoint equations are regular as well, the time projection has regular endpoint
values. Its closed band is a manifold with boundary. The identities of solutions identify its
two boundary faces smoothly with the fixed-time equations.
-/

public noncomputable section

open Function Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {g : X × ℝ → Y} {c : Y} {k : ℕ∞ω} {d : ℕ}
  (hk : 1 ≤ k) (hg : ContDiff ℝ k g)
  (hFred : ∀ z, g z = c → (fderiv ℝ g z).IsFredholm)
  (hsurj : ∀ z, g z = c → Surjective (fderiv ℝ g z))
  (hindex : ∀ z, g z = c → (fderiv ℝ g z).index = (↑(d + 1) : ℤ))

local notation "Level" => {z : X × ℝ // g z = c}
local notation "LevelAtlas" => regularFredholmLevelSetChartedSpace hk hg hFred hsurj hindex
local notation "Ilevel" => 𝓘(ℝ, Fin (d + 1) → ℝ)
local notation "Time" => (fun z : Level ↦ Prod.snd (Subtype.val z))

private theorem contMDiff_levelSetTime :
    letI := LevelAtlas
    ContMDiff Ilevel 𝓘(ℝ) k Time := by
  let := LevelAtlas
  exact (ContinuousLinearMap.snd ℝ X ℝ).contDiff.contMDiff.comp
    (contMDiff_regularFredholmLevelSet_inclusion hk hg hFred hsurj hindex)

private theorem isRegularValue_levelSetTime {t : ℝ} (ht : IsRegularParameter g c t) :
    letI := LevelAtlas
    IsRegularValue Ilevel 𝓘(ℝ) Time t := by
  let := LevelAtlas
  rw [isRegularValue_iff]
  intro z hz
  change z.1.2 = t at hz
  let D := fderiv ℝ g z.1
  let A := D.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let B := D.comp (ContinuousLinearMap.inr ℝ X ℝ)
  have hcop : A.coprod B = D := ContinuousLinearMap.coprod_comp_inl_inr D
  have hA : Surjective A := by
    rcases z with ⟨⟨x, s⟩, hgs⟩
    change s = t at hz
    subst s
    exact isRegularParameter_iff.1 ht x hgs
  let e : Level → X × ℝ := Subtype.val
  have he : MDifferentiableAt Ilevel (𝓘(ℝ, X × ℝ)) e z :=
    ((contMDiff_regularFredholmLevelSet_inclusion hk hg hFred hsurj hindex).of_le hk
      |>.mdifferentiable (by simp)) z
  have htime : mfderiv Ilevel 𝓘(ℝ) Time z =
      (ContinuousLinearMap.snd ℝ X ℝ).comp (mfderiv Ilevel (𝓘(ℝ, X × ℝ)) e z) :=
    ((ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt.hasMFDerivAt.comp z he.hasMFDerivAt).mfderiv
  have hrange : (mfderiv Ilevel (𝓘(ℝ, X × ℝ)) e z).range = D.ker :=
    range_mfderiv_regularFredholmLevelSet_inclusion hk hg hFred hsurj hindex z
  rw [isRegularPoint_iff, htime]
  intro r
  obtain ⟨v, hv⟩ := A.parameterProj_surjective_of_surjective B hA r
  rw [ContinuousLinearMap.parameterProj_apply] at hv
  have hv' : (v : X × ℝ) ∈ (mfderiv Ilevel (𝓘(ℝ, X × ℝ)) e z).range := by
    rw [hrange, ← hcop]
    exact v.2
  obtain ⟨w, hw⟩ := hv'
  exact ⟨w, (congrArg Prod.snd hw).trans hv⟩

include hk hg hFred hindex in
private theorem endpoint_fredholm {t : ℝ} (ht : IsRegularParameter g c t) {x : X}
    (hx : g (x, t) = c) :
    let D := fderiv ℝ (fun x' ↦ g (x', t)) x
    D.IsFredholm ∧ Surjective D ∧ D.index = d := by
  dsimp only
  let T := fderiv ℝ g (x, t)
  let A := T.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let B := T.comp (ContinuousLinearMap.inr ℝ X ℝ)
  have hcop : A.coprod B = T := ContinuousLinearMap.coprod_comp_inl_inr T
  let : FiniteDimensional ℝ T.ker := (hFred (x, t) hx).finite_ker
  let : FiniteDimensional ℝ (A.coprod B).ker := by
    rw [hcop]
    infer_instance
  let : FiniteDimensional ℝ A.ker :=
    FiniteDimensional.of_injective (A.kerCoprodHom B).toLinearMap (A.kerCoprodHom_injective B)
  have hA : Surjective A := isRegularParameter_iff.1 ht x hx
  have hAF : A.IsFredholm := ContinuousLinearMap.IsFredholm.of_surjective hA
  let : FiniteDimensional ℝ (Y ⧸ A.range) := hAF.finite_coker
  have hidx := A.index_coprod B
  rw [hcop, hindex (x, t) hx, finrank_self, Nat.cast_one, Nat.cast_add, Nat.cast_one] at hidx
  have hi : A.index = (d : ℤ) := by omega
  rw [fderiv_fixedParameter ((hg.of_le hk).differentiable (by simp) (x, t))]
  exact ⟨hAF, hA, hi⟩

private theorem exists_diff_endpoint {t : ℝ} (ht : IsRegularParameter g c t)
    (hdim : finrank ℝ (Fin (d + 1) → ℝ) = d + 1) :
    letI := LevelAtlas
    let hTime := contMDiff_levelSetTime hk hg hFred hsurj hindex
    let hreg := isRegularValue_levelSetTime hk hg hFred hsurj hindex ht
    letI := regularLevelChartedSpace (fun _ _ ↦ (hTime.of_le hk).contMDiffAt) hreg
      (finrank_sub_finrank_real_eq hdim)
    ∃ C : ChartedSpace (Fin d → ℝ) {x : X // g (x, t) = c}, letI := C
      IsManifold (𝓘(ℝ, Fin d → ℝ)) k {x : X // g (x, t) = c} ∧
      Nonempty ({z : Level // Time z = t} ≃ₘ^k⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯
        {x : X // g (x, t) = c}) := by
  let := LevelAtlas
  have := isManifold_regularFredholmLevelSet hk hg hFred hsurj hindex
  have hTime := contMDiff_levelSetTime hk hg hFred hsurj hindex
  have hreg := isRegularValue_levelSetTime hk hg hFred hsurj hindex ht
  let := regularLevelChartedSpace (fun _ _ ↦ (hTime.of_le hk).contMDiffAt) hreg
    (finrank_sub_finrank_real_eq hdim)
  have hEmbed := isSmoothEmbedding_coe_regularLevel hk (fun _ _ ↦ hTime.contMDiffAt)
    hreg (finrank_sub_finrank_real_eq hdim)
  let gₜ : X → Y := fun x ↦ g (x, t)
  have hgₜ : ContDiff ℝ k gₜ := hg.comp (contDiff_id.prodMk contDiff_const)
  have hEnd x (hx : gₜ x = c) := endpoint_fredholm hk hg hFred hindex ht hx
  have hEF x (hx : gₜ x = c) : (fderiv ℝ gₜ x).IsFredholm := (hEnd x hx).1
  have hES x (hx : gₜ x = c) : Surjective (fderiv ℝ gₜ x) := (hEnd x hx).2.1
  have hEI x (hx : gₜ x = c) : (fderiv ℝ gₜ x).index = d := (hEnd x hx).2.2
  let C := regularFredholmLevelSetChartedSpace hk hgₜ hEF hES hEI
  let e : {z : Level // Time z = t} ≃ {x // gₜ x = c} :=
    { toFun := fun z ↦ ⟨z.1.1.1, by
        have hz := z.1.2
        have ht' : z.1.1.2 = t := z.2
        simpa only [gₜ, ← ht', Prod.mk.eta] using hz⟩
      invFun := fun x ↦ ⟨⟨(x.1, t), x.2⟩, rfl⟩
      left_inv := fun z ↦ Subtype.ext (Subtype.ext (Prod.ext rfl z.2.symm))
      right_inv := fun _ ↦ rfl }
  have hLevel := contMDiff_regularFredholmLevelSet_inclusion hk hg hFred hsurj hindex
  have hforward : ContMDiff (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, X)) k
      (fun z : {z : Level // Time z = t} ↦ z.1.1.1) :=
    (ContinuousLinearMap.fst ℝ X ℝ).contDiff.contMDiff.comp
      (hLevel.comp hEmbed.isImmersion.contMDiff)
  have hbackward : ContMDiff (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, X × ℝ)) k
      (fun x : {x // gₜ x = c} ↦ (x.1, t)) :=
    (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)).comp
      (contMDiff_regularFredholmLevelSet_inclusion hk hgₜ hEF hES hEI)
  have he : ContMDiff (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, Fin d → ℝ)) k e :=
    contMDiff_codRestrict_regularFredholmLevelSet hk hgₜ hEF hES hEI hforward
      (fun z ↦ (e z).2)
  have he' : ContMDiff (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, Fin d → ℝ)) k e.symm := by
    apply (ContMDiff.iff_comp_isImmersion hEmbed.isImmersion).2
    have hInto := contMDiff_codRestrict_regularFredholmLevelSet hk hg hFred hsurj hindex
      hbackward (fun x ↦ x.2)
    exact ⟨hInto.continuous.subtype_mk (fun _ ↦ rfl), hInto⟩
  exact ⟨C, isManifold_regularFredholmLevelSet hk hgₜ hEF hES hEI, ⟨⟨e, he, he'⟩⟩⟩

include hk hg hFred hsurj hindex in
/-- The solution band of a regular path equation of index `d + 1` is a `C^k` manifold with
boundary, provided the two endpoint equations are regular. Its boundary is precisely the union
of the two time faces, and is `C^k` diffeomorphic to the disjoint union of the endpoint level
sets, each with a `d`-dimensional `C^k` atlas. The band has smooth inclusion in the state-time
space. Compactness of the band is an additional requirement for a compact cobordism. -/
theorem pathLevelSet_cobordism (h₀ : IsRegularParameter g c 0)
    (h₁ : IsRegularParameter g c 1) :
    ∃ (C₀ : ChartedSpace (Fin d → ℝ) {x : X // g (x, 0) = c})
      (C₁ : ChartedSpace (Fin d → ℝ) {x : X // g (x, 1) = c})
      (C : ChartedSpace (EuclideanHalfSpace (d + 1)) (Time ⁻¹' Icc (0 : ℝ) 1)),
      letI := C₀
      letI := C₁
      letI := C
      IsManifold (𝓘(ℝ, Fin d → ℝ)) k {x : X // g (x, 0) = c} ∧
      IsManifold (𝓘(ℝ, Fin d → ℝ)) k {x : X // g (x, 1) = c} ∧
      IsManifold (𝓡∂ (d + 1)) k (Time ⁻¹' Icc (0 : ℝ) 1) ∧
      (𝓡∂ (d + 1)).boundary (Time ⁻¹' Icc (0 : ℝ) 1) =
        {w : Time ⁻¹' Icc (0 : ℝ) 1 | Time w.1 = 0 ∨ Time w.1 = 1} ∧
      ContMDiff (𝓡∂ (d + 1)) (𝓘(ℝ, X × ℝ)) k
        (fun w : Time ⁻¹' Icc (0 : ℝ) 1 ↦ w.1.1) ∧
      Nonempty (↥((𝓡∂ (d + 1)).boundary (Time ⁻¹' Icc (0 : ℝ) 1)) ≃ₘ^k⟮
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, Fin d → ℝ)⟯
        ({x : X // g (x, 0) = c} ⊕ {x : X // g (x, 1) = c})) := by
  let := LevelAtlas
  have := isManifold_regularFredholmLevelSet hk hg hFred hsurj hindex
  have : IsManifold Ilevel 1 Level := IsManifold.of_le hk
  have hTime := contMDiff_levelSetTime hk hg hFred hsurj hindex
  have hreg₀ := isRegularValue_levelSetTime hk hg hFred hsurj hindex h₀
  have hreg₁ := isRegularValue_levelSetTime hk hg hFred hsurj hindex h₁
  have hdim : finrank ℝ (Fin (d + 1) → ℝ) = d + 1 := by simp
  let C := scalarRegularBandChartedSpace (hTime.of_le hk) hdim hreg₀ hreg₁ zero_lt_one
  have hBand := isManifold_scalarRegularBand hdim hreg₀ hreg₁ hk hTime zero_lt_one
  let := regularLevelChartedSpace (fun _ _ ↦ (hTime.of_le hk).contMDiffAt) hreg₀
    (finrank_sub_finrank_real_eq hdim)
  let := regularLevelChartedSpace (fun _ _ ↦ (hTime.of_le hk).contMDiffAt) hreg₁
    (finrank_sub_finrank_real_eq hdim)
  obtain ⟨C₀, hM₀, ⟨e₀⟩⟩ := exists_diff_endpoint hk hg hFred hsurj hindex h₀ hdim
  obtain ⟨C₁, hM₁, ⟨e₁⟩⟩ := exists_diff_endpoint hk hg hFred hsurj hindex h₁ hdim
  let := C₀
  let := C₁
  refine ⟨C₀, C₁, C, hM₀, hM₁, hBand, boundary_scalarRegularBand hdim hreg₀ hreg₁ hk hTime
    zero_lt_one, ?_, ?_⟩
  · exact (contMDiff_regularFredholmLevelSet_inclusion hk hg hFred hsurj hindex).comp
      (contMDiff_subtypeVal_scalarRegularBand hdim hreg₀ hreg₁ hk hTime zero_lt_one)
  · exact ⟨(scalarRegularBandBoundaryDiffeomorph (hTime.of_le hk) hdim hreg₀ hreg₁
      zero_lt_one k).trans (e₀.sumCongr e₁)⟩

end JainFirst
