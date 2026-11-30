module

public import TauCeti.Analysis.Calculus.AdaptedChart.Family

/-!
# Smooth inverse families on a common window

The common inverse-function neighbourhood is chosen using only first derivatives.
Smoothness and convergence in every finite order then hold on that same neighbourhood.
This backports the smooth-order argument from Tau Ceti's inverse-family construction
to the pinned finite-order interface.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff

namespace JainFirst.HigherConvergence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem smooth_inverse (e : OpenPartialHomeomorph E F)
    (he : ContDiffOn ℝ ∞ e e.source) (hs : ContDiffOn ℝ 1 e.symm e.target) :
    ContDiffOn ℝ ∞ e.symm e.target := by
  refine e.contDiffOn_symm_of_isInvertible_fderiv he fun x hx => ?_
  have hd := (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hds := (hs.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt
    (by norm_num)
  have h₁ := e.fderiv_comp_fderiv_symm (e.map_source hx)
    (by simpa only [e.left_inv hx] using hd) hds
  have h₂ := e.fderiv_symm_comp_fderiv (e.map_source hx)
    (by simpa only [e.left_inv hx] using hd) hds
  rw [e.left_inv hx] at h₁ h₂
  exact ⟨ContinuousLinearEquiv.equivOfInverse' _ _ h₁ h₂, rfl⟩

/-- Smooth maps converging in every finite order have local inverses with one common
source and target window, smooth there and converging in every finite order. The
windows and the eventual smoothness assertion are chosen before the derivative order. -/
theorem exists_smooth_inverse_family {α : Type*} {l : Filter α}
    {f : α → E → F} {f₀ : E → F} {s : Set E} {x : E}
    (hs : IsOpen s) (hx : x ∈ s)
    (hf : ∀ᶠ a in l, ContDiffOn ℝ ∞ (f a) s) (hf₀ : ContDiffOn ℝ ∞ f₀ s)
    (hconv : ∀ k : ℕ, ∀ y ∈ s, TauCeti.TendstoContDiffAt ℝ k f f₀ l y)
    (hinv : (fderiv ℝ f₀ x).IsInvertible) :
    ∃ (e₀ : OpenPartialHomeomorph E F) (e : α → OpenPartialHomeomorph E F) (T : Set F),
      IsOpen T ∧ f₀ x ∈ T ∧ ⇑e₀ = f₀ ∧ x ∈ e₀.source ∧ e₀.source ⊆ s ∧
      T ⊆ e₀.target ∧ ContDiffOn ℝ ∞ e₀.symm e₀.target ∧
      (∀ᶠ a in l, ⇑(e a) = f a ∧ (e a).source = e₀.source ∧ T ⊆ (e a).target ∧
        ContDiffOn ℝ ∞ (e a).symm (e a).target) ∧
      ∀ k : ℕ, ∀ y ∈ T, TauCeti.TendstoContDiffAt ℝ k
        (fun a => ⇑(e a).symm) e₀.symm l y := by
  obtain ⟨e₀, e, T, hT, hxT, he₀, hxe₀, hsrc, hT₀, hs₀, hev, hlim⟩ :=
    TauCeti.exists_openPartialHomeomorph_tendstoContDiffAt_symm hs hx (by decide : 1 ≤ 1)
      (hf.mono fun a ha => ha.of_le (by simp)) (hf₀.of_le (by simp)) (hconv 1) hinv
  have he₀s : ContDiffOn ℝ ∞ e₀ e₀.source := he₀ ▸ hf₀.mono hsrc
  have hsi₀ := smooth_inverse e₀ he₀s hs₀
  have hev' : ∀ᶠ a in l, ⇑(e a) = f a ∧ (e a).source = e₀.source ∧
      T ⊆ (e a).target ∧ ContDiffOn ℝ ∞ (e a) (e a).source ∧
      ContDiffOn ℝ ∞ (e a).symm (e a).target := by
    filter_upwards [hev, hf] with a ha hfa
    have hsm : ContDiffOn ℝ ∞ (e a) (e a).source :=
      ha.1 ▸ hfa.mono (ha.2.1 ▸ hsrc)
    exact ⟨ha.1, ha.2.1, ha.2.2.1, hsm, smooth_inverse (e a) hsm ha.2.2.2⟩
  refine ⟨e₀, e, T, hT, hxT, he₀, hxe₀, hsrc, hT₀, hsi₀,
    hev'.mono fun a ha => ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.2⟩, ?_⟩
  intro k y hy
  have hforward : TauCeti.TendstoContDiffAt ℝ k (fun a => ⇑(e a)) e₀ l (e₀.symm y) := by
    rw [he₀]
    exact (hconv k _ (hsrc (e₀.map_target (hT₀ hy)))).congr
      (hev'.mono fun a ha => ha.1.symm)
  refine hforward.symm (hT₀ hy) (hlim y hy).tendsto ?_
    ((he₀s.contDiffAt (e₀.open_source.mem_nhds (e₀.map_target (hT₀ hy)))).of_le (by simp))
    ((hsi₀.contDiffAt (e₀.open_target.mem_nhds (hT₀ hy))).of_le (by simp))
  filter_upwards [tendsto_fst.eventually hev',
    tendsto_snd.eventually (hT.mem_nhds hy)] with p hp hpT
  have hpt := hp.2.2.1 hpT
  exact ⟨hpt,
    (hp.2.2.2.1.contDiffAt ((e p.1).open_source.mem_nhds ((e p.1).map_target hpt))).of_le
      (by simp),
    (hp.2.2.2.2.contDiffAt ((e p.1).open_target.mem_nhds hpt)).of_le (by simp)⟩

variable [CompleteSpace F]

/-- Smooth adapted normal extensions admit local inverses on common windows with
convergence in every finite order. Only total reality at the base point and convergence
of the structure along the parametrized submanifold are required. -/
theorem exists_smooth_adaptedNormalExtension_family {α : Type*} {l : Filter α}
    {γ : E → F} {J : α → F → F →L[ℝ] F} {J₀ : F → F →L[ℝ] F}
    {U : Set E} {Ω : Set F} {x : E} (hU : IsOpen U) (hΩ : IsOpen Ω) (hx : x ∈ U)
    (hγ : ContDiffOn ℝ ∞ γ U) (hγΩ : MapsTo γ U Ω)
    (hJ : ∀ᶠ a in l, ContDiffOn ℝ ∞ (J a) Ω) (hJ₀ : ContDiffOn ℝ ∞ J₀ Ω)
    (hconv : ∀ k : ℕ, ∀ y ∈ U, TauCeti.TendstoContDiffAt ℝ k J J₀ l (γ y))
    (hsq : ∀ v, J₀ (γ x) (J₀ (γ x) v) = -v)
    (hinj : Injective (fderiv ℝ γ x))
    (htr : IsMaximalTotallyReal (J₀ (γ x)).toLinearMap (fderiv ℝ γ x).range) :
    ∃ (e₀ : OpenPartialHomeomorph (E × E) F)
      (e : α → OpenPartialHomeomorph (E × E) F) (T : Set F),
      IsOpen T ∧ γ x ∈ T ∧ T ⊆ Ω ∧
      ⇑e₀ = TauCeti.adaptedNormalExtension γ J₀ ∧ (x, 0) ∈ e₀.source ∧
      e₀.source ⊆ U ×ˢ univ ∧ T ⊆ e₀.target ∧ ContDiffOn ℝ ∞ e₀.symm e₀.target ∧
      (∀ᶠ a in l, ⇑(e a) = TauCeti.adaptedNormalExtension γ (J a) ∧
        (e a).source = e₀.source ∧ T ⊆ (e a).target ∧
        ContDiffOn ℝ ∞ (e a).symm (e a).target) ∧
      ∀ k : ℕ, ∀ y ∈ T, TauCeti.TendstoContDiffAt ℝ k
        (fun a => ⇑(e a).symm) e₀.symm l y := by
  have hinv := (TauCeti.isInvertible_fderiv_adaptedNormalExtension_zero_iff
    ((hγ.contDiffAt (hU.mem_nhds hx)).of_le (by simp))
    (hJ₀.continuousOn.continuousAt (hΩ.mem_nhds (hγΩ hx))) hsq hinj).2 htr
  obtain ⟨e₀, e, T, hT, hxT, he₀, hxe₀, hsrc, hT₀, hs₀, hev, hlim⟩ :=
    exists_smooth_inverse_family
      (f := fun a => TauCeti.adaptedNormalExtension γ (J a))
      (f₀ := TauCeti.adaptedNormalExtension γ J₀) (x := (x, 0))
      (hU.prod isOpen_univ) ⟨hx, mem_univ (0 : E)⟩
      (hJ.mono fun a ha => TauCeti.contDiffOn_adaptedNormalExtension hU
        (by simpa using hγ) ha hγΩ)
      (TauCeti.contDiffOn_adaptedNormalExtension hU (by simpa using hγ) hJ₀ hγΩ)
      (fun k p hp => TauCeti.tendstoContDiffAt_adaptedNormalExtension hU hΩ
        (hγ.of_le (by simp)) hγΩ (hJ.mono fun a ha => ha.of_le (by simp))
        (hJ₀.of_le (by simp)) hp.1 (hconv k _ hp.1)) hinv
  rw [TauCeti.adaptedNormalExtension_zero] at hxT
  refine ⟨e₀, e, T ∩ Ω, hT.inter hΩ, ⟨hxT, hγΩ hx⟩, inter_subset_right, he₀,
    hxe₀, hsrc, inter_subset_left.trans hT₀, hs₀, ?_, fun k y hy => hlim k y hy.1⟩
  exact hev.mono fun a ha => ⟨ha.1, ha.2.1, inter_subset_left.trans ha.2.2.1, ha.2.2.2⟩

end JainFirst.HigherConvergence
