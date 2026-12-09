module

public import JainFirst.Unconditional.Extraction.JetPrecomposition
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Smooth compact convergence under smooth operations

Three general facts about sequences of functions converging together with all their within
derivatives, uniformly on a compact set `K ⊆ s` (`s` with unique derivatives):

* `tendstoUniformlyOn_iteratedFDerivWithin_comp_left`: post-composition with one fixed smooth
  map `Φ` preserves the convergence (Faà di Bruno: the derivatives of `Φ ∘ f` are the Taylor
  compositions of those of `Φ` along `f` and those of `f`, and these depend continuously on both,
  `FormalMultilinearSeries.taylorComp_sub_taylorComp_isLittleO`);
* `tendstoUniformlyOn_iteratedFDerivWithin_prodMk`: pairing preserves the convergence;
* `tendstoUniformlyOn_iteratedFDerivWithin_fderivWithin_apply`: so does taking the within
  derivative in a fixed direction.

Smoothness of the sequence is needed only for large indices.
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped ContDiff Topology Uniformity

namespace JainFirst.Unconditional.DiscWindowData

set_option autoImplicit false

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Uniform convergence on a set, in a normed group, is convergence of the differences to `0`
along `p ×ˢ 𝓟 s`. -/
theorem tendstoUniformlyOn_iff_tendsto_sub {ι α F : Type*} [SeminormedAddCommGroup F]
    {G : ι → α → F} {g : α → F} {p : Filter ι} {s : Set α} :
    TendstoUniformlyOn G g p s ↔
      Tendsto (fun q : ι × α ↦ G q.1 q.2 - g q.2) (p ×ˢ 𝓟 s) (𝓝 0) := by
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [eventually_prod_principal_iff]
  refine eventually_congr (Eventually.of_forall fun n ↦ forall₂_congr fun x _ ↦ ?_)
  rw [dist_zero_right, dist_comm, dist_eq_norm]

/-- A constant sequence converges uniformly to itself. -/
theorem tendstoUniformlyOn_const_seq {ι α β : Type*} [UniformSpace β] {g : α → β}
    {p : Filter ι} {s : Set α} : TendstoUniformlyOn (fun _ : ι ↦ g) g p s := fun _ hu ↦
  Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu

/-- A bounded function plus a function tending to zero is eventually bounded. -/
theorem isBoundedUnder_norm_of_tendsto_sub {α F : Type*} [SeminormedAddCommGroup F]
    {l : Filter α} {u v : α → F} (h : Tendsto (fun a ↦ u a - v a) l (𝓝 0))
    (hv : l.IsBoundedUnder (· ≤ ·) (fun a ↦ ‖v a‖)) :
    l.IsBoundedUnder (· ≤ ·) (fun a ↦ ‖u a‖) := by
  obtain ⟨b, hb⟩ := hv
  rw [eventually_map] at hb
  have h1 : ∀ᶠ a in l, ‖u a - v a‖ < 1 := by
    have h' := (continuous_norm.tendsto (0 : F)).comp h
    rw [norm_zero] at h'
    exact h'.eventually (gt_mem_nhds one_pos)
  refine isBoundedUnder_of_eventually_le (a := 1 + b) ?_
  filter_upwards [h1, hb] with a ha hb'
  calc ‖u a‖ = ‖(u a - v a) + v a‖ := by rw [sub_add_cancel]
    _ ≤ ‖u a - v a‖ + ‖v a‖ := norm_add_le _ _
    _ ≤ 1 + b := add_le_add ha.le hb'

/-- A function bounded on `K` is eventually bounded along `p ×ˢ 𝓟 K`. -/
theorem isBoundedUnder_of_bound_on {ι α : Type*} {p : Filter ι} {K : Set α} {v : α → ℝ}
    {C : ℝ} (h : ∀ x ∈ K, v x ≤ C) :
    (p ×ˢ 𝓟 K).IsBoundedUnder (· ≤ ·) (fun a : ι × α ↦ v a.2) :=
  isBoundedUnder_of_eventually_le (a := C)
    (eventually_prod_principal_iff.2 (Eventually.of_forall fun _ x hx ↦ h x hx))

/-- Uniform convergence of the zeroth within derivatives is uniform convergence of the values. -/
theorem tendstoUniformlyOn_of_iteratedFDerivWithin_zero {f : ℕ → X → Y} {f₀ : X → Y}
    {s K : Set X}
    (h : TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ 0 (f m) s)
      (iteratedFDerivWithin ℝ 0 f₀ s) atTop K) :
    TendstoUniformlyOn f f₀ atTop K := by
  have h' :=
    (continuousMultilinearCurryFin0 ℝ X Y).isometry.uniformContinuous.comp_tendstoUniformlyOn h
  refine (h'.congr (Eventually.of_forall fun m x _ ↦ ?_)).congr_right fun x _ ↦ ?_
  · simp [iteratedFDerivWithin_zero_apply]
  · simp [iteratedFDerivWithin_zero_apply]

/-- **Post-composition with a fixed smooth map.** If `f m → f₀` with every within derivative,
uniformly on the compact `K ⊆ s`, and `Φ` is smooth on a set `t` containing the values, then
`Φ ∘ f m → Φ ∘ f₀` with every within derivative, uniformly on `K`. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_comp_left
    {Φ : Y → Z} {f : ℕ → X → Y} {f₀ : X → Y} {s : Set X} {t : Set Y} {K : Set X}
    (hK : IsCompact K) (hKs : K ⊆ s) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hΦ : ContDiffOn ℝ ∞ Φ t)
    (hf : ∀ᶠ m in atTop, ContDiffOn ℝ ∞ (f m) s ∧ MapsTo (f m) s t)
    (hf₀ : ContDiffOn ℝ ∞ f₀ s) (hf₀t : MapsTo f₀ s t)
    (hconv : ∀ i, TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i (f m) s)
      (iteratedFDerivWithin ℝ i f₀ s) atTop K) (k : ℕ) :
    TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k (Φ ∘ f m) s)
      (iteratedFDerivWithin ℝ k (Φ ∘ f₀) s) atTop K := by
  set l : Filter (ℕ × X) := atTop ×ˢ 𝓟 K with hl
  have hlK : ∀ᶠ a in l, a.2 ∈ K :=
    eventually_prod_principal_iff.2 (Eventually.of_forall fun _ _ hy ↦ hy)
  have hlf : ∀ᶠ a in l, ContDiffOn ℝ ∞ (f a.1) s ∧ MapsTo (f a.1) s t :=
    eventually_prod_principal_iff.2 (hf.mono fun _ hm _ _ ↦ hm)
  have h0 : TendstoUniformlyOn f f₀ atTop K :=
    tendstoUniformlyOn_of_iteratedFDerivWithin_zero (hconv 0)
  -- The derivatives of `Φ` along `f m` converge to those along `f₀`.
  have hΦconv : ∀ j : ℕ, Tendsto (fun a : ℕ × X ↦ iteratedFDerivWithin ℝ j Φ t (f a.1 a.2) -
      iteratedFDerivWithin ℝ j Φ t (f₀ a.2)) l (𝓝 0) := by
    intro j
    have hU : TendstoUniformlyOn (fun m x ↦ iteratedFDerivWithin ℝ j Φ t (f m x))
        (fun x ↦ iteratedFDerivWithin ℝ j Φ t (f₀ x)) atTop K := by
      apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      intro x₀ hx₀
      have hg : ContinuousWithinAt (iteratedFDerivWithin ℝ j Φ t) t (f₀ x₀) :=
        hΦ.continuousOn_iteratedFDerivWithin (by simp) ht _ (hf₀t (hKs hx₀))
      have hKev : ∀ᶠ y : ℕ × X in atTop ×ˢ 𝓝[K] x₀, y.2 ∈ K :=
        tendsto_snd.eventually self_mem_nhdsWithin
      have hf₀c : Tendsto (fun y : ℕ × X ↦ f₀ y.2) (atTop ×ˢ 𝓝[K] x₀) (𝓝 (f₀ x₀)) :=
        ((hf₀.continuousOn.mono hKs) x₀ hx₀).tendsto.comp tendsto_snd
      have hA : Tendsto (fun y : ℕ × X ↦ f₀ y.2) (atTop ×ˢ 𝓝[K] x₀) (𝓝[t] (f₀ x₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨hf₀c, hKev.mono fun y hy ↦ hf₀t (hKs hy)⟩
      have hdiff : Tendsto (fun y : ℕ × X ↦ f y.1 y.2 - f₀ y.2) (atTop ×ˢ 𝓝[K] x₀) (𝓝 0) :=
        (tendstoUniformlyOn_iff_tendsto_sub.1 h0).mono_left
          (Filter.prod_mono le_rfl inf_le_right)
      have hB₀ : Tendsto (fun y : ℕ × X ↦ f y.1 y.2) (atTop ×ˢ 𝓝[K] x₀) (𝓝 (f₀ x₀)) := by
        have := hdiff.add hf₀c
        simpa only [sub_add_cancel, zero_add] using this
      have hev : ∀ᶠ y : ℕ × X in atTop ×ˢ 𝓝[K] x₀, f y.1 y.2 ∈ t := by
        have h1 : ∀ᶠ y : ℕ × X in atTop ×ˢ 𝓝[K] x₀, MapsTo (f y.1) s t :=
          tendsto_fst.eventually (hf.mono fun _ hm ↦ hm.2)
        filter_upwards [h1, hKev] with y hy hyK
        exact hy (hKs hyK)
      have hB : Tendsto (fun y : ℕ × X ↦ f y.1 y.2) (atTop ×ˢ 𝓝[K] x₀) (𝓝[t] (f₀ x₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨hB₀, hev⟩
      exact ((hg.tendsto.comp hA).prodMk_nhds (hg.tendsto.comp hB)).mono_right
        (nhds_le_uniformity _)
    exact tendstoUniformlyOn_iff_tendsto_sub.1 hU
  -- Bounds of the limit jets on `K`.
  have hbdd₂ : ∀ j : ℕ, l.IsBoundedUnder (· ≤ ·)
      (fun a : ℕ × X ↦ ‖iteratedFDerivWithin ℝ j Φ t (f₀ a.2)‖) := by
    intro j
    have hc : ContinuousOn (fun x ↦ iteratedFDerivWithin ℝ j Φ t (f₀ x)) K :=
      (hΦ.continuousOn_iteratedFDerivWithin (by simp) ht).comp (hf₀.continuousOn.mono hKs)
        (fun x hx ↦ hf₀t (hKs hx))
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact isBoundedUnder_of_bound_on hC
  have hqbdd₂ : ∀ j : ℕ, l.IsBoundedUnder (· ≤ ·)
      (fun a : ℕ × X ↦ ‖iteratedFDerivWithin ℝ j f₀ s a.2‖) := by
    intro j
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((hf₀.continuousOn_iteratedFDerivWithin (by simp) hs).mono hKs)
    exact isBoundedUnder_of_bound_on hC
  have hqconv : ∀ j : ℕ, Tendsto (fun a : ℕ × X ↦ iteratedFDerivWithin ℝ j (f a.1) s a.2 -
      iteratedFDerivWithin ℝ j f₀ s a.2) l (𝓝 0) := fun j ↦
    tendstoUniformlyOn_iff_tendsto_sub.1 (hconv j)
  have hlo := FormalMultilinearSeries.taylorComp_sub_taylorComp_isLittleO (n := k)
    (p₁ := fun a : ℕ × X ↦ ftaylorSeriesWithin ℝ Φ t (f a.1 a.2))
    (p₂ := fun a : ℕ × X ↦ ftaylorSeriesWithin ℝ Φ t (f₀ a.2))
    (q₁ := fun a : ℕ × X ↦ ftaylorSeriesWithin ℝ (f a.1) s a.2)
    (q₂ := fun a : ℕ × X ↦ ftaylorSeriesWithin ℝ f₀ s a.2) (f := fun _ ↦ (1 : ℝ)) (l := l)
    (fun j _ ↦ isBoundedUnder_norm_of_tendsto_sub (hΦconv j) (hbdd₂ j))
    (fun j _ ↦ (Asymptotics.isLittleO_one_iff ℝ).2 (hΦconv j))
    (fun j _ ↦ isBoundedUnder_norm_of_tendsto_sub (hqconv j) (hqbdd₂ j))
    (fun j _ ↦ hqbdd₂ j)
    (fun j _ ↦ (Asymptotics.isLittleO_one_iff ℝ).2 (hqconv j))
  rw [tendstoUniformlyOn_iff_tendsto_sub]
  refine ((Asymptotics.isLittleO_one_iff ℝ).1 hlo).congr' ?_
  filter_upwards [hlK, hlf] with a haK haf
  have hxs : a.2 ∈ s := hKs haK
  rw [iteratedFDerivWithin_comp (hΦ _ (haf.2 hxs)) (haf.1 _ hxs) ht hs hxs haf.2
      (by simp : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞),
    iteratedFDerivWithin_comp (hΦ _ (hf₀t hxs)) (hf₀ _ hxs) ht hs hxs hf₀t
      (by simp : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞)]

/-- **Pairing** preserves smooth compact convergence. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_prodMk
    {g : ℕ → X → Y} {g₀ : X → Y} {h : ℕ → X → Z} {h₀ : X → Z} {s K : Set X}
    (hKs : K ⊆ s) (hs : UniqueDiffOn ℝ s)
    (hg : ∀ᶠ m in atTop, ContDiffOn ℝ ∞ (g m) s) (hg₀ : ContDiffOn ℝ ∞ g₀ s)
    (hh : ∀ᶠ m in atTop, ContDiffOn ℝ ∞ (h m) s) (hh₀ : ContDiffOn ℝ ∞ h₀ s)
    (cg : ∀ i, TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i (g m) s)
      (iteratedFDerivWithin ℝ i g₀ s) atTop K)
    (ch : ∀ i, TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i (h m) s)
      (iteratedFDerivWithin ℝ i h₀ s) atTop K) (i : ℕ) :
    TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i (fun x ↦ (g m x, h m x)) s)
      (iteratedFDerivWithin ℝ i (fun x ↦ (g₀ x, h₀ x)) s) atTop K := by
  let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i ↦ X) Y Z
  have hpair := (tendstoUniformlyOn_iff_tendsto_sub.1 (cg i)).prodMk_nhds
    (tendstoUniformlyOn_iff_tendsto_sub.1 (ch i))
  have hL := (L.continuous.tendsto _).comp hpair
  rw [Prod.mk_zero_zero, map_zero] at hL
  rw [tendstoUniformlyOn_iff_tendsto_sub]
  refine hL.congr' ?_
  have hev : ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓟 K,
      (ContDiffOn ℝ ∞ (g a.1) s ∧ ContDiffOn ℝ ∞ (h a.1) s) ∧ a.2 ∈ K :=
    (eventually_prod_principal_iff.2 ((hg.and hh).mono fun _ hm _ _ ↦ hm)).and
      (eventually_prod_principal_iff.2 (Eventually.of_forall fun _ _ hy ↦ hy))
  filter_upwards [hev] with a ha
  have hxs : a.2 ∈ s := hKs ha.2
  rw [iteratedFDerivWithin_prodMk (ha.1.1 _ hxs) (ha.1.2 _ hxs) hs hxs
      (by simp : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞),
    iteratedFDerivWithin_prodMk (hg₀ _ hxs) (hh₀ _ hxs) hs hxs
      (by simp : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞)]
  change L (_ - _, _ - _) = _
  rw [← Prod.mk_sub_mk, map_sub]
  rfl

/-- **Directional within derivative** preserves smooth compact convergence. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_fderivWithin_apply
    {τ : ℕ → X → Y} {τ₀ : X → Y} {s K : Set X} (v : X) (hKs : K ⊆ s) (hs : UniqueDiffOn ℝ s)
    (hτ : ∀ᶠ m in atTop, ContDiffOn ℝ ∞ (τ m) s) (hτ₀ : ContDiffOn ℝ ∞ τ₀ s)
    (hconv : ∀ i, TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i (τ m) s)
      (iteratedFDerivWithin ℝ i τ₀ s) atTop K) (i : ℕ) :
    TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i (fun x ↦ fderivWithin ℝ (τ m) s x v) s)
      (iteratedFDerivWithin ℝ i (fun x ↦ fderivWithin ℝ τ₀ s x v) s) atTop K := by
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y v
  let C := continuousMultilinearCurryRightEquiv' ℝ i X Y
  let Λ : ContinuousMultilinearMap ℝ (fun _ : Fin (i + 1) ↦ X) Y →
      ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ X) Y :=
    fun A ↦ ev.compContinuousMultilinearMap (C A)
  have hΛ : UniformContinuous Λ := by
    have h := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i ↦ X)
      (X →L[ℝ] Y) Y ev).uniformContinuous.comp C.isometry.uniformContinuous
    exact h
  have key : ∀ (F : X → Y), ContDiffOn ℝ ∞ F s → ∀ x ∈ s,
      iteratedFDerivWithin ℝ i (fun y ↦ fderivWithin ℝ F s y v) s x =
        Λ (iteratedFDerivWithin ℝ (i + 1) F s x) := by
    intro F hF x hx
    have hF' : ContDiffOn ℝ ∞ (fderivWithin ℝ F s) s := hF.fderivWithin hs (by simp)
    have h1 := ev.iteratedFDerivWithin_comp_left (hF' x hx) hs hx
      (by simp : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞)
    have h2 : iteratedFDerivWithin ℝ i (fderivWithin ℝ F s) s x =
        C (iteratedFDerivWithin ℝ (i + 1) F s x) := by
      rw [iteratedFDerivWithin_succ_eq_comp_right hs hx, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    change iteratedFDerivWithin ℝ i (ev ∘ fderivWithin ℝ F s) s x = _
    rw [h1, h2]
  refine ((hΛ.comp_tendstoUniformlyOn (hconv (i + 1))).congr ?_).congr_right ?_
  · filter_upwards [hτ] with m hm x hx
    exact (key (τ m) hm x (hKs hx)).symm
  · intro x hx
    exact (key τ₀ hτ₀ x (hKs hx)).symm

end JainFirst.Unconditional.DiscWindowData
