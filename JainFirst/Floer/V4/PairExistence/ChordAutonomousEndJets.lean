module

public import JainFirst.Floer.V4.PairExistence.ChordEndChartRates
public import JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
public import JainFirst.Floer.V4.PairExistence.ChordStripWindowDomains
public import JainFirst.LagrangianBoundaryChart
import all JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
import all JainFirst.BoundaryBootstrapRemoval
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Upgrading the actual ordinary strip from C¹ to every derivative

An adapted Lagrangian chart at each of the two sides supplies the exact real
reflection conditions. The middle window uses the original centered chart.
The rate transfers through the fixed charts in both directions.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti TopologicalSpace WithLp
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000

namespace JainFirst.Floer.V4

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "I𝓌" => 𝓘(ℝ, W)
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop


omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [I.Boundaryless] in
private theorem chart_autonomous_cr {J : SmoothAlmostComplexStructure I M}
    {χ : PartialDiffeomorph I I𝓌 M W ∞} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn P I ∞ u S) {z : ℝ × ℝ} (hz : z ∈ S) (hχ : u z ∈ χ.source)
    (hcr : mfderivWithin P I u S z (0, 1) = J (u z) (mfderivWithin P I u S z (1, 0))) :
    fderivWithin ℝ (χ ∘ u) S z (0, 1) =
      J.chartPushforward χ.toOpenPartialHomeomorph (χ (u z)) (fderivWithin ℝ (χ ∘ u) S z (1, 0)) := by
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hd := χ.mdifferentiableAt (by simp) hχ
  have hd' := χ.symm.mdifferentiableAt (by simp) (χ.map_source hχ)
  have hD := mfderivWithin_comp (u := univ) z hd.mdifferentiableWithinAt
    (hu.mdifferentiableOn (by simp) z hz) (mapsTo_univ _ _) (hS z hz).uniqueMDiffWithinAt
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hD
  have hPush := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism χ.toOpenPartialHomeomorph hχ hd hd'
  simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hPush
  have hder (w : ℝ × ℝ) : fderivWithin ℝ (χ ∘ u) S z w =
      mfderiv I I𝓌 χ (u z) (mfderivWithin P I u S z w) :=
    DFunLike.congr_fun hD (show TangentSpace P z from w)
  rw [hder (0, 1), hder (1, 0), hcr]
  exact congrArg (fun L : TangentSpace I (u z) →L[ℝ] TangentSpace I𝓌 (χ (u z)) ↦
    (L (mfderivWithin P I u S z (1, 0)) : W)) hPush

omit [FiniteDimensional ℝ E] in
private theorem exists_autonomous_end_window_jets {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : SmoothAlmostComplexStructure I M} {u : ℝ × ℝ → M} {x : M}
    {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {χ : PartialDiffeomorph I I𝓌 M W ∞}
    (hxψ : x ∈ ψ.source) (hxχ : x ∈ χ.source) (hzψ : ψ x = 0) (hzχ : χ x = 0)
    (hu : ContMDiffOn P I ∞ u S) (out : Bool) (hlim : Tendsto u ((F out) ×ˢ 𝓟 T) (𝓝 x))
    (hcr : ∀ z ∈ S, mfderivWithin P I u S z (0, 1) = J (u z) (mfderivWithin P I u S z (1, 0)))
    {rate C : ℝ} (hrate : 0 < rate) (hC : 0 ≤ C)
    (hC1 : ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ C * Real.exp (-rate * |s|))
    (kind : Option Bool) {R : W ≃ₗᵢ[ℝ] W} (hR : Involutive R)
    (htrace : kind ≠ none → ∀ s : ℝ, u (s, chordWindowBase kind) ∈ χ.source →
      let w := χ (u (s, chordWindowBase kind))
      let B := J.chartPushforward χ.toOpenPartialHomeomorph w
      R w = w ∧ ∀ v, R (B v) = -B (R v)) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ chordWindowTimes kind,
      ‖iteratedFDerivWithin ℝ k (ψ ∘ u) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  let c := chordWindowBase kind
  let f := χ ∘ u
  let B := J.chartPushforward χ.toOpenPartialHomeomorph
  have hB : ContDiffOn ℝ ∞ B χ.target := J.contDiffOn_chartPushforward χ.contMDiffOn χ.symm.contMDiffOn
  obtain ⟨d, hd, hdχ⟩ := Metric.mem_nhds_iff.1 (χ.open_target.mem_nhds (hzχ ▸ χ.map_source hxχ))
  let K₀ := closedBall (0 : W) (d / 2)
  have hK₀ : K₀ ⊆ χ.target := (closedBall_subset_ball (half_lt_self hd)).trans hdχ
  obtain ⟨ρ, hρ, _, hρone, _, hρt⟩ := (isCompact_closedBall (0 : W) (d / 2)).exists_contDiff_cutoff_eventuallyEq_one
    χ.open_target hK₀
  let B' (w : W) := ρ w • B w
  have hB' : ContDiff ℝ ∞ B' := hB.contDiff_smul_of_tsupport_subset χ.open_target hρ.contDiffOn hρt
  have hB'eq (w : W) (hw : w ∈ K₀) : B' w = B w := by
    change ρ w • B w = B w
    rw [(hρone w hw).self_of_nhds, one_smul]
  let U := χ.source ∩ χ ⁻¹' ball (0 : W) (d / 2)
  have hU : IsOpen U := χ.contMDiffOn.continuousOn.isOpen_inter_preimage χ.open_source isOpen_ball
  have hxU : x ∈ U := ⟨hxχ, hzχ ▸ mem_ball_self (half_pos hd)⟩
  have hnear' := eventually_prod_principal_iff.mp (hlim.eventually (hU.mem_nhds hxU))
  obtain ⟨r, hr, hnear⟩ := tail_eventually_exists out hnear'
  let Q := (stripEndRay out r) ×ˢ T
  have hQ : Q ⊆ S := fun _ h ↦ ⟨mem_univ _, h.2⟩
  have hmap : MapsTo u Q χ.source := fun z hz ↦ (hnear z.1 hz.1 z.2 hz.2).1
  have hf : ContDiffOn ℝ ∞ f Q := contMDiffOn_iff_contDiffOn.1 (χ.contMDiffOn.comp (hu.mono hQ) hmap)
  have hnearQ : ∀ᶠ s : ℝ in F out, s ∈ stripEndRay out r := by
    cases out
    · exact eventually_ge_atTop r
    · exact eventually_le_atBot (-r)
  have hJsq (z : ℝ × ℝ) (hz : z ∈ Q) (w : W) : B' (f z) (B' (f z) w) = -w := by
    have hsrc := hmap hz
    have htar : f z ∈ χ.target := χ.map_source hsrc
    have hK : f z ∈ K₀ := ball_subset_closedBall (hnear z.1 hz.1 z.2 hz.2).2
    rw [hB'eq _ hK]
    simpa only [B, SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply χ.toOpenPartialHomeomorph htar
      (χ.mdifferentiableAt (by simp) (χ.map_target htar)) (χ.symm.mdifferentiableAt (by simp) htar) w
  have hcr' : ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      fderivWithin ℝ f S (s, t) (1, 0) + B' (f (s, t)) (fderivWithin ℝ f S (s, t) (0, 1)) = 0 := by
    filter_upwards [hnearQ] with s hs t ht
    have hz : (s, t) ∈ Q := ⟨hs, ht⟩
    have hw : f (s, t) ∈ K₀ := ball_subset_closedBall (hnear s hs t ht).2
    have h := chart_autonomous_cr hu (hQ hz) (hmap hz) (hcr (s, t) (hQ hz))
    change fderivWithin ℝ f S (s, t) (0, 1) = B (f (s, t)) (fderivWithin ℝ f S (s, t) (1, 0)) at h
    rw [← hB'eq (f (s, t)) hw] at h
    rw [h, hJsq _ hz]
    exact add_neg_cancel _
  have h0 : ∀ i ≤ (1 : ℕ), ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      ‖iteratedFDerivWithin ℝ i (ψ ∘ u) S (s, t)‖ ≤ C' * Real.exp (-rate * |s|) := by
    intro i hi
    refine ⟨C, hC, hC1.mono fun s hs t ht ↦ ?_⟩
    rcases i with _ | i
    · rw [norm_iteratedFDerivWithin_zero]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht)
    · have hzero : i = 0 := by omega
      subst i
      have hd : UniqueDiffWithinAt ℝ S (s, t) :=
        (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) _ ⟨mem_univ _, ht⟩
      change ‖iteratedFDerivWithin ℝ 1 (ψ ∘ u) S (s, t)‖ ≤ _
      rw [norm_iteratedFDerivWithin_one _ hd]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht)
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_centered_stripEnd_chart_jet_le_exp hxψ hxχ hzψ hzχ hu out hlim
    hrate (show T ⊆ T from Subset.rfl) 0 (fun i hi ↦ h0 i (hi.trans zero_le_one))
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_centered_stripEnd_chart_jet_le_exp hxψ hxχ hzψ hzχ hu out hlim
    hrate (show T ⊆ T from Subset.rfl) 1 h0
  have hC' : ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      ‖f (s, t)‖ + ‖fderivWithin ℝ f S (s, t)‖ ≤ (C₀ + C₁) * Real.exp (-rate * |s|) := by
    filter_upwards [hb₀, hb₁] with s hz hd t ht
    have h₀ := hz t ht
    have h₁ := hd t ht
    rw [norm_iteratedFDerivWithin_zero] at h₀
    have huq : UniqueDiffWithinAt ℝ S (s, t) :=
      (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) _ ⟨mem_univ _, ht⟩
    rw [norm_iteratedFDerivWithin_one (χ ∘ u) huq] at h₁
    rw [add_mul]
    exact add_le_add h₀ h₁
  obtain ⟨Ω, K, hK, hKU, hΩ, hwidth, hshape, hcover, hreal⟩ := exists_chordStripWindow_geometry kind
  have hc : c ∈ T := by cases kind with | none => simp [c, chordWindowBase] | some b => cases b <;> simp [c, chordWindowBase]
  have htrace' : ∀ᶠ s : ℝ in F out, ∀ y : ℝ, (y : ℂ) ∈ Ω →
      R (f (s, c)) = f (s, c) ∧ ∀ v, R (B' (f (s, c)) v) = -B' (f (s, c)) (R v) := by
    filter_upwards [hnearQ] with s hs y hy
    have hw : f (s, c) ∈ K₀ := ball_subset_closedBall (hnear s hs c hc).2
    rw [hB'eq (f (s, c)) hw]
    exact htrace (hreal y hy) s (hmap (show (s, c) ∈ Q from ⟨hs, hc⟩))
  have hj (i : ℕ) := exists_stripEnd_window_jets hK hKU hΩ hwidth (kind.getD false) c hshape
    hcover hR hB' out hf hcr' (hnearQ.mono fun s hs t ht ↦
      ContinuousLinearMap.ext (hJsq (s, t) ⟨hs, ht⟩)) htrace' hrate (add_nonneg hC₀ hC₁) hC' i
  have htSub : chordWindowTimes kind ⊆ T := by
    cases kind with
    | none => exact Icc_subset_Icc (by norm_num) (by norm_num)
    | some b => cases b <;> exact Icc_subset_Icc (by norm_num) (by norm_num)
  exact exists_centered_stripEnd_chart_jet_le_exp hxχ hxψ hzχ hzψ hu out hlim hrate htSub k (fun i _ ↦ hj i)

variable {A₀ A₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀]
  [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ A₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ A₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Quantitative C¹ decay in a centered end chart for an actual autonomous strip
with embedded Lagrangian sides gives every within derivative at the same rate. -/
theorem exists_autonomous_end_allOrders_exp {form : SmoothTwoForm I M}
    (hω : form.IsNondegenerate) {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {i₀ : N₀ → M} {i₁ : N₁ → M} (h₀ : hω.IsLagrangianEmbedding I₀ i₀)
    (h₁ : hω.IsLagrangianEmbedding I₁ i₁) {a : N₀} {b : N₁}
    {x : M} (ha : i₀ a = x) (hb : i₁ b = x)
    {ψ : PartialDiffeomorph I I𝓌 M W ∞} (hx : x ∈ ψ.source) (hzero : ψ x = 0)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I ∞ u S) (out : Bool)
    (hlim : Tendsto u ((F out) ×ˢ 𝓟 T) (𝓝 x))
    (hcr : ∀ z ∈ S, mfderivWithin P I u S z (0, 1) = J (u z) (mfderivWithin P I u S z (1, 0)))
    (hlo : ∀ s : ℝ, u (s, 0) ∈ range i₀) (hup : ∀ s : ℝ, u (s, 1) ∈ range i₁)
    {rate C : ℝ} (hrate : 0 < rate) (hC : 0 ≤ C)
    (hC1 : ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ C * Real.exp (-rate * |s|))
    (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      ‖iteratedFDerivWithin ℝ k (ψ ∘ u) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  have hl {n : ℕ} (χ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
      (hs : x ∈ χ.source) (hχ : χ x = 0) (upper : Bool) {L : Set M}
      (himg : χ.toOpenPartialHomeomorph.IsImage L (boundaryPlane n))
      (hstd : ∀ v ∈ χ.target ∩ (boundaryPlane n : Set _),
        J.chartPushforward χ.toOpenPartialHomeomorph v = boundaryStandardComplex n)
      (htr : ∀ s : ℝ, u (s, chordWindowBase (some upper)) ∈ L) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ chordWindowTimes (some upper),
        ‖iteratedFDerivWithin ℝ k (ψ ∘ u) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
    let R := boundaryReflection n
    have hR : Involutive R := fun w ↦ by
      apply ofLp_injective (p := 2)
      simp only [R, boundaryReflection_ofLp, neg_neg]
    apply exists_autonomous_end_window_jets hx hs hzero hχ hu out hlim hcr hrate hC hC1 (some upper) hR ?_ k
    intro _ s hs'
    let w := χ (u (s, chordWindowBase (some upper)))
    have hw : w ∈ boundaryPlane n := (himg hs').2 (htr s)
    have ht : w ∈ χ.target := χ.map_source hs'
    change R w = w ∧ ∀ v, R (J.chartPushforward χ.toOpenPartialHomeomorph w v) =
      -J.chartPushforward χ.toOpenPartialHomeomorph w (R v)
    rw [hstd w ⟨ht, hw⟩]
    refine ⟨?_, fun v ↦ ?_⟩
    · apply ofLp_injective (p := 2)
      rw [mem_boundaryPlane] at hw
      simp only [R, boundaryReflection_ofLp, hw, neg_zero]
      exact Prod.ext rfl hw.symm
    · apply ofLp_injective (p := 2)
      simp only [R, boundaryReflection_ofLp, boundaryStandardComplex_ofLp, ofLp_neg,
        Prod.neg_mk, neg_neg]
  obtain ⟨χ₀, hχ₀, hz₀, him₀, _, hstd₀⟩ := exists_lagrangianBoundaryChart hω hJ h₀ a
  obtain ⟨χ₁, hχ₁, hz₁, him₁, _, hstd₁⟩ := exists_lagrangianBoundaryChart hω hJ h₁ b
  obtain ⟨B₀, hB₀, hlow⟩ := hl χ₀ (ha ▸ hχ₀) (ha ▸ hz₀) false him₀ hstd₀
    (fun s ↦ by simpa [chordWindowBase] using hlo s)
  obtain ⟨B₁, hB₁, hupp⟩ := hl χ₁ (hb ▸ hχ₁) (hb ▸ hz₁) true him₁ hstd₁
    (fun s ↦ by simpa [chordWindowBase] using hup s)
  obtain ⟨Bm, hBm, hmid⟩ := exists_autonomous_end_window_jets hx hx hzero hzero hu out hlim hcr hrate hC hC1
    none (R := LinearIsometryEquiv.refl ℝ W) (fun _ ↦ rfl) (fun hn ↦ (hn rfl).elim) k
  let B := B₀ + B₁ + Bm
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [hlow, hupp, hmid] with s hs₀ hs₁ hsm t ht
  obtain ⟨side, hh⟩ := chordWindowTimes_cover t ht
  cases side with
  | none =>
    exact (hsm t hh).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.exp_nonneg _))
  | some b =>
    cases b
    · exact (hs₀ t hh).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.exp_nonneg _))
    · exact (hs₁ t hh).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.exp_nonneg _))

end JainFirst.Floer.V4
