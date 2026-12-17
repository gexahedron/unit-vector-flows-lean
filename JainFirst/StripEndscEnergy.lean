module

public import JainFirst.StripEndEnergy
import all JainFirst.StripEndEnergy
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Tail estimates using derivatives within the closed strip

Strip maps are smooth up to the sides. Green's formula uses continuity on the
rectangle and differentiability in its interior, so no smooth extension across a side
is needed for the slice-action identity or for the resulting differential inequality.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Interval RealInnerProductSpace Topology

namespace JainFirst

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T

omit [FiniteDimensional ℝ V] in
private theorem stripSlice_deriv_eq_within {u : ℝ × ℝ → V} {a s : ℝ} (hs : a ≤ s)
    (hu : ContDiffOn ℝ 1 u (Ici a ×ˢ T)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun r ↦ u (s, r)) t = fderivWithin ℝ u (Ici a ×ˢ T) (s, t) (0, 1) := by
  have hline : HasDerivAt (fun r : ℝ ↦ (s, r)) (0, 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hd := (hu.differentiableOn one_ne_zero (s, t) ⟨hs, Ioo_subset_Icc_self ht⟩).hasFDerivWithinAt
  have hd' := hd.comp_hasDerivWithinAt t hline.hasDerivWithinAt (fun _ hr ↦ ⟨hs, hr⟩)
  exact (hd'.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv

private theorem integral_stripEnd_window {σ : SymplecticForm V} {u : ℝ × ℝ → V}
    {L₀ L₁ : Submodule ℝ V} {a b c : ℝ} (hca : c ≤ a) (hab : a ≤ b)
    (hu : ContDiffOn ℝ 2 u (Ici c ×ˢ T))
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ s ≥ c, u (s, 0) ∈ L₀) (hu₁ : ∀ s ≥ c, u (s, 1) ∈ L₁) :
    let D := fderivWithin ℝ u (Ici c ×ˢ T)
    (∫ z in Icc a b ×ˢ T, σ (D z (1, 0)) (D z (0, 1))) =
      stripSliceAction σ (fun t ↦ u (b, t)) - stripSliceAction σ (fun t ↦ u (a, t)) := by
  let Ω := Ici c ×ˢ T
  let D := fderivWithin ℝ u Ω
  let B := σ.toBilinForm.toContinuousBilinearMap
  let f := fun z ↦ B (u z) (D z (0, 1))
  let g := fun z ↦ -B (u z) (D z (1, 0))
  have hsub : Icc (a, (0 : ℝ)) (b, 1) ⊆ Ω := fun _ hz ↦
    ⟨hca.trans hz.1.1, hz.1.2, hz.2.2⟩
  have hd := hu.fderivWithin ((uniqueDiffOn_Ici c).prod uniqueDiffOn_Icc_zero_one)
    (m := 1) (by norm_num)
  have hf : ContDiffOn ℝ 1 f Ω :=
    (contDiffOn_const.clm_apply (hu.of_le (by norm_num))).clm_apply
      (hd.clm_apply contDiffOn_const)
  have hg : ContDiffOn ℝ 1 g Ω :=
    ((contDiffOn_const.clm_apply (hu.of_le (by norm_num))).clm_apply
      (hd.clm_apply contDiffOn_const)).neg
  let f' := fderivWithin ℝ f Ω
  let g' := fderivWithin ℝ g Ω
  have hD := (uniqueDiffOn_Ici c).prod uniqueDiffOn_Icc_zero_one
  have hDD : Ω ⊆ closure (interior Ω) := by
    rw [interior_prod_eq, interior_Ici, interior_Icc, closure_prod_eq, closure_Ioi,
      closure_Ioo zero_ne_one]
  have hcurl (z : ℝ × ℝ) (hz : z ∈ Ω) :
      f' z (1, 0) + g' z (0, 1) = 2 * σ (D z (1, 0)) (D z (0, 1)) := by
    have hu' := (hu.differentiableOn (by norm_num) z hz).hasFDerivWithinAt
    have hD' := (hd.differentiableOn one_ne_zero z hz).hasFDerivWithinAt
    have h₁ := ((hasFDerivWithinAt_const B z Ω).clm_apply hu').clm_apply
      (hD'.clm_apply (hasFDerivWithinAt_const (0, 1) z Ω))
    have h₂ := (((hasFDerivWithinAt_const B z Ω).clm_apply hu').clm_apply
      (hD'.clm_apply (hasFDerivWithinAt_const (1, 0) z Ω))).neg
    have hm := (hu z hz).isSymmSndFDerivWithinAt (by simp)
      hD (hDD hz) hz (1, 0) (0, 1)
    have hb (v w : V) : B v w = σ v w := by simp [B]
    rw [show f' z = _ from h₁.fderivWithin (hD z hz),
      show g' z = _ from h₂.fderivWithin (hD z hz)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, zero_apply,
      ContinuousLinearMap.flip_apply, map_zero, zero_add, add_zero]
    rw [hm]
    simp only [hb]
    dsimp only [D, Ω]
    let v := fderivWithin ℝ u (Ici c ×ˢ T) z (1, 0)
    let w := fderivWithin ℝ u (Ici c ×ˢ T) z (0, 1)
    have hskew : σ.toBilinForm w v = -σ.toBilinForm v w := (σ.neg_eq v w).symm
    rw [hskew]
    ring
  have hI : IntegrableOn (fun z ↦ f' z (1, 0) + g' z (0, 1))
      (Icc (a, (0 : ℝ)) (b, 1)) := by
    have hcont : ContinuousOn (fun z ↦ 2 * σ (D z (1, 0)) (D z (0, 1))) Ω :=
      continuousOn_const.mul
        ((continuousOn_const (c := B)).clm_apply (hd.continuousOn.clm_apply continuousOn_const)
          |>.clm_apply (hd.continuousOn.clm_apply continuousOn_const))
    exact ((hcont.mono hsub).integrableOn_compact isCompact_Icc).congr_fun
      (fun z hz ↦ (hcurl z (hsub hz)).symm) measurableSet_Icc
  have hnhds (z : ℝ × ℝ) (hz : z ∈ Ioo a b ×ˢ Ioo (0 : ℝ) 1) : Ω ∈ 𝓝 z :=
    prod_mem_nhds (Ici_mem_nhds (hca.trans_lt hz.1.1)) (Icc_mem_nhds hz.2.1 hz.2.2)
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le _ _ f' g' (a, 0) (b, 1)
    ⟨hab, zero_le_one⟩ (hf.continuousOn.mono hsub) (hg.continuousOn.mono hsub)
    (fun z hz ↦ by
      change HasFDerivAt f (fderivWithin ℝ f Ω z) z
      rw [fderivWithin_of_mem_nhds (hnhds z hz)]
      exact ((hf.contDiffAt (hnhds z hz)).differentiableAt one_ne_zero).hasFDerivAt)
    (fun z hz ↦ by
      change HasFDerivAt g (fderivWithin ℝ g Ω z) z
      rw [fderivWithin_of_mem_nhds (hnhds z hz)]
      exact ((hg.contDiffAt (hnhds z hz)).differentiableAt one_ne_zero).hasFDerivAt) hI
  have hside {t : ℝ} (ht : t ∈ T) {L : Submodule ℝ V} (hL : σ.IsIsotropic L)
      (hline : ∀ s ≥ c, u (s, t) ∈ L) : (∫ s in a..b, g (s, t)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b)]
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro s hs
    have hcs := hca.trans_lt hs.1
    have hp : HasDerivAt (fun r : ℝ ↦ (r, t)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    have hd₀ := (hu.differentiableOn (by norm_num) (s, t) ⟨hcs.le, ht⟩).hasFDerivWithinAt
    have hmaps : MapsTo (fun r : ℝ ↦ (r, t)) (Ici c) Ω := fun _ hr ↦ ⟨hr, ht⟩
    have hdr := (hd₀.comp_hasDerivWithinAt s hp.hasDerivWithinAt hmaps).hasDerivAt
      (Ici_mem_nhds hcs)
    have hnear : ∀ᶠ r in 𝓝 s, r ∈ Ici c := Ici_mem_nhds hcs
    have hmem : ∀ᶠ r in 𝓝 s, u (r, t) - u (s, t) ∈ L :=
      hnear.mono fun r hr ↦ L.sub_mem (hline r hr) (hline s hcs.le)
    have htan := hdr.hasFDerivAt.apply_mem_of_eventually_sub_mem
      L.isClosed_of_finiteDimensional hmem (1 : ℝ)
    change -σ (u (s, t)) (D (s, t) (1, 0)) = 0
    rw [SymplecticForm.isIsotropic_iff.mp hL _ (hline s hcs.le) _
      (by simpa using htan), neg_zero]
  have hslice (s : ℝ) (hs : c ≤ s) :
      (∫ t in (0 : ℝ)..1, f (s, t)) = 2 * stripSliceAction σ (fun t ↦ u (s, t)) := by
    rw [stripSliceAction, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Icc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [stripSlice_deriv_eq_within hs (hu.of_le (by norm_num)) ht]
      rfl
  rw [setIntegral_congr_fun measurableSet_Icc (fun z hz ↦ hcurl z (hsub hz)),
    integral_const_mul, ← Icc_prod_Icc, hside (right_mem_Icc.mpr zero_le_one) hL₁ hu₁,
    hside (left_mem_Icc.mpr zero_le_one) hL₀ hu₀, hslice b (hca.trans hab), hslice a hca] at h
  linarith only [h]

/-- On a strip tail with isotropic linear boundaries, a coercive bound on the vertical speed
gives exponential area decay via the slice action and the transverse spectral gap. All
coordinate derivatives are taken within the closed tail. -/
theorem stripEnd_areaTail_le_exp_of_coercive {σ : SymplecticForm V} {J₀ : V →L[ℝ] V}
    {u : ℝ × ℝ → V} {L₀ L₁ : Submodule ℝ V} {a c γ : ℝ}
    (hc : 0 < c) (hJ₀ : ∀ w, ‖J₀ w‖ = ‖w‖) (hσ : ∀ v w, σ v w = -⟪v, J₀ w⟫)
    (hgap : IsStripSpectralGap J₀ L₀ L₁ γ)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu : ContDiffOn ℝ 2 u (Ici a ×ˢ T))
    (hu₀ : ∀ s ≥ a, u (s, 0) ∈ L₀) (hu₁ : ∀ s ≥ a, u (s, 1) ∈ L₁)
    {e : ℝ × ℝ → ℝ} (he : IntegrableOn e (Ici a ×ˢ T))
    (harea : ∀ z ∈ Ici a ×ˢ T, e z =
      σ (fderivWithin ℝ u (Ici a ×ˢ T) z (1, 0)) (fderivWithin ℝ u (Ici a ×ˢ T) z (0, 1)))
    (hcoercive : ∀ z ∈ Ici a ×ˢ T, c * ‖fderivWithin ℝ u (Ici a ×ˢ T) z (0, 1)‖ ^ 2 ≤ e z) :
    ∀ s ≥ a, (∫ z in Ici s ×ˢ T, e z) ≤ (∫ z in Ici a ×ˢ T, e z) *
      Real.exp (-(2 * (c * γ)) * (s - a)) := by
  let D := fderivWithin ℝ u (Ici a ×ˢ T)
  let q := fun s : ℝ ↦ ∫ t in T, e (s, t)
  let A := fun s : ℝ ↦ stripSliceAction σ (fun t ↦ u (s, t))
  let B := σ.toBilinForm.toContinuousBilinearMap
  have hd : ContinuousOn D (Ici a ×ˢ T) :=
    (hu.fderivWithin ((uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one)
      (m := 1) (by norm_num)).continuousOn
  have hec : ContinuousOn e (Ici a ×ˢ T) :=
    ((continuousOn_const (c := B)).clm_apply (hd.clm_apply continuousOn_const)
      |>.clm_apply (hd.clm_apply continuousOn_const)).congr harea
  have hqc : ContinuousOn q (Ici a) := by
    have h := TauCeti.continuousOn_parametric_intervalIntegral_of_continuousOn
      (μ := volume) (f := fun s t ↦ e (s, t)) (a := 0) (b := 1)
      (by rwa [uIcc_of_le zero_le_one])
    exact h.congr fun s _ ↦ by
      simp only [q, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at he
  have hqi : IntegrableOn q (Ici a) := he.integral_prod_left
  have hF {U : Set ℝ} (hU : U ⊆ Ici a) :
      (∫ z in U ×ˢ T, e z) = ∫ s in U, q s := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod _ (he.mono_measure (Measure.prod_mono (Measure.restrict_mono hU le_rfl)
      le_rfl))
  have hAct (s : ℝ) (hs : a ≤ s) : |A s| ≤ (2 * (c * γ))⁻¹ * q s := by
    have hline : ContDiff ℝ 1 (fun t : ℝ ↦ (s, t)) := contDiff_const.prodMk contDiff_id
    have hv := (hu.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).comp
      hline.contDiffOn (fun _ ht ↦ ⟨hs, ht⟩)
    have ha := abs_stripSliceAction_le_of_spectralGap hJ₀ hσ hgap hv (hu₀ s hs) (hu₁ s hs)
    have hder : (∫ t in T, ‖deriv (fun r ↦ u (s, r)) t‖ ^ 2) =
        ∫ t in T, ‖D (s, t) (0, 1)‖ ^ 2 := by
      simp only [integral_Icc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [stripSlice_deriv_eq_within hs (hu.of_le (by norm_num)) ht]
    have hline' : MapsTo (fun t : ℝ ↦ (s, t)) T (Ici a ×ˢ T) := fun _ ht ↦ ⟨hs, ht⟩
    have hspeed : ContinuousOn (fun t ↦ ‖D (s, t) (0, 1)‖ ^ 2) T :=
      ((hd.clm_apply continuousOn_const).norm.pow 2).comp hline.continuous.continuousOn hline'
    have hq := setIntegral_mono_on (μ := volume) (hspeed.integrableOn_Icc.const_mul c)
      ((hec.comp hline.continuous.continuousOn hline').integrableOn_Icc)
      measurableSet_Icc (fun t ht ↦ hcoercive (s, t) ⟨hs, ht⟩)
    rw [integral_const_mul] at hq
    change |A s| ≤ (2 * γ)⁻¹ * (∫ t in T, ‖deriv (fun r ↦ u (s, r)) t‖ ^ 2) at ha
    rw [hder] at ha
    apply (le_inv_mul_iff₀ (by positivity [hgap.1])).mpr
    calc
      2 * (c * γ) * |A s| = c * (2 * γ * |A s|) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        ((le_inv_mul_iff₀ (mul_pos two_pos hgap.1)).mp ha) hc.le).trans hq
  have hwindow (s b : ℝ) (hs : a ≤ s) (hb : s ≤ b) :
      (∫ r in Icc s b, q r) = A b - A s := by
    rw [← hF (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))]
    exact (setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
        (fun z hz ↦ harea z ⟨hs.trans hz.1.1, hz.2⟩)).trans
      (integral_stripEnd_window hs hb hu hL₀ hL₁ hu₀ hu₁)
  have htail (s : ℝ) (hs : a ≤ s) : (∫ r in Ici s, q r) = -A s := by
    have hlim : Tendsto A atTop (𝓝 (A s + ∫ r in Ici s, q r)) := by
      refine ((tendsto_integral_Ico_integral_Ici s (hqi.mono_set (Ici_subset_Ici.mpr hs))
        tendsto_id).const_add (A s)).congr' ?_
      filter_upwards [eventually_ge_atTop s] with b hb
      simp only [id_eq]
      rw [← integral_Icc_eq_integral_Ico, hwindow s b hs hb]
      ring
    have hAint : IntegrableAtFilter A atTop := by
      refine ⟨Ici s, Ici_mem_atTop s, ?_⟩
      have hAc : ContinuousOn A (Ici a) := by
        have hcont : ContinuousOn (fun z ↦ B (u z) (D z (0, 1))) (Ici a ×ˢ T) :=
          ((continuousOn_const (c := B)).clm_apply hu.continuousOn).clm_apply
            (hd.clm_apply continuousOn_const)
        have h := TauCeti.continuousOn_parametric_intervalIntegral_of_continuousOn
          (μ := volume) (f := fun s t ↦ B (u (s, t)) (D (s, t) (0, 1))) (a := 0) (b := 1)
          (by rwa [uIcc_of_le zero_le_one])
        refine (continuousOn_const (c := (1 / 2 : ℝ)).mul h).congr fun b hb ↦ ?_
        change stripSliceAction σ (fun t ↦ u (b, t)) =
          (1 / 2) * ∫ t in (0 : ℝ)..1, B (u (b, t)) (D (b, t) (0, 1))
        rw [stripSliceAction, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          rw [stripSlice_deriv_eq_within hb (hu.of_le (by norm_num)) ht]
          rfl
      apply ((hqi.mono_set (Ici_subset_Ici.mpr hs)).const_mul (2 * (c * γ))⁻¹).mono'
        ((hAc.mono (Ici_subset_Ici.mpr hs)).aestronglyMeasurable measurableSet_Ici)
      filter_upwards [self_mem_ae_restrict measurableSet_Ici] with b hb
      exact hAct b (hs.trans hb)
    have hz := hAint.eq_zero_of_tendsto (fun U hU ↦ by
      obtain ⟨b, hb⟩ := mem_atTop_sets.mp hU
      rw [← top_le_iff, ← Real.volume_Ici (a := b)]
      exact measure_mono hb) hlim
    linarith only [hz]
  intro s hs
  rw [hF (Ici_subset_Ici.mpr hs), hF (Subset.rfl : Ici a ⊆ Ici a)]
  exact stripTailEnergy_le_exp (mul_pos hc hgap.1) hqc hqi
    (fun b hb ↦ by rw [htail b hb]; exact (neg_le_abs _).trans (hAct b hb)) s hs

/-- Uniform exponential decay of the within-derivative on a closed strip implies the same
decay of the coordinate values when the two linear boundary planes are disjoint. -/
theorem exists_stripEnd_value_add_deriv_le_exp {u : ℝ × ℝ → V} {L₀ L₁ : Submodule ℝ V}
    {a C δ : ℝ} (hC : 0 < C) (hL : Disjoint L₀ L₁)
    (hu : ContDiffOn ℝ 1 u (Ici a ×ˢ T))
    (hu₀ : ∀ s ≥ a, u (s, 0) ∈ L₀) (hu₁ : ∀ s ≥ a, u (s, 1) ∈ L₁)
    (hder : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      ‖fderivWithin ℝ u S (s, t)‖ ≤ C * Real.exp (-δ * s)) :
    ∃ B > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      ‖u (s, t)‖ + ‖fderivWithin ℝ u S (s, t)‖ ≤ B * Real.exp (-δ * s) := by
  obtain ⟨P, hP, hpath⟩ := L₀.exists_norm_sq_le_mul_integral_norm_deriv_sq_of_disjoint L₁ hL
  refine ⟨(Real.sqrt P + 1) * C, by positivity, ?_⟩
  filter_upwards [hder, eventually_gt_atTop a] with s hds hs
  let v := fun t : ℝ ↦ u (s, t)
  let R := C * Real.exp (-δ * s)
  have hv : ContDiffOn ℝ 1 v T :=
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨hs.le, ht⟩)
  have hD : ContinuousOn (fderivWithin ℝ u (Ici a ×ˢ T)) (Ici a ×ˢ T) :=
    (hu.fderivWithin ((uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one) (m := 0)
      (by norm_num)).continuousOn
  have hq : (∫ t in T, ‖deriv v t‖ ^ 2) ≤ R ^ 2 := by
    have hq' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        ‖deriv v t‖ ^ 2 ≤ R ^ 2 := by
      have hset : Ici a ×ˢ T = S ∩ Prod.fst ⁻¹' Ici a := by
        ext z
        exact ⟨fun hz ↦ ⟨⟨mem_univ _, hz.2⟩, hz.1⟩, fun hz ↦ ⟨hz.2, hz.1.2⟩⟩
      rw [stripSlice_deriv_eq_within hs.le hu ht, hset,
        fderivWithin_inter (continuous_fst.continuousAt.preimage_mem_nhds (Ici_mem_nhds hs))]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact ((fderivWithin ℝ u S (s, t)).le_opNorm (0, 1)).trans (by
        simpa only [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one]
          using hds t (Ioo_subset_Icc_self ht))
    rw [← show (∫ _ in T, R ^ 2) = R ^ 2 by simp]
    simp only [integral_Icc_eq_integral_Ioo]
    apply setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioo hq'
    have hi : ContinuousOn (fun t ↦ ‖fderivWithin ℝ u (Ici a ×ˢ T) (s, t) (0, 1)‖ ^ 2) T :=
      ((hD.clm_apply continuousOn_const).norm.pow 2).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hs.le, ht⟩)
    exact (hi.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun t ht ↦ by rw [stripSlice_deriv_eq_within hs.le hu ht]) measurableSet_Ioo
  intro t ht
  have hv' : ‖v t‖ ≤ Real.sqrt P * R := by
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [R]; positivity)).mp
    rw [mul_pow, Real.sq_sqrt hP.le]
    exact (hpath v hv (hu₀ s hs.le) (hu₁ s hs.le) t ht).trans
      (mul_le_mul_of_nonneg_left hq hP.le)
  calc
    _ ≤ Real.sqrt P * R + R := add_le_add hv' (hds t ht)
    _ = _ := by dsimp [R]; ring

end JainFirst
