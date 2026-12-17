module

public import JainFirst.Pairwise.CobordismFixedBoundaryTraceIdempotentAlignment
import JainFirst.Native.StripAnalysis.TailC1Composition
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# One actual real strip gauge aligning both fixed-side traces at an end

Use the two measured idempotent alignments on their own literal edges
and interpolate in the physical transverse variable. The gauge and its
actual inverse tend to the identity with the original first-jet rate,
without requiring either to intertwine a complex structure with a
constant one.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise

open Floer
open Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "𝟙" => ContinuousLinearMap.id ℝ V
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot

private def fixedBoundaryTraceAngularMix (D₀ D₁ : ℝ → Endo) (z : Point) : Endo :=
  𝟙 + (1 - z.2) • D₀ z.1 + z.2 • D₁ z.1

private theorem contDiff_fixedBoundaryTraceAngularMix {D₀ D₁ : ℝ → Endo}
    (h₀ : ContDiff ℝ ∞ D₀) (h₁ : ContDiff ℝ ∞ D₁) :
    ContDiff ℝ ∞ (fixedBoundaryTraceAngularMix D₀ D₁) :=
  (contDiff_const.add ((contDiff_const.sub contDiff_snd).smul (h₀.comp contDiff_fst))).add
    (contDiff_snd.smul (h₁.comp contDiff_fst))

private theorem fixedBoundaryTraceAngularMix_jet_le
    {D₀ D₁ : ℝ → Endo} (h₀ : ContDiff ℝ 1 D₀) (h₁ : ContDiff ℝ 1 D₁)
    (z : Point) (hz : z ∈ closedStrip) :
    ‖fixedBoundaryTraceAngularMix D₀ D₁ z - 𝟙‖ +
      ‖fderivWithin ℝ (fixedBoundaryTraceAngularMix D₀ D₁) closedStrip z‖ ≤
      2 * (‖D₀ z.1‖ + ‖deriv D₀ z.1‖ + (‖D₁ z.1‖ + ‖deriv D₁ z.1‖)) := by
  have htz : z.2 ∈ Width := hz
  have hL₀ := (h₀.differentiable one_ne_zero z.1).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_fst
  have hL₁ := (h₁.differentiable one_ne_zero z.1).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_fst
  have h₀a : HasFDerivAt (fun z : Point ↦ 1 - z.2) (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
    exact hasFDerivAt_snd.const_sub (1 : ℝ)
  have H := ((h₀a.smul hL₀).const_add 𝟙).add (hasFDerivAt_snd.smul hL₁)
  have hUD : UniqueDiffOn ℝ closedStrip := by
    rw [show closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 from Set.ext (fun z ↦ by simp [closedStrip])]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have H' := H.hasFDerivWithinAt.fderivWithin (hUD z hz)
  have hD (w : Point) : fderivWithin ℝ (fixedBoundaryTraceAngularMix D₀ D₁) closedStrip z w =
      ((1 - z.2) * w.1) • deriv D₀ z.1 + (-w.2) • D₀ z.1 +
        ((z.2 * w.1) • deriv D₁ z.1 + w.2 • D₁ z.1) := by
    have H'' := DFunLike.congr_fun H' w
    change fderivWithin ℝ (fixedBoundaryTraceAngularMix D₀ D₁) closedStrip z w = _ at H''
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_smul] using H''
  have hα : ‖1 - z.2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr htz.2)]
    linarith [htz.1]
  have hβ : ‖z.2‖ ≤ 1 := by rw [Real.norm_of_nonneg htz.1]; exact htz.2
  have hV : ‖fixedBoundaryTraceAngularMix D₀ D₁ z - 𝟙‖ ≤ ‖D₀ z.1‖ + ‖D₁ z.1‖ := by
    have h : fixedBoundaryTraceAngularMix D₀ D₁ z - 𝟙 = (1 - z.2) • D₀ z.1 + z.2 • D₁ z.1 := by
      dsimp [fixedBoundaryTraceAngularMix]; abel
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hα)
      (by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hβ))
  have hT : ‖fderivWithin ℝ (fixedBoundaryTraceAngularMix D₀ D₁) closedStrip z‖ ≤
      ‖D₀ z.1‖ + ‖deriv D₀ z.1‖ + (‖D₁ z.1‖ + ‖deriv D₁ z.1‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [hD]
    have hsc (a : ℝ) (ha : ‖a‖ ≤ ‖w‖) (L : Endo) : ‖a • L‖ ≤ ‖L‖ * ‖w‖ := by
      rw [norm_smul, mul_comm ‖L‖]
      exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    have hprod {a : ℝ} (ha : ‖a‖ ≤ 1) : ‖a * w.1‖ ≤ ‖w‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (norm_fst_le w)
    have hs₀ := hsc ((1 - z.2) * w.1) (hprod hα) (deriv D₀ z.1)
    have ht₀ := hsc (-w.2) (by simpa only [norm_neg] using norm_snd_le w) (D₀ z.1)
    have hs₁ := hsc (z.2 * w.1) (hprod hβ) (deriv D₁ z.1)
    have ht₁ := hsc w.2 (norm_snd_le w) (D₁ z.1)
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hs₀ ht₀))
      ((norm_add_le _ _).trans (add_le_add hs₁ ht₁))) |>.trans_eq (by ring)
  nlinarith only [hV, hT, norm_nonneg (deriv D₀ z.1), norm_nonneg (deriv D₁ z.1)]

variable [CompleteSpace V]

/-- The actual two moving trace ranges straighten simultaneously on the
whole physical end, with measured quantitative first jets of both maps. -/
theorem exists_cobordismFixedBoundary_traceAngularGauge
    (P₀ P₁ : ℝ → Endo) (Q₀ Q₁ : Endo) (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hQi₀ : ∀ v, Q₀ (Q₀ v) = Q₀ v) (hQi₁ : ∀ v, Q₁ (Q₁ v) = Q₁ v)
    (hPi₀ : ∀ s v, P₀ s (P₀ s v) = P₀ s v) (hPi₁ : ∀ s v, P₁ s (P₁ s v) = P₁ s v)
    (positive : Bool) {r : ℝ} (hr : 0 < r)
    {C₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hRate₀ : ∀ᶠ s in tail positive, ‖P₀ s - Q₀‖ + ‖deriv P₀ s‖ ≤ C₀ * Real.exp (-r * |s|))
    (hRate₁ : ∀ᶠ s in tail positive, ‖P₁ s - Q₁‖ + ‖deriv P₁ s‖ ≤ C₁ * Real.exp (-r * |s|)) :
    ∃ (A B : Point → Endo) (C : ℝ), 0 < C ∧ ContDiff ℝ ∞ A ∧
      (∀ z, B z = (A z).inverse) ∧
      ∀ᶠ s in tail positive,
        MapsTo (A (s,0)) (P₀ s).range Q₀.range ∧ MapsTo (B (s,0)) Q₀.range (P₀ s).range ∧
        MapsTo (A (s,1)) (P₁ s).range Q₁.range ∧ MapsTo (B (s,1)) Q₁.range (P₁ s).range ∧
        ∀ t ∈ Width, (A (s,t)).IsInvertible ∧ ContDiffAt ℝ ∞ B (s,t) ∧
          ‖A (s,t) - 𝟙‖ + ‖fderivWithin ℝ A closedStrip (s,t)‖ ≤ C * Real.exp (-r * |s|) ∧
          ‖B (s,t) - 𝟙‖ + ‖fderivWithin ℝ B closedStrip (s,t)‖ ≤ C * Real.exp (-r * |s|) := by
  let D₀ (s : ℝ) := cobordismFixedBoundary_traceAlignment (P₀ s) Q₀ - 𝟙
  let D₁ (s : ℝ) := cobordismFixedBoundary_traceAlignment (P₁ s) Q₁ - 𝟙
  let A := fixedBoundaryTraceAngularMix D₀ D₁
  let B (z : Point) := (A z).inverse
  let C := 2 * (‖((2 : ℝ) • Q₀) - 𝟙‖ * C₀ + ‖((2 : ℝ) • Q₁) - 𝟙‖ * C₁) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hD₀ : ContDiff ℝ ∞ D₀ := by
    unfold D₀ cobordismFixedBoundary_traceAlignment
    exact (contDiff_const.add (contDiff_const.clm_comp (hP₀.sub contDiff_const))).sub contDiff_const
  have hD₁ : ContDiff ℝ ∞ D₁ := by
    unfold D₁ cobordismFixedBoundary_traceAlignment
    exact (contDiff_const.add (contDiff_const.clm_comp (hP₁.sub contDiff_const))).sub contDiff_const
  have hA : ContDiff ℝ ∞ A := contDiff_fixedBoundaryTraceAngularMix hD₀ hD₁
  have hR : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖A (s,t) - 𝟙‖ + ‖fderivWithin ℝ A closedStrip (s,t)‖ ≤ C * Real.exp (-r * |s|) := by
    filter_upwards [hRate₀, hRate₁] with s hR₀ hR₁ t ht
    have HA := fixedBoundaryTraceAngularMix_jet_le (hD₀.of_le (by simp)) (hD₁.of_le (by simp)) (s,t) ht
    have H₀ := (cobordismFixedBoundary_traceAlignment_jetBound P₀ Q₀ (hP₀.of_le (by simp)) s).trans
      (mul_le_mul_of_nonneg_left hR₀ (norm_nonneg _))
    have H₁ := (cobordismFixedBoundary_traceAlignment_jetBound P₁ Q₁ (hP₁.of_le (by simp)) s).trans
      (mul_le_mul_of_nonneg_left hR₁ (norm_nonneg _))
    rw [← deriv_sub_const] at H₀ H₁
    change ‖D₀ s‖ + ‖deriv D₀ s‖ ≤ _ at H₀
    change ‖D₁ s‖ + ‖deriv D₁ s‖ ≤ _ at H₁
    exact HA.trans ((mul_le_mul_of_nonneg_left (add_le_add H₀ H₁) (by norm_num)).trans (by
      dsimp [C]
      nlinarith only [Real.exp_nonneg (-r * |s|)]))
  have hT := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
  have hSmall : ∀ᶠ s in tail positive, C * Real.exp (-r * |s|) < 1 := by
    have hh := hT.const_mul C
    rw [mul_zero] at hh
    exact hh.eventually (Iio_mem_nhds one_pos)
  have hInv : ∀ᶠ s in tail positive, ∀ t ∈ Width, (A (s,t)).IsInvertible := by
    filter_upwards [hR, hSmall] with s hs hS t ht
    apply ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt (L := 𝟙) (C := 1)
      (fun x ↦ ⟨x, rfl⟩) (fun x ↦ by simp)
    rw [one_mul]
    exact ((le_add_of_nonneg_right (fderivWithin ℝ A closedStrip (s,t)).opNorm_nonneg).trans (hs t ht)).trans_lt hS
  have hU : (𝟙 : Endo).IsInvertible := ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ V)
  have hSmooth : ContDiffAt ℝ 1 (fun X : Endo ↦ X.inverse) (𝟙 : Endo) := hU.contDiffAt_map_inverse
  have hB : ∃ K > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖B (s,t) - 𝟙‖ + ‖fderivWithin ℝ B closedStrip (s,t)‖ ≤ K * Real.exp (-r * |s|) := by
    obtain ⟨K, hK, hRate⟩ := exists_closedStrip_tail_C1_comp (fun X : Endo ↦ X.inverse) hSmooth hT hC
      (hR.mono (fun s hs t ht ↦ ⟨(hA.differentiable (by simp) (s,t)).differentiableWithinAt, hs t ht⟩))
    refine ⟨K, hK, hRate.mono (fun s hs t ht ↦ ?_)⟩
    have H := hs t ht
    have hId : (𝟙 : Endo).inverse = 𝟙 :=
      ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ V)
    rw [hId] at H
    exact H
  obtain ⟨K, hK, hRateB⟩ := hB
  refine ⟨A, B, C + K, add_pos hC hK, hA, fun _ ↦ rfl, ?_⟩
  filter_upwards [hR, hInv, hRateB] with s hR' hInv' hRB
  have hA₀ : A (s,0) = cobordismFixedBoundary_traceAlignment (P₀ s) Q₀ := by
    simp [A, fixedBoundaryTraceAngularMix, D₀, add_sub_cancel]
  have hA₁ : A (s,1) = cobordismFixedBoundary_traceAlignment (P₁ s) Q₁ := by
    simp [A, fixedBoundaryTraceAngularMix, D₁, add_sub_cancel]
  have hi₀ := hInv' 0 ⟨le_rfl, zero_le_one⟩
  have hi₁ := hInv' 1 ⟨zero_le_one, le_rfl⟩
  rw [hA₀] at hi₀
  rw [hA₁] at hi₁
  have H₀ := cobordismFixedBoundary_traceAlignment_mapsRanges _ _ (hPi₀ s) hQi₀ hi₀
  have H₁ := cobordismFixedBoundary_traceAlignment_mapsRanges _ _ (hPi₁ s) hQi₁ hi₁
  have HE₀ : B (s,0) = (cobordismFixedBoundary_traceAlignment (P₀ s) Q₀).inverse := congrArg (fun X : Endo ↦ X.inverse) hA₀
  have HE₁ : B (s,1) = (cobordismFixedBoundary_traceAlignment (P₁ s) Q₁).inverse := congrArg (fun X : Endo ↦ X.inverse) hA₁
  refine ⟨?_, ?_, ?_, ?_, fun t ht ↦ ⟨hInv' t ht, ?_, ?_, ?_⟩⟩
  · rw [hA₀]; exact H₀.1
  · rw [HE₀]; exact H₀.2
  · rw [hA₁]; exact H₁.1
  · rw [HE₁]; exact H₁.2
  · exact (hInv' t ht).contDiffAt_map_inverse.comp (s,t) (hA.contDiffAt)
  · exact (hR' t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  · exact (hRB t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

end JainFirst.Pairwise
