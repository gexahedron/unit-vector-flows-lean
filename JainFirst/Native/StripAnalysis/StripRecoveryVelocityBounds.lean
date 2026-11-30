module

public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# First jets of the velocity in actual inverse strip coordinates

A fixed finite-dimensional recovery function takes the original feature
and the translated physical displacement. The parameter velocity is its
true derivative on the longitudinal ambient velocity. Its first jet
keeps the exponential rate on a bounded interval of shifts.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open Floer NativeInterface.V2
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {Z A E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)

private theorem mapsTo_strip_longitudinalShift (r : ℝ) :
    MapsTo (fun z : Point ↦ z + (r, 0)) closedStrip closedStrip := by
  intro z hz
  change (z + (r, 0)).2 ∈ Icc 0 1
  rwa [Prod.snd_add, add_zero]

private theorem fderivWithin_comp_strip_longitudinalShift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point → F} (hf : DifferentiableOn ℝ f closedStrip) (r : ℝ) {z : Point} (hz : z ∈ closedStrip) :
    fderivWithin ℝ (f ∘ fun w : Point ↦ w + (r, 0)) closedStrip z =
      fderivWithin ℝ f closedStrip (z + (r, 0)) := by
  have h := ((hf _ (mapsTo_strip_longitudinalShift r hz)).hasFDerivWithinAt.comp z
    ((hasFDerivAt_id z).add_const (r, 0)).hasFDerivWithinAt
    (mapsTo_strip_longitudinalShift r)).fderivWithin (uniqueDiffOn_closedStrip z hz)
  exact h.trans (ContinuousLinearMap.comp_id _)

/-- Smooth inverse displacement coordinates inherit a uniform first-jet
bound on the derivatives of the actual shifted family. -/
theorem exists_stripRecovery_velocityJet_bound [ProperSpace (Z × A)] (χ : Point → Z) (u v : Point → A)
    (hχ : ContDiffOn ℝ ∞ χ closedStrip) (hu : ContDiffOn ℝ ∞ u closedStrip)
    (hv : ContDiffOn ℝ ∞ v closedStrip) {B₀ B₁ rate R : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hRate : 0 ≤ rate)
    (hBase : ∀ z ∈ closedStrip, ‖fderivWithin ℝ χ closedStrip z‖ ≤ B₀ ∧
      ‖fderivWithin ℝ u closedStrip z‖ ≤ B₀ ∧ ‖fderivWithin ℝ v closedStrip z‖ ≤ B₀)
    (hLong : ∀ z ∈ closedStrip, ‖stripLongitudinal v z‖ +
        ‖fderivWithin ℝ (stripLongitudinal v) closedStrip z‖ ≤ B₁ * Real.exp (-(rate * |z.1|)))
    (Q : Z × A → E) {K Dom : Set (Z × A)} (hCompact : IsCompact K)
    (hDom : IsOpen Dom) (hK : K ⊆ Dom) (hQ : ContDiffOn ℝ ∞ Q Dom)
    (hRange : ∀ r ∈ ball (0 : ℝ) R, ∀ z ∈ closedStrip, (χ z, v (z + (r, 0)) - u z) ∈ K) :
    let ζ := fun (r : ℝ) (z : Point) ↦ (χ z, v (z + (r, 0)) - u z)
    let Φ := fun p : ℝ × Point ↦ Q (ζ p.1 p.2)
    let vel := fun (r : ℝ) (z : Point) ↦ fderiv ℝ Q (ζ r z) (0, stripLongitudinal v (z + (r, 0)))
    ContDiffOn ℝ ∞ Φ (ball (0 : ℝ) R ×ˢ closedStrip) ∧
    ∃ C ≥ (0 : ℝ), ∀ r ∈ ball (0 : ℝ) R,
      ContDiffOn ℝ ∞ (vel r) closedStrip ∧
      (∀ z ∈ openStrip, HasDerivAt (fun a ↦ Φ (a, z)) (vel r z) r) ∧
      ∀ z ∈ closedStrip, ‖stripJet 0 (vel r) z‖ ≤ C * Real.exp (-(rate * |z.1|)) := by
  let ζ (r : ℝ) (z : Point) := (χ z, v (z + (r, 0)) - u z)
  let Dom' : Set (ℝ × Point) := ball (0 : ℝ) R ×ˢ closedStrip
  let L (r : ℝ) (z : Point) := fderiv ℝ Q (ζ r z)
  let W := stripLongitudinal v
  let V (r : ℝ) (z : Point) : Z × A := (0, W (z + (r, 0)))
  let vel (r : ℝ) (z : Point) := L r z (V r z)
  have hQ₁ : ContDiffOn ℝ ∞ (fderiv ℝ Q) Dom := hQ.fderiv_of_isOpen hDom (by simp)
  have hQ₂ : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ Q)) Dom := hQ₁.fderiv_of_isOpen hDom (by simp)
  obtain ⟨M₁, hM₁⟩ := hCompact.exists_bound_of_continuousOn (hQ₁.continuousOn.mono hK)
  let T := K ×ˢ closedBall (0 : Z × A) 1
  let eval := fun p : (Z × A) × (Z × A) ↦ fderiv ℝ (fderiv ℝ Q) p.1 p.2
  have hEval : ContinuousOn eval T :=
    (hQ₂.continuousOn.comp continuous_fst.continuousOn
      (fun p (hp : p ∈ T) ↦ hK hp.1)).clm_apply continuous_snd.continuousOn
  obtain ⟨N, hN⟩ := (hCompact.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hEval
  let M₂ := max 0 N
  have hM₂ (p : Z × A) (hp : p ∈ K) : ‖fderiv ℝ (fderiv ℝ Q) p‖ ≤ M₂ := by
    let D := fderiv ℝ (fderiv ℝ Q) p
    apply D.opNorm_le_bound' (le_max_left 0 N)
    intro a ha
    let a₀ := ‖a‖⁻¹ • a
    have ha₀ : ‖a₀‖ = 1 := by
      simp only [a₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)), inv_mul_cancel₀ ha]
    have hmem : (p, a₀) ∈ T := ⟨hp, by rw [mem_closedBall, dist_zero_right, ha₀]⟩
    have hBound : ‖D a₀‖ ≤ M₂ := (hN (p, a₀) hmem).trans (le_max_right _ _)
    have hscale : ‖a‖ • a₀ = a := by simp only [a₀, smul_smul, mul_inv_cancel₀ ha, one_smul]
    calc
      ‖D a‖ = ‖D (‖a‖ • a₀)‖ := congrArg (fun q : Z × A ↦ ‖D q‖) hscale.symm
      _ = ‖D a₀‖ * ‖a‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg a), mul_comm]
      _ ≤ M₂ * ‖a‖ := mul_le_mul_of_nonneg_right hBound (norm_nonneg _)
  let M := max 0 (max M₁ M₂)
  have hM : 0 ≤ M := le_max_left _ _
  have hWF : ContDiffOn ℝ ∞ W closedStrip := ((hv.fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply
    (contDiffOn_const (c := ds)))
  have hSh (r : ℝ) : ContDiff ℝ ∞ (fun z : Point ↦ z + (r, 0)) := contDiff_id.add contDiff_const
  have hShProd : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ p.2 + (p.1, 0)) :=
    contDiff_snd.add (contDiff_fst.prodMk contDiff_const)
  have hZ : ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦ ζ p.1 p.2) Dom' :=
    (hχ.comp contDiff_snd.contDiffOn (fun p (hp : p ∈ Dom') ↦ hp.2)).prodMk
      ((hv.comp hShProd.contDiffOn (fun p (hp : p ∈ Dom') ↦ mapsTo_strip_longitudinalShift p.1 hp.2)).sub
        (hu.comp contDiff_snd.contDiffOn (fun p (hp : p ∈ Dom') ↦ hp.2)))
  have hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × Point ↦ Q (ζ p.1 p.2)) Dom' :=
    hQ.comp hZ (fun p hp ↦ hK (hRange p.1 hp.1 p.2 hp.2))
  let eR := Real.exp (rate * R)
  let C := (M + M + M * (3 * B₀)) * (B₁ * eR)
  refine ⟨hΦ, C, by dsimp only [C, eR]; positivity, fun r hr ↦ ?_⟩
  have hZ₀ : ContDiffOn ℝ ∞ (ζ r) closedStrip :=
    hZ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨hr, hz⟩)
  have hL : ContDiffOn ℝ ∞ (L r) closedStrip := hQ₁.comp hZ₀ (fun z hz ↦ hK (hRange r hr z hz))
  have hV : ContDiffOn ℝ ∞ (V r) closedStrip := contDiffOn_const.prodMk
    (hWF.comp (hSh r).contDiffOn (mapsTo_strip_longitudinalShift r))
  have hvel : ContDiffOn ℝ ∞ (vel r) closedStrip := hL.clm_apply hV
  refine ⟨hvel, ?_, ?_⟩
  · intro z hz
    have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
    let q (a : ℝ) := z + (a, 0)
    have hqo : q r ∈ openStrip := by
      change (z + (r, 0)).2 ∈ Ioo 0 1
      rwa [Prod.snd_add, add_zero]
    have hq : HasDerivAt q ds r := by
      let D := ContinuousLinearMap.toSpanSingleton ℝ ds
      simpa [q, D, Prod.smul_mk] using (D.hasFDerivAt.const_add z : HasFDerivAt _ D r).hasDerivAt
    have hvDiff := (hv.contDiffAt (stripClosed_mem_nhds hqo)).differentiableAt (by simp)
    have hva : HasDerivAt (v ∘ q) (W (q r)) r := by
      change HasDerivAt (v ∘ q) (fderivWithin ℝ v closedStrip (q r) ds) r
      rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hqo)]
      exact hvDiff.hasFDerivAt.comp_hasDerivAt r hq
    have hza : HasDerivAt (fun a ↦ ζ a z) (V r z) r :=
      (hasDerivAt_const r (χ z)).prodMk (hva.sub_const (u z))
    have hd := (hQ.contDiffAt (hDom.mem_nhds (hK (hRange r hr z hc)))).differentiableAt (by simp)
    exact hd.hasFDerivAt.comp_hasDerivAt r hza
  · intro z hz
    let zr := z + (r, 0)
    have hzr : zr ∈ closedStrip := mapsTo_strip_longitudinalShift r hz
    have hζD : ‖fderivWithin ℝ (ζ r) closedStrip z‖ ≤ 3 * B₀ := by
      have hvs := hv.comp (hSh r).contDiffOn (mapsTo_strip_longitudinalShift r)
      have hprod := ((hχ.differentiableOn (by simp) z hz).hasFDerivWithinAt.prodMk
        (((hvs.differentiableOn (by simp) z hz).hasFDerivWithinAt).sub
          (hu.differentiableOn (by simp) z hz).hasFDerivWithinAt)).fderivWithin
        (uniqueDiffOn_closedStrip z hz)
      rw [show fderivWithin ℝ (ζ r) closedStrip z = _ from hprod,
        fderivWithin_comp_strip_longitudinalShift (hv.differentiableOn (by simp)) r hz,
        ContinuousLinearMap.opNorm_prod, Prod.norm_def]
      apply max_le
      · linarith [(hBase z hz).1]
      · exact (norm_sub_le _ _).trans (by linarith [(hBase zr hzr).2.2, (hBase z hz).2.1])
    have hL₀ : ‖L r z‖ ≤ M := (hM₁ _ (hRange r hr z hz)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    have hL₁ : ‖fderivWithin ℝ (L r) closedStrip z‖ ≤ M * (3 * B₀) := by
      have hU := hDom.mem_nhds (hK (hRange r hr z hz))
      have hfD := ((hQ₁.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
      have heQ := (hfD.comp_hasFDerivWithinAt z
        (hZ₀.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_closedStrip z hz)
      rw [show fderivWithin ℝ (L r) closedStrip z = _ from heQ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        ((hM₂ _ (hRange r hr z hz)).trans ((le_max_right _ _).trans (le_max_right _ _)))
        hζD (norm_nonneg _) hM)
    have hg : Real.exp (-(rate * |zr.1|)) ≤ eR * Real.exp (-(rate * |z.1|)) := by
      dsimp [zr, eR]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hrAbs : |r| ≤ R := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hr
        exact hr.le
      have htri : |z.1| ≤ |z.1 + r| + |r| := by
        simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (z.1 + r) (-r)
      linarith [mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl hrAbs)) hRate]
    let B := (B₁ * eR) * Real.exp (-(rate * |z.1|))
    have hB : ‖W zr‖ + ‖fderivWithin ℝ W closedStrip zr‖ ≤ B := (hLong zr hzr).trans
      ((mul_le_mul_of_nonneg_left hg hB₁).trans_eq (by dsimp only [B]; ring))
    have hV₀ : ‖V r z‖ ≤ B := by
      change ‖((0 : Z), W zr)‖ ≤ B
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans hB
    have hV₁ : ‖fderivWithin ℝ (V r) closedStrip z‖ ≤ B := by
      have hws := hWF.comp (hSh r).contDiffOn (mapsTo_strip_longitudinalShift r)
      have heW := ((hasFDerivWithinAt_const (0 : Z) z closedStrip).prodMk
        (hws.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_closedStrip z hz)
      rw [show fderivWithin ℝ (V r) closedStrip z = _ from heW,
        fderivWithin_comp_strip_longitudinalShift (hWF.differentiableOn (by simp)) r hz,
        ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans hB
    have hVal : ‖vel r z‖ ≤ M * B := ((L r z).le_opNorm _).trans
      (mul_le_mul hL₀ hV₀ (norm_nonneg _) hM)
    have hDer : ‖fderivWithin ℝ (vel r) closedStrip z‖ ≤ M * B + (M * (3 * B₀)) * B :=
      (norm_fderivWithin_closedStrip_clm_apply_le hz (hL.differentiableOn (by simp) z hz)
        (hV.differentiableOn (by simp) z hz)).trans (add_le_add
          (mul_le_mul hL₀ hV₁ (norm_nonneg _) hM)
          (mul_le_mul hL₁ hV₀ (norm_nonneg _) (mul_nonneg hM (by positivity))))
    simp only [stripJet, zero_mul, Real.exp_zero, one_smul]
    exact (norm_strip_unweightedJet_le (vel r) z).trans ((add_le_add hVal hDer).trans_eq (by
      dsimp only [C, B]
      ring))

end JainFirst.Native.StripAnalysis

