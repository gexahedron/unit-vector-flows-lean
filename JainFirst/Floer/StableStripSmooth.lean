module

public import JainFirst.Floer.StableStripEnds
import all JainFirst.Floer.StableStripEnds
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.UnaryStripSmooth
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Smooth dependence of the common cutoff and of the actual end charts. -/

open Complex Set TauCeti
open scoped BigOperators ContDiff

public noncomputable section

namespace JainFirst.Floer.StableStrip

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

variable {m n : ℕ} {d : (Fin m → ℝ) → PolygonDomain n} {U : Set (Fin m → ℝ)}

private theorem contDiffOn_angularGap
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (i : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun a ↦ angularGap (d a) i) U := by
  have hangle (j : Fin (n + 1)) : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle j) U :=
    (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) j).comp_contDiffOn hd
  by_cases hi : i.val = 0
  · simpa only [angularGap, previousAngle, ite_eq_left hi] using
      (hangle i).sub ((hangle (Fin.last n)).sub (contDiffOn_const (c := 2 * Real.pi)))
  · simpa only [angularGap, previousAngle, ite_eq_right hi] using
      (hangle i).sub (hangle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩)

private theorem contDiffOn_chordSq
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (i j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun a ↦ chordSq (d a) i j) U := by
  have hz := (contDiffOn_puncture hd i).sub (contDiffOn_puncture hd j)
  have hr := Complex.reCLM.contDiff.comp_contDiffOn hz
  have hi := Complex.imCLM.contDiff.comp_contDiffOn hz
  exact (hr.mul hr).add (hi.mul hi)

private theorem contDiffOn_cutoffWeight (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    ContDiffOn ℝ ∞ (fun a ↦ cutoffWeight (d a)) U := by
  have hangular : ContDiffOn ℝ ∞ (fun a ↦ ∑ i, (angularGap (d a) i)⁻¹) U := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    exact (contDiffOn_angularGap hd i).inv (fun a _ ↦ (angularGap_pos (d a) i).ne')
  have hchords : ContDiffOn ℝ ∞ (fun a ↦ ∑ i, ∑ j, (chordSq (d a) i j)⁻¹) U := by
    refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
    by_cases hij : i = j
    · subst j
      simpa only [chordSq, sub_self, normSq_zero, inv_zero] using
        (contDiffOn_const (c := (0 : ℝ)) : ContDiffOn ℝ ∞ (fun _ : Fin m → ℝ ↦ (0 : ℝ)) U)
    · refine (contDiffOn_chordSq hd i j).inv fun a _ ↦ ?_
      rw [chordSq, Complex.normSq_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((puncture_inj (d a)).ne hij)))
  exact ((contDiffOn_const (c := (1 : ℝ))).add hangular).add hchords

/-- The common length cutoff depends smoothly on the marked angles. -/
theorem stableEndCutoff_contDiffOn (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    ContDiffOn ℝ ∞ (fun a ↦ stableEndCutoff (d a)) U := by
  have hw := (contDiffOn_const (c := (16 : ℝ))).mul (contDiffOn_cutoffWeight hd)
  have hl := Real.contDiffOn_log.comp hw
    (fun a _ ↦ show 16 * cutoffWeight (d a) ≠ 0 from
      mul_ne_zero (by norm_num) (cutoffWeight_pos (d a)).ne')
  exact hl.div contDiffOn_const (fun _ _ ↦ Real.pi_ne_zero)

theorem stableEndRadius_contDiffOn (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    ContDiffOn ℝ ∞ (fun a ↦ stableEndRadius (d a)) U :=
  (Real.contDiff_exp.comp_contDiffOn
    ((contDiffOn_const (c := -Real.pi)).mul (stableEndCutoff_contDiffOn hd))).congr
    (fun a _ ↦ (exp_neg_stableEndCutoff (d a)).symm)

private theorem contDiff_rectifiedPair (out : Bool) : ContDiff ℝ ∞ (rectifiedPair out) := by
  cases out
  · exact contDiff_id
  · exact contDiff_fst.neg.prodMk ((contDiff_const (c := (1 : ℝ))).sub contDiff_snd)

/-- The actual charts are jointly smooth in the domain parameters and strip
coordinates throughout the closed strip. This includes both edges. -/
theorem stableEndChart_contDiffOn_closedStrip
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (i : Fin (n + 1)) :
    ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦ (stableEndChart (d p.1) i).toFun p.2)
      (U ×ˢ closedStrip) := by
  let S : Set ((Fin m → ℝ) × (ℝ × ℝ)) := U ×ˢ closedStrip
  let out : Bool := decide (i = 0)
  let q (p : (Fin m → ℝ) × (ℝ × ℝ)) := rectifiedPair out p.2
  let w (p : (Fin m → ℝ) × (ℝ × ℝ)) :=
    stripExp ((q p).1 + stableEndCutoff (d p.1)) (q p).2
  have hproj : MapsTo Prod.fst S U := fun _ hp ↦ hp.1
  have hpunc : ContDiffOn ℝ ∞ (fun p ↦ -(d p.1).puncture i) S :=
    ((contDiffOn_puncture hd i).comp contDiffOn_fst hproj).neg
  have hlen : ContDiffOn ℝ ∞ (fun p ↦ (stableEndCutoff (d p.1) : ℂ)) S :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((stableEndCutoff_contDiffOn hd).comp contDiffOn_fst hproj)
  have hpoint : ContDiffOn ℝ ∞ (fun p ↦ Complex.equivRealProdCLM.symm (q p)) S :=
    (Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_rectifiedPair out).comp contDiff_snd)).contDiffOn
  have hw : ContDiffOn ℝ ∞ w S := by
    refine (((Complex.contDiff_exp (𝕜 := ℝ)).comp_contDiffOn
      ((contDiffOn_const (c := -(Real.pi : ℂ))).mul (hpoint.add hlen))).neg).congr ?_
    intro p _
    exact congrArg (fun z ↦ -Complex.exp (-(Real.pi : ℂ) * z))
      (shifted_point (stableEndCutoff (d p.1)) (q p)).symm
  have hden : ∀ p ∈ S, w p + I ≠ 0 := by
    intro p hp
    exact add_I_ne_zero_of_im_nonneg (stripExp_im_nonneg (rectifiedPair_time out hp.2))
  refine (hpunc.mul (contDiffOn_complex_div (hw.sub (contDiffOn_const (c := I)))
    (hw.add contDiffOn_const) hden)).congr ?_
  intro p _
  rw [stableEndChart_apply]
  rfl

/-- Joint smoothness on the chosen half-strip of every marked end. -/
theorem stableEndChart_contDiffOn
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (i : Fin (n + 1)) :
    ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦ (stableEndChart (d p.1) i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) :=
  (stableEndChart_contDiffOn_closedStrip hd i).mono fun _ hp ↦ ⟨hp.1, hp.2.2⟩

end JainFirst.Floer.StableStrip
