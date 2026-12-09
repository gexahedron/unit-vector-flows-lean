module

public import JainFirst.Floer.UnaryStripFullChart
public import JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.NativeInterface.V2.TriangleGauge
import all TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-! Every strip translation is a literal marked biholomorphism of the
two original unary domains. -/

public noncomputable section

open Complex Function Set TauCeti

namespace JainFirst.Floer.UnaryStrip

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private def lengthScale (r : ℝ) : ℝ := Real.exp (-Real.pi * r)

private theorem lengthScale_pos (r : ℝ) : 0 < lengthScale r := Real.exp_pos _

private def lengthShiftDisc (r : ℝ) : DiscAutomorphism :=
  scaleDisc (lengthScale r) (lengthScale_pos r)

private theorem lengthShiftDisc_fixes_marks (r : ℝ) (i : Fin 2) :
    (lengthShiftDisc r).toFun (canonicalDomain.puncture i) = canonicalDomain.puncture i := by
  fin_cases i
  · change (lengthShiftDisc r).toFun (canonicalDomain.puncture 0) = canonicalDomain.puncture 0
    rw [puncture_zero]
    exact scaleDisc_one _ _
  · change (lengthShiftDisc r).toFun (canonicalDomain.puncture 1) = canonicalDomain.puncture 1
    rw [puncture_one]
    have hc : cayley (0 : ℂ) = -1 := by simp [cayley, I_ne_zero]
    have h := scaleDisc_cayley_real (lengthScale r) (lengthScale_pos r) 0
    rw [mul_zero, ofReal_zero, hc] at h
    exact h

private theorem lengthShiftDisc_fullStrip (r : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (lengthShiftDisc r).toFun (fullStripChart p) = fullStripChart (p.1 + r, p.2) := by
  let w := stripExp p.1 p.2
  have hw : 0 ≤ w.im := stripExp_im_nonneg hp
  have hw₀ : toDisc w ≠ 1 := (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).2
  have hr : -Real.log (lengthScale r) / Real.pi = r := by
    rw [lengthScale, Real.log_exp, neg_mul, neg_neg, mul_comm Real.pi,
      mul_div_cancel_right₀ _ Real.pi_ne_zero]
  have ht := stripExp_translate (lengthScale_pos r) p.1 p.2
  rw [hr] at ht
  change (scaleDisc (lengthScale r) (lengthScale_pos r)).toFun (toDisc w) =
    toDisc (stripExp (p.1 + r) p.2)
  rw [scaleDisc_eq_cayley _ _ hw₀]
  rw [show I * (1 + toDisc w) / (1 - toDisc w) = w from
    I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hw), ht]
  rfl

/-- Conversely, each actual common shift between finite unary strips is
induced by a marked automorphism of the two original discs. -/
theorem exists_unaryFullStripChart_shift (d e : PolygonDomain 1) (r : ℝ) :
    ∃ f : DiscAutomorphism, (∀ i, f.toFun (d.puncture i) = e.puncture i) ∧
      ∀ p ∈ closedStrip, f.toFun (unaryFullStripChart d p) =
        unaryFullStripChart e (p.1 + r, p.2) := by
  let f := ((normalizeUnaryDomain d).symm.trans (lengthShiftDisc r)).trans
    (normalizeUnaryDomain e)
  refine ⟨f, ?_, ?_⟩
  · intro i
    change (normalizeUnaryDomain e).toFun
      ((lengthShiftDisc r).toFun ((normalizeUnaryDomain d).invFun (d.puncture i))) = _
    rw [(normalizeUnaryDomain d).inv_puncture (normalizeUnaryDomain_puncture d),
      lengthShiftDisc_fixes_marks, normalizeUnaryDomain_puncture]
  · intro p hp
    change (normalizeUnaryDomain e).toFun ((lengthShiftDisc r).toFun
      ((normalizeUnaryDomain d).invFun ((normalizeUnaryDomain d).toFun (fullStripChart p)))) = _
    rw [(normalizeUnaryDomain d).inverse.1 ((fullStripChart_bijOn.mapsTo hp).1),
      lengthShiftDisc_fullStrip r hp]
    rfl

end JainFirst.Floer.UnaryStrip
