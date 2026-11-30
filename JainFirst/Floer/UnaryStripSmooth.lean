module

public import JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import all JainFirst.Floer.Disc
import all JainFirst.StableExtraction3Automorphisms
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Joint smoothness of the explicit unary end charts

The real Cayley coordinate of the normalized input mark varies smoothly with
the two angles. Adding it to the strip exponential preserves the closed upper
half-plane, so the chart is a smooth quotient even on the strip edges.
-/

public noncomputable section

open Complex Set TauCeti
open scoped ContDiff

namespace JainFirst.Floer.UnaryStrip

private theorem contDiffOn_complex_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {S : Set E} (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (hg₀ : ∀ p ∈ S, g p ≠ 0) : ContDiffOn ℝ ∞ (fun p ↦ f p / g p) S := by
  simpa only [div_eq_mul_inv, Pi.inv_apply] using! hf.mul (hg.inv hg₀)

private theorem contDiffOn_puncture {m n : ℕ}
    {d : (Fin m → ℝ) → PolygonDomain n} {U : Set (Fin m → ℝ)}
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (i : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun a ↦ (d a).puncture i) U := by
  have hi := (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) i).comp_contDiffOn hd
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp_contDiffOn
    ((ofRealCLM.contDiff.comp_contDiffOn hi).mul contDiffOn_const)

private theorem contDiffOn_fromDisc_normalizedInput {m : ℕ}
    {d : (Fin m → ℝ) → PolygonDomain 1} {U : Set (Fin m → ℝ)}
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    ContDiffOn ℝ ∞ (fun a ↦ fromDisc (normalizedInput (d a))) U := by
  have hn : ContDiffOn ℝ ∞ (fun a ↦ normalizedInput (d a)) U :=
    contDiffOn_complex_div (contDiffOn_puncture hd 1) (contDiffOn_puncture hd 0)
      (fun _ _ ↦ Complex.exp_ne_zero _)
  unfold fromDisc
  exact contDiffOn_complex_div (contDiffOn_const.mul (contDiffOn_const.add hn))
    (contDiffOn_const.sub hn)
    (fun a _ ↦ sub_ne_zero.mpr (normalizedInput_ne_one (d a)).symm)

private theorem contDiff_stripExp_shift (c : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ stripExp (p.1 + c) p.2) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ((p.1 + c : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_fst.add contDiff_const)
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
    ofRealCLM.contDiff.comp contDiff_snd
  exact ((Complex.contDiff_exp (𝕜 := ℝ)).comp
    (contDiff_const.mul (hs.add (ht.mul contDiff_const)))).neg

private theorem unaryEndChart_formula (d : PolygonDomain 1) (i : Fin 2) {p : ℝ × ℝ}
    (ht : p.2 ∈ Icc (0 : ℝ) 1) :
    let w := stripExp (p.1 + endOffset i) p.2
    let r := fromDisc (normalizedInput d)
    (unaryEndChart d i).toFun p = d.puncture 0 * ((w + r - I) / (w + r + I)) := by
  rw [unaryEndChart_apply, canonicalEndChart_apply]
  let w := stripExp (p.1 + endOffset i) p.2
  change d.puncture 0 * (translateDisc (fromDisc (normalizedInput d)).re).toFun
    ((w - I) / (w + I)) = _
  rw [translateDisc_cayley _ (stripExp_im_nonneg ht), fromDisc_normalizedInput_as_real]

/-- A smooth family of angle coordinates gives a jointly smooth family of the
constructed unary end charts, including the edges of each closed half-strip. -/
theorem unaryEndChart_contDiffOn {m : ℕ}
    {d : (Fin m → ℝ) → PolygonDomain 1} {U : Set (Fin m → ℝ)}
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (i : Fin 2) :
    ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦ (unaryEndChart (d p.1) i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  let S : Set ((Fin m → ℝ) × (ℝ × ℝ)) := U ×ˢ endHalfStrip (decide (i = 0))
  let v : (Fin m → ℝ) × (ℝ × ℝ) → ℂ := fun p ↦
    stripExp (p.2.1 + endOffset i) p.2.2 + fromDisc (normalizedInput (d p.1))
  have ha : ContDiffOn ℝ ∞ (fun p ↦ (d p.1).puncture 0) S :=
    (contDiffOn_puncture hd 0).comp contDiffOn_fst (fun _ hp ↦ hp.1)
  have hv : ContDiffOn ℝ ∞ v S :=
    ((contDiff_stripExp_shift (endOffset i)).comp contDiff_snd).contDiffOn.add
      ((contDiffOn_fromDisc_normalizedInput hd).comp contDiffOn_fst (fun _ hp ↦ hp.1))
  have hden : ∀ p ∈ S, v p + I ≠ 0 := by
    intro p hp
    apply add_I_ne_zero_of_im_nonneg
    change 0 ≤ (stripExp (p.2.1 + endOffset i) p.2.2 + fromDisc (normalizedInput (d p.1))).im
    rw [Complex.add_im, fromDisc_normalizedInput_im, add_zero]
    exact stripExp_im_nonneg hp.2.2
  refine (ha.mul (contDiffOn_complex_div (hv.sub (contDiffOn_const (c := I)))
    (hv.add contDiffOn_const) hden)).congr ?_
  intro p hp
  exact unaryEndChart_formula (d p.1) i hp.2.2

end JainFirst.Floer.UnaryStrip

