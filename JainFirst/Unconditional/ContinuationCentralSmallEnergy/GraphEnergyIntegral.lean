module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphEnergyComparison
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.LocalReading
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Convert the pointwise graph energy comparison into the original
relative-ball small-energy metric, paying only a multiple of r squared. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false

theorem realPair_volume_ball (z : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball z r) = ENNReal.ofReal (4 * r ^ 2) := by
  rcases z with ⟨s,t⟩
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (ball (s,t) r) = _
  rw [← ball_prod_same, MeasureTheory.Measure.prod_prod, Real.volume_ball, Real.volume_ball,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]
  congr 1
  ring

theorem relative_graph_energy_integral_le {z : ℝ × ℝ} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) {D : Set (ℝ × ℝ)}
    (hsub : D ⊆ ball z r)
    {e g : ℝ × ℝ → ℝ} (he : IntegrableOn e D) (hg : IntegrableOn g D)
    (he0 : 0 ≤ᵐ[volume.restrict D] e)
    (hge : g ≤ᵐ[volume.restrict D] fun y ↦ K * (1 + e y)) :
    r ^ 2 + ∫ y in D, g y ≤ (1 + 4 * K) * (r ^ 2 + ∫ y in D, e y) := by
  have hvol : volume D ≤ ENNReal.ofReal (4 * r ^ 2) :=
    (measure_mono hsub).trans_eq (realPair_volume_ball z hr.le)
  have hf : volume D ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hD' : (volume.restrict D) univ < ∞ := by
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]
  have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) D := integrableOn_const hf
  have hbound : (∫ y in D, g y) ≤ ∫ y in D, K * (1 + e y) :=
    integral_mono_ae hg ((hc.add he).const_mul K) hge
  have hvolR : (volume D).toReal ≤ 4 * r ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * r ^ 2)] using h
  have heInt : 0 ≤ ∫ y in D, e y := integral_nonneg_of_ae he0
  rw [integral_const_mul, integral_add hc he, setIntegral_const, smul_eq_mul, mul_one] at hbound
  change (∫ y in D, g y) ≤ K * ((volume D).toReal + (∫ y in D, e y)) at hbound
  have hm := mul_le_mul_of_nonneg_left (add_le_add_left hvolR (∫ y in D, e y)) hK
  nlinarith [mul_nonneg hK heInt]

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.relative_graph_energy_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.relative_graph_energy_integral_le
