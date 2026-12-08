module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphEnergyIntegral

/-! The same relative boundary ball carries an integrable graph density.
The two closed edges are null sets, so no artificial extension of the
graph or equation is needed outside the closed strip. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Topology
open scoped ENNReal

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Extraction.SmallEnergy Floer

set_option autoImplicit false

theorem graph_relative_energy_integrable {z : ℝ × ℝ} {r C : ℝ} (hr : 0 < r)
    {e g : ℝ × ℝ → ℝ}
    (he : IntegrableOn e (ball z r ∩ closedStrip))
    (hg : ContinuousOn g (ball z r ∩ openStrip))
    (hbound : ∀ q ∈ ball z r ∩ openStrip, 0 ≤ g q ∧ g q ≤ C * (1 + e q)) :
    IntegrableOn g (ball z r ∩ closedStrip) := by
  let S := ball z r ∩ closedStrip
  let T := ball z r ∩ openStrip
  have hS : MeasurableSet S := isOpen_ball.measurableSet.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  have hT : MeasurableSet T := isOpen_ball.measurableSet.inter (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hST : S ≤ᵐ[volume] T := by
    filter_upwards [closedStrip_ae_le_openStrip (S := S) inter_subset_right] with q hq hqS
    exact ⟨hqS.1,hq hqS⟩
  have hmeasure : volume.restrict S ≤ volume.restrict T := Measure.restrict_mono_ae hST
  have hm : AEStronglyMeasurable g (volume.restrict S) :=
    (hg.aestronglyMeasurable hT).mono_measure hmeasure
  have hfin : volume S ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((measure_mono inter_subset_left).trans_eq (realPair_volume_ball z hr.le))
  have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S := integrableOn_const hfin
  refine ((hc.add he).const_mul C).mono' hm ?_
  have hmem : ∀ᵐ q ∂volume.restrict S, q ∈ T := by
    exact ae_mono hmeasure (ae_restrict_mem hT)
  filter_upwards [hmem] with q hq
  rw [Real.norm_eq_abs, abs_of_nonneg (hbound q hq).1]
  exact (hbound q hq).2

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.graph_relative_energy_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.graph_relative_energy_integrable
