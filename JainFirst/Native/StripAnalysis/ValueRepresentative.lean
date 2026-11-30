module

public import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives

/-!
# Continuous readers represent the actual completed value

A bounded continuous reader agreeing with smooth represented jets agrees almost
everywhere with the value slot of every completed jet, after removing the weight.
This identifies all completed states, rather than only the smooth generating core.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology BoundedContinuousFunction

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-- Agreement on represented smooth jets determines the actual value of every
element of the native completion. No positivity assumption on the weight is used. -/
theorem boundedValue_ae_unweight (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)
    (R : StripW1p δ planes 4 →L[ℝ] (Point →ᵇ E))
    (hR : ∀ (ξ : Point → E) (b : StripW1p δ planes 4),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ →
      ∀ z ∈ Floer.closedStrip, R b z = ξ z)
    (b : StripW1p δ planes 4) :
    (R b : Point → E) =ᵐ[μ] fun z ↦ Real.exp (-δ * |z.1|) • (b.val z).1 := by
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_representedInclusion (E := E) δ planes b)
  choose a ha using hv
  have heq : (fun n ↦ (a n).val.2) = v := funext ha
  have ha : Tendsto (fun n ↦ (a n).val.2) atTop (𝓝 b) := heq.symm ▸ ht
  have hv : Tendsto (fun n ↦ (a n).val.2.val) atTop (𝓝 b.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp ha
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hseq : ∀ n, ∀ᵐ z ∂μ,
      R (a (ns n)).val.2 z =
        Real.exp (-δ * |z.1|) • ((a (ns n)).val.2.val z).1 := by
    intro n
    filter_upwards [(a (ns n)).property.2,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzin
    rw [hR _ _ (a (ns n)).property.1 (a (ns n)).property.2 z (Ioo_subset_Icc_self hzin), hz]
    simp only [stripJet, Prod.smul_mk, smul_smul, ← Real.exp_add, neg_mul,
      neg_add_cancel, Real.exp_zero, one_smul]
  filter_upwards [hlim, ae_all_iff.mpr hseq] with z hz hseqz
  have hread : Tendsto (fun n ↦ R (a (ns n)).val.2 z) atTop (𝓝 (R b z)) :=
    (((BoundedContinuousFunction.evalCLM ℝ z).comp R).continuous.tendsto b).comp
      (ha.comp hns.tendsto_atTop)
  have hraw : Tendsto
      (fun n ↦ Real.exp (-δ * |z.1|) • ((a (ns n)).val.2.val z).1) atTop
      (𝓝 (Real.exp (-δ * |z.1|) • (b.val z).1)) :=
    tendsto_const_nhds.smul hz.fst_nhds
  exact tendsto_nhds_unique hread (hraw.congr' (Eventually.of_forall fun n ↦ (hseqz n).symm))

end JainFirst.Native.StripAnalysis
