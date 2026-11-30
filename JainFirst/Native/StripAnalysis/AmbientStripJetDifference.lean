module

public import JainFirst.Native.StripAnalysis.AmbientWeightedTopology
import all JainFirst.Native.StripAnalysis.SmoothMembership

/-! Exact subtraction in the common physical weighted ambient topology. -/

public noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

/-- The fixed common reference cancels exactly in the actual two first
derivative slots and the value slot, with the same growing weight. -/
theorem exists_memLp_stripJet_sub (δ : ℝ) (p : ℝ≥0∞) {f g : Point → A}
    (hf : ContDiffOn ℝ 1 f closedStrip) (hg : ContDiffOn ℝ 1 g closedStrip)
    (hF : MemLp (stripJet δ f) p μ) (hG : MemLp (stripJet δ g) p μ) :
    ∃ h : MemLp (stripJet δ (f - g)) p μ,
      h.toLp (stripJet δ (f - g)) = hF.toLp (stripJet δ f) - hG.toLp (stripJet δ g) := by
  have hn : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hJ : stripJet δ (f - g) =ᵐ[μ] stripJet δ f - stripJet δ g := by
    filter_upwards [ae_restrict_mem hn.measurableSet] with z hz
    have hzC := Ioo_subset_Icc_self hz
    have hD := ((hf.differentiableOn one_ne_zero z hzC).hasFDerivWithinAt.sub
      (hg.differentiableOn one_ne_zero z hzC).hasFDerivWithinAt).fderivWithin
      (closedStrip_uniqueDiff z hzC)
    simp only [stripJet, hD, Pi.sub_apply, sub_apply, ← smul_sub, Prod.mk_sub_mk]
  have h := (hF.sub hG).ae_eq hJ.symm
  refine ⟨h, ?_⟩
  apply Lp.ext
  filter_upwards [h.coeFn_toLp, hJ, hF.coeFn_toLp, hG.coeFn_toLp,
    Lp.coeFn_sub (hF.toLp _) (hG.toLp _)] with z hz hsub hfz hgz hd
  rw [hz, hsub, hd]
  change stripJet δ f z - stripJet δ g z = (hF.toLp _) z - (hG.toLp _) z
  rw [hfz, hgz]

end JainFirst.Native.StripAnalysis
