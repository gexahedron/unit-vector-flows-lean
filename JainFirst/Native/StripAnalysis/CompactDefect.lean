module

public import JainFirst.Native.StripAnalysis.FibreCutoff
public import JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.StripAnalysis.FibreCutoff
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound

/-!
# Defects of compactly supported strip frame maps

The within derivative controls the coefficient up to both edges. On the
open strip this is the ordinary derivative in the exact completed product rule.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripOpen_ae stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

/-- Compact support yields a bounded product-rule coefficient with exponential
decay. The frame need only be smooth within the closed strip. -/
theorem memLp_and_expDecay_stripFibreCRCorrection_of_compactSupport
    (A J S S' : Point → Endomorphism) (hA : ContDiffOn ℝ 1 A Floer.closedStrip)
    (hAc : HasCompactSupport A) (hJ : ContinuousOn J Floer.closedStrip)
    (hS : ContinuousOn S Floer.closedStrip) (hS' : ContinuousOn S' Floer.closedStrip) :
    MemLp (stripFibreCRCorrection A J S S') ∞ μStrip ∧
      ∃ K ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᵐ z ∂μStrip,
        ‖stripFibreCRCorrection A J S S' z‖ ≤ K * Real.exp (-κ * |z.1|) := by
  let D := fderivWithin ℝ A Floer.closedStrip
  let C := fun z ↦ (S' z).comp (A z) - (A z).comp (S z) +
    D z (1, 0) + (J z).comp (D z (0, 1))
  have hd : ContinuousOn D Floer.closedStrip :=
    hA.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl
  have hd₁ : ContinuousOn (fun z ↦ D z (1, 0)) Floer.closedStrip := hd.clm_apply continuousOn_const
  have hd₂ : ContinuousOn (fun z ↦ D z (0, 1)) Floer.closedStrip := hd.clm_apply continuousOn_const
  have hC : ContinuousOn C Floer.closedStrip :=
    (((hS'.clm_comp hA.continuousOn).sub (hA.continuousOn.clm_comp hS)).add hd₁).add
      (hJ.clm_comp hd₂)
  have hsub : tsupport C ⊆ tsupport A := by
    apply closure_minimal _ isClosed_closure
    intro z hz
    by_contra hza
    have he : A =ᶠ[𝓝 z] (0 : Point → Endomorphism) := notMem_tsupport_iff_eventuallyEq.mp hza
    have hAz : A z = 0 := he.self_of_nhds
    have hDz : D z = 0 := by
      change fderivWithin ℝ A Floer.closedStrip z = 0
      rw [he.fderivWithin_eq_of_nhds, fderivWithin_zero, Pi.zero_apply]
    exact hz (by simp [C, hAz, hDz])
  have hCc : HasCompactSupport C := hAc.of_isClosed_subset isClosed_closure hsub
  have heq : C =ᵐ[μStrip] stripFibreCRCorrection A J S S' := by
    filter_upwards [stripOpen_ae] with z hz
    simp only [C, D, stripFibreCRCorrection, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
  refine ⟨MemLp.ae_eq heq (memLp_top_of_compactSupport_on_closedStrip C hC hCc), ?_⟩
  obtain ⟨M, hM, hbound⟩ := exists_bound_on_closedStrip_of_compactSupport C hC hCc
  obtain ⟨R, hR⟩ := hAc.exists_bound_of_continuousOn continuous_fst.continuousOn
  refine ⟨M * Real.exp R, by positivity, 1, one_pos, ?_⟩
  filter_upwards [stripOpen_ae, heq] with z hz he
  rw [← he]
  by_cases hs : z ∈ tsupport C
  · have hr : |z.1| ≤ R := by simpa only [Real.norm_eq_abs] using hR z (hsub hs)
    have hExp : 1 ≤ Real.exp R * Real.exp (-1 * |z.1|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc
      ‖C z‖ ≤ M := hbound z (Ioo_subset_Icc_self hz)
      _ ≤ M * (Real.exp R * Real.exp (-1 * |z.1|)) := by simpa using mul_le_mul_of_nonneg_left hExp hM
      _ = _ := (mul_assoc _ _ _).symm
  · rw [image_eq_zero_of_notMem_tsupport hs, norm_zero]
    positivity

end JainFirst.Native.StripAnalysis
