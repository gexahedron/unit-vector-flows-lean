module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeWeightedRecovery
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet

/-! The exact recovered weighted state is quantitatively small when the
ambient weighted displacement is small, not merely when its sup norm is. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Dominating the original coordinate first jet by the ambient displacement
first jet bounds the norm of the exact state in the original weighted space. -/
theorem norm_cobordismFixedBoundary_recoveredWeightedState_le
    {δ K : ℝ} (hK : 0 ≤ K) {planes : Bool → ℝ → Submodule ℝ E}
    (b : StripW1p δ planes 4) (v : Point → E) (d : Point → W)
    (hRaw : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ v)
    (hMem : MemLp (stripJet δ d) 4 μ)
    (hBound : ∀ z ∈ closedStrip, ‖v z‖ + ‖fderivWithin ℝ v closedStrip z‖ ≤
      K * (‖d z‖ + ‖fderivWithin ℝ d closedStrip z‖)) :
    ‖b‖ ≤ (3 * K) * ‖hMem.toLp (stripJet δ d)‖ := by
  let G := hMem.toLp (stripJet δ d)
  let H := (3 * K) • G
  have hc : 0 ≤ 3 * K := by positivity
  change ‖b.val‖ ≤ (3 * K) * ‖G‖
  calc
    ‖b.val‖ ≤ ‖H‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hRaw, openStrip_ae, hMem.coeFn_toLp, Lp.coeFn_smul (3 * K) G] with z hzb hz hzg hzH
      have hz' : z ∈ closedStrip := Ioo_subset_Icc_self hz
      have hv := hBound z hz'
      let V := fderivWithin ℝ v closedStrip z
      let D := fderivWithin ℝ d closedStrip z
      let X := ‖(d z, D (1,0), D (0,1))‖
      have hd : ‖d z‖ + ‖D‖ ≤ 3 * X := by
        have h₀ : ‖d z‖ ≤ X := norm_fst_le (d z, D (1,0), D (0,1))
        have h₁ : ‖D (1,0)‖ ≤ X :=
          (norm_fst_le (D (1,0), D (0,1))).trans (norm_snd_le (d z, D (1,0), D (0,1)))
        have h₂ : ‖D (0,1)‖ ≤ X :=
          (norm_snd_le (D (1,0), D (0,1))).trans (norm_snd_le (d z, D (1,0), D (0,1)))
        linarith [norm_plane_linearMap_le_directions D]
      have hV : ‖(v z, V (1,0), V (0,1))‖ ≤ ‖v z‖ + ‖V‖ := by
        simp only [Prod.norm_def, max_le_iff]
        refine ⟨le_add_of_nonneg_right (norm_nonneg _), ?_, ?_⟩
        · exact (V.le_opNorm ((1,0) : Point)).trans (by rw [Prod.norm_def]; norm_num)
        · exact (V.le_opNorm ((0,1) : Point)).trans (by rw [Prod.norm_def]; norm_num)
      have hJet : ‖(v z, V (1,0), V (0,1))‖ ≤ (3 * K) * X := by
        refine hV.trans (hv.trans ?_)
        calc
          _ ≤ K * (3 * X) := mul_le_mul_of_nonneg_left hd hK
          _ = _ := by ring
      rw [hzb, hzH]
      change ‖stripJet δ v z‖ ≤ ‖(3 * K) • G z‖
      have hzg' : G z = stripJet δ d z := hzg
      rw [hzg', stripJet, stripJet, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg hc, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (δ * |z.1|) * ((3 * K) * X) :=
          mul_le_mul_of_nonneg_left hJet (Real.exp_pos _).le
        _ = _ := by ring
    _ = _ := by rw [show H = (3 * K) • G from rfl, norm_smul, Real.norm_of_nonneg hc]

end JainFirst.Pairwise
