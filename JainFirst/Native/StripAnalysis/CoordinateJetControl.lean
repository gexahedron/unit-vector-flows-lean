module

public import JainFirst.Analysis.CompactFiberFirstJet
public import JainFirst.Native.StripAnalysis.SmoothMembership
import all JainFirst.Native.StripAnalysis.SmoothMembership

/-! A uniform estimate in the same weighted raw jet norm under fibre-coordinate recovery. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Analysis JainFirst.Floer JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {A V Z : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [ProperSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local notation "Point" => (ℝ × ℝ)
local notation "μ" => volume.restrict openStrip

/-- The bound is uniform over every nearby ambient displacement with the
same actual compact background features. It compares both raw first-jet
directions, with the literal growing weight on both sides. -/
theorem exists_stripCoordinateJet_bound {U : Set Z} (hU : IsOpen U)
    {K : Set Z} (hK : IsCompact K) (hKU : K ⊆ U)
    {ρ : ℝ} (hr : 0 < ρ) {a : Point → Z}
    (ha : ContDiffOn ℝ ∞ a closedStrip) (hKa : MapsTo a closedStrip K)
    {M : ℝ} (hM : 0 ≤ M) (hDa : ∀ z ∈ closedStrip, ‖fderivWithin ℝ a closedStrip z‖ ≤ M)
    (Q : Z × A → V) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball 0 ρ))
    (h₀ : ∀ z ∈ closedStrip, Q (a z, 0) = 0) :
    ∃ C > (0 : ℝ), ∀ (e : Point → A), ContDiffOn ℝ ∞ e closedStrip →
      (∀ z ∈ closedStrip, ‖e z‖ ≤ ρ / 2) →
      let ξ : Point → V := fun z ↦ Q (a z, e z)
      ContDiffOn ℝ ∞ ξ closedStrip ∧
      ∀ (δ : ℝ) z, z ∈ closedStrip → ‖stripJet δ ξ z‖ ≤ C * ‖stripJet δ e z‖ := by
  obtain ⟨C, hC, hBound⟩ := exists_fiberDifference_firstJet_bound
    Q U hU hr hQ K hK hKU (r := ρ / 2) (A := M) (by positivity) (by linarith) hM
  refine ⟨2 * C, by positivity, fun e he hSmall ↦ ?_⟩
  let ξ (z : Point) := Q (a z, e z)
  let P (q : Z × A) := Q q - Q (q.1, 0)
  have hP : ContDiffOn ℝ ∞ P (U ×ˢ ball 0 ρ) := hQ.sub
    (hQ.comp (contDiffOn_fst.prodMk contDiffOn_const)
      (fun q hq ↦ ⟨hq.1, mem_ball_self hr⟩))
  have hDom : MapsTo (fun z : Point ↦ (a z, e z)) closedStrip (U ×ˢ ball 0 ρ) :=
    fun z hz ↦ ⟨hKU (hKa hz), mem_ball_zero_iff.2 ((hSmall z hz).trans_lt (by linarith))⟩
  have hEq : EqOn (fun z ↦ P (a z, e z)) ξ closedStrip :=
    fun z hz ↦ sub_eq_self.2 (h₀ z hz)
  refine ⟨hQ.comp (ha.prodMk he) hDom, fun δ z hz ↦ ?_⟩
  let da := fderivWithin ℝ a closedStrip z
  let de := fderivWithin ℝ e closedStrip z
  let j : A × A × A := (e z, de (1, 0), de (0, 1))
  have hv : ‖e z‖ ≤ ‖j‖ := norm_fst_le j
  have h₁ : ‖de (1, 0)‖ ≤ ‖j‖ := (norm_fst_le j.2).trans (norm_snd_le j)
  have h₂ : ‖de (0, 1)‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  have hp := ((hP.contDiffAt ((hU.prod isOpen_ball).mem_nhds (hDom hz))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasFDerivWithinAt z
      ((ha.differentiableOn (by simp) z hz).hasFDerivWithinAt.prodMk
        (he.differentiableOn (by simp) z hz).hasFDerivWithinAt)
  have hDP := hp.fderivWithin (closedStrip_uniqueDiff z hz)
  have hDξ : fderivWithin ℝ (fun w ↦ P (a w, e w)) closedStrip z =
      fderivWithin ℝ ξ closedStrip z := fderivWithin_congr' hEq hz
  have hDir (v : Point) (hvn : ‖v‖ ≤ 1) (hvj : ‖de v‖ ≤ ‖j‖) :
      ‖ξ z‖ + ‖fderivWithin ℝ ξ closedStrip z v‖ ≤ 2 * C * ‖j‖ := by
    have hda : ‖da v‖ ≤ M := (da.le_opNorm v).trans
      ((mul_le_mul (hDa z hz) hvn (norm_nonneg _) hM).trans_eq (mul_one M))
    have h := hBound (a z) (hKa hz) (e z) (hSmall z hz) (da v) (de v) hda
    have hD := DFunLike.congr_fun hDP v
    change fderivWithin ℝ (fun w ↦ P (a w, e w)) closedStrip z v =
      fderiv ℝ P (a z, e z) (da v, de v) at hD
    rw [hDξ] at hD
    rw [h₀ z hz, sub_zero, ← hD] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add hv hvj) hC.le).trans_eq (by ring))
  have hdir₁ := hDir (1, 0) (by simp [Prod.norm_def]) h₁
  have hdir₂ := hDir (0, 1) (by simp [Prod.norm_def]) h₂
  have hJet : ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0),
      fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤ 2 * C * ‖j‖ :=
    norm_prod_le_iff.2 ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hdir₁,
      norm_prod_le_iff.2 ⟨(le_add_of_nonneg_left (norm_nonneg _)).trans hdir₁,
        (le_add_of_nonneg_left (norm_nonneg _)).trans hdir₂⟩⟩
  simp only [stripJet, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (δ * |z.1|) * _ ≤ 2 * C * (Real.exp (δ * |z.1|) * ‖j‖)
  exact (mul_le_mul_of_nonneg_left hJet (Real.exp_pos _).le).trans_eq (by ring)

omit [ProperSpace A] [CompleteSpace V] in
/-- Exact membership in the original moving-plane completion, with its norm
bounded by the ambient weighted difference. -/
theorem exists_stripW1p_of_coordinateJet_bound
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (ξ : Point → V) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hplanes : ∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s)
    {e : Point → A} (he : MemLp (stripJet δ e) p μ)
    {C : ℝ}
    (hb : ∀ z ∈ closedStrip, ‖stripJet δ ξ z‖ ≤ C * ‖stripJet δ e z‖) :
    ∃ b : StripW1p δ planes p,
      (b.val : Point → V × V × V) =ᵐ[μ] stripJet δ ξ ∧
      ‖b‖ ≤ C * ‖he.toLp (stripJet δ e)‖ := by
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hmeas := (stripJet_continuousOn (hξ.of_le (by simp)) δ).mono
    (show openStrip ⊆ closedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hAE : ∀ᵐ z ∂μ, ‖stripJet δ ξ z‖ ≤ C * ‖stripJet δ e z‖ := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact hb z (Ioo_subset_Icc_self hz)
  have hmem : MemLp (stripJet δ ξ) p μ :=
    (he.norm.const_smul C).mono' (hmeas.aestronglyMeasurable hopen.measurableSet) hAE
  let b : StripW1p δ planes p := ⟨hmem.toLp _,
    mem_stripW1p_of_smooth δ planes p hp ξ hξ hplanes hmem⟩
  refine ⟨b, hmem.coeFn_toLp, ?_⟩
  change ‖hmem.toLp _‖ ≤ C * ‖he.toLp _‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hmem.coeFn_toLp, he.coeFn_toLp, hAE] with z h₁ h₂ h₃
  rwa [h₁, h₂]

end JainFirst.Native.StripAnalysis
