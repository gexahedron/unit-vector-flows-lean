module

public import JainFirst.Analysis.SpatialCoefficientFirstJet
public import JainFirst.Analysis.RegionalReadoutJets
public import JainFirst.Native.StripAnalysis.CRCoefficientCore
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The full spatial first jet as an essentially bounded coefficient

UNCOMPILED RESEARCH CANDIDATE.

A bounded background, the strict margin of the original coordinate state,
and a bound on its actual first derivative give an L-infinity coefficient
for all four terms. The principal derivative acting on the transverse
state derivative is part of the zeroth-order field. The original state,
radius and background are unchanged.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Analysis

open JainFirst.Floer
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {Z E : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The original four-term expression has an essentially bounded linear
coefficient on the raw value and two derivative slots. Every quantitative
input concerns the same supplied background and coordinate state. -/
theorem exists_spatialCoefficientFirstJet_lp
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (radius : ℝ) (hbackground : closure (range background) ⊆ U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : E) radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : E) radius))
    (ξ : Point →ᵇ E) (hξ : ContDiffOn ℝ ∞ (fun z ↦ ξ z) Floer.closedStrip)
    (hmargin : ‖ξ‖ < radius) (B : ℝ) (hB : 0 ≤ B)
    (hderiv : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun q ↦ ξ q) Floer.closedStrip z‖ ≤ B) :
    ∃ A : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
      ∀ᵐ z ∂ν, ∀ j : E × E × E,
        A z j = spatialCoefficientFirstJet G F (background z) (ξ z)
          (fderivWithin ℝ (fun q ↦ ξ q) Floer.closedStrip z (0, 1)) j := by
  let Ω := U ×ˢ ball (0 : E) radius
  let Q := closure (range background) ×ˢ closedBall (0 : E) ‖ξ‖
  let q (z : Point) := (background z, ξ z)
  let tx (z : Point) := fderivWithin ℝ (fun w ↦ ξ w) Floer.closedStrip z (0, 1)
  let J (z : Point) := G (q z)
  let S (z : Point) : E →L[ℝ] E :=
    (ContinuousLinearMap.apply ℝ E (tx z)).comp
        ((fderiv ℝ G (q z)).comp (ContinuousLinearMap.inr ℝ Z E)) +
      (fderiv ℝ F (q z)).comp (ContinuousLinearMap.inr ℝ Z E)
  have hΩ : IsOpen Ω := hU.prod isOpen_ball
  have hQ : IsCompact Q :=
    background.isBounded_range.isCompact_closure.prod (isCompact_closedBall _ _)
  have hQΩ : Q ⊆ Ω := prod_mono hbackground (closedBall_subset_ball hmargin)
  have hqQ (z : Point) : q z ∈ Q := by
    refine ⟨subset_closure (mem_range_self z), ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact BoundedContinuousFunction.norm_coe_le_norm ξ z
  have hqΩ (z : Point) : q z ∈ Ω := hQΩ (hqQ z)
  have hq : Continuous q := background.continuous.prodMk ξ.continuous
  have hGD := hG.fderiv_of_isOpen (m := ∞) hΩ (by simp)
  have hFD := hF.fderiv_of_isOpen (m := ∞) hΩ (by simp)
  obtain ⟨BJ, hBJ⟩ := hQ.exists_bound_of_continuousOn (hG.continuousOn.mono hQΩ)
  obtain ⟨BG, hBG⟩ := hQ.exists_bound_of_continuousOn (hGD.continuousOn.mono hQΩ)
  obtain ⟨BF, hBF⟩ := hQ.exists_bound_of_continuousOn (hFD.continuousOn.mono hQΩ)
  have hJ : ContinuousOn J Floer.openStrip :=
    hG.continuousOn.comp hq.continuousOn (fun z _ ↦ hqΩ z)
  have hDG : ContinuousOn (fun z ↦ fderiv ℝ G (q z)) Floer.openStrip :=
    hGD.continuousOn.comp hq.continuousOn (fun z _ ↦ hqΩ z)
  have hDF : ContinuousOn (fun z ↦ fderiv ℝ F (q z)) Floer.openStrip :=
    hFD.continuousOn.comp hq.continuousOn (fun z _ ↦ hqΩ z)
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hξOpen : ContDiffOn ℝ ∞ (fun z ↦ ξ z) Floer.openStrip :=
    hξ.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have htx : ContinuousOn tx Floer.openStrip := by
    have hd := (hξOpen.fderiv_of_isOpen (m := ∞) hOpen (by simp)).continuousOn
    refine (hd.clm_apply (continuousOn_const (c := ((0, 1) : Point)))).congr ?_
    intro z hz
    change fderivWithin ℝ (fun w ↦ ξ w) Floer.closedStrip z (0, 1) =
      fderiv ℝ (fun w ↦ ξ w) z (0, 1)
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
  have hEval : ContinuousOn (fun z ↦ ContinuousLinearMap.apply ℝ E (tx z))
      Floer.openStrip := (ContinuousLinearMap.apply ℝ E).continuous.comp_continuousOn htx
  have hS : ContinuousOn S Floer.openStrip :=
    (hEval.clm_comp (hDG.clm_comp continuousOn_const)).add
      (hDF.clm_comp continuousOn_const)
  have hJBound (z : Point) (_hz : z ∈ Floer.openStrip) : ‖J z‖ ≤ max 0 BJ :=
    (hBJ _ (hqQ z)).trans (le_max_right _ _)
  have htxBound (z : Point) (hz : z ∈ Floer.openStrip) : ‖tx z‖ ≤ B := by
    have ht := (fderivWithin ℝ (fun w ↦ ξ w) Floer.closedStrip z).le_opNorm
      ((0, 1) : Point)
    have ht' : ‖tx z‖ ≤ ‖fderivWithin ℝ (fun w ↦ ξ w) Floer.closedStrip z‖ := by
      simpa only [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one]
        using ht
    exact ht'.trans (hderiv z (Ioo_subset_Icc_self hz))
  have hSBound (z : Point) (hz : z ∈ Floer.openStrip) :
      ‖S z‖ ≤ max 0 BG * B + max 0 BF := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hg : ‖fderiv ℝ G (q z) (0, v)‖ ≤ max 0 BG * ‖v‖ := by
      have h := (fderiv ℝ G (q z)).le_opNorm ((0 : Z), v)
      have h' := h.trans (mul_le_mul_of_nonneg_right
        ((hBG _ (hqQ z)).trans (le_max_right 0 BG)) (norm_nonneg _))
      simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)] using h'
    have hf : ‖fderiv ℝ F (q z) (0, v)‖ ≤ max 0 BF * ‖v‖ := by
      have h := (fderiv ℝ F (q z)).le_opNorm ((0 : Z), v)
      have h' := h.trans (mul_le_mul_of_nonneg_right
        ((hBF _ (hqQ z)).trans (le_max_right 0 BF)) (norm_nonneg _))
      simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)] using h'
    change ‖fderiv ℝ G (q z) (0, v) (tx z) + fderiv ℝ F (q z) (0, v)‖ ≤ _
    calc
      _ ≤ ‖fderiv ℝ G (q z) (0, v) (tx z)‖ + ‖fderiv ℝ F (q z) (0, v)‖ :=
        norm_add_le _ _
      _ ≤ (max 0 BG * ‖v‖) * B + max 0 BF * ‖v‖ :=
        add_le_add (((fderiv ℝ G (q z) (0, v)).le_opNorm _).trans
          (mul_le_mul hg (htxBound z hz) (norm_nonneg _) (by positivity))) hf
      _ = (max 0 BG * B + max 0 BF) * ‖v‖ := by ring
  obtain ⟨A, hA⟩ := exists_stripCRJetCoefficient_lp J S hJ hS hJBound hSBound
  refine ⟨A, ?_⟩
  filter_upwards [hA, ae_restrict_mem hOpen.measurableSet] with z hz hzOpen j
  have hFibre : fderiv ℝ (fun y ↦ F (background z, y)) (ξ z) =
      (fderiv ℝ F (q z)).comp (ContinuousLinearMap.inr ℝ Z E) := by
    have hd := ((hF.differentiableOn (by simp) _ (hqΩ z)).differentiableAt
      (hΩ.mem_nhds (hqΩ z))).hasFDerivAt
    have hArg : HasFDerivAt (fun y : E ↦ (background z, y))
        (ContinuousLinearMap.inr ℝ Z E) (ξ z) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact (hd.comp (ξ z) (f := fun y : E ↦ (background z, y)) hArg).fderiv
  rw [hz j]
  dsimp only [spatialCoefficientFirstJet]
  rw [hFibre]
  change j.2.1 + G (q z) j.2.2 +
      (fderiv ℝ G (q z) (0, j.1) (tx z) + fderiv ℝ F (q z) (0, j.1)) =
    j.2.1 + G (q z) j.2.2 + fderiv ℝ G (q z) (0, j.1) (tx z) +
      fderiv ℝ F (q z) (0, j.1)
  abel

end JainFirst.Analysis
