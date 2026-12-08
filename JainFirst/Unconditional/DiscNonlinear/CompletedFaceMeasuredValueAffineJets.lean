module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredValueAffineBox
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckActualCore
public import TauCeti.Analysis.Sobolev.Strip.Jet

/-! Exact ordinary comparison-box jets are dominated by the actual
measured weighted disc jets on the same original physical box. -/

@[expose] public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.DiscNonlinear

open TrineFace DiscSpliceCutoff
open TauCeti.StripSobolev
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (closedStrip_mem_nhds)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the open comparison box the two ordinary jet directions are
exactly the true physical directions dilated by ρ. The growing end
factor and conformal source factor then dominate all three slots. -/
theorem norm_faceValueAffineJet_le_actual_core
    (side below : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {z : Point} (hz : z ∈ Floer.closedStrip) {ρ : ℝ} (hρ : 0 < ρ)
    (hFit : if below then ρ ≤ z.2 else z.2 + ρ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (ξ : Point → E)
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (hScale : ∀ w ∈ faceValueBoxOpen below z ρ, ρ ≤ faceSourceFactor side node ε w)
    {p : Point} (hp : p ∈ faceValueUnitBox) :
    ‖jet (ξ ∘ faceValueBoxAffine below z hρ) p‖ ≤
      ‖originalDiscNeckCoreJets side node ε δ ξ (faceValueBoxAffine below z hρ p)‖ := by
  let Φ := faceValueBoxAffine below z hρ
  let q := Φ p
  have hq : q ∈ faceValueBoxOpen below z ρ := by
    change p ∈ Φ ⁻¹' faceValueBoxOpen below z ρ
    rwa [faceValueBoxAffine_preimage_open below z hρ]
  have hqO : q ∈ Floer.openStrip :=
    (faceValueBox_physical_geometry below hz hρ hFit).2.2.1 hq
  have hqC : q ∈ Floer.closedStrip := Ioo_subset_Icc_self hqO
  have hN := closedStrip_mem_nhds hqO
  have hξD : DifferentiableAt ℝ ξ q :=
    ((hξ.differentiableOn (by simp)) q hqC).differentiableAt hN
  have hΦ : HasFDerivAt Φ (ρ • ContinuousLinearMap.id ℝ Point) p := by
    have hF : ⇑Φ = fun w ↦ ρ • w + faceValueBoxBase below z ρ :=
      funext (faceValueBoxAffine_apply below z hρ)
    rw [hF]
    exact ((hasFDerivAt_id p).const_smul ρ).add_const _
  have hD (v : Point) :
      fderiv ℝ (ξ ∘ Φ) p v = ρ • fderivWithin ℝ ξ Floer.closedStrip q v := by
    rw [(hξD.hasFDerivAt.comp p hΦ).fderiv]
    rw [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
      map_smul,fderivWithin_of_mem_nhds hN]
  let a := faceSourceFactor side node ε q
  let w := Real.exp (δ * |q.1|)
  have ha : 0 < a := faceSourceFactor_pos side node hε q
  have hw : (1:ℝ) ≤ w := Real.one_le_exp (mul_nonneg hδ (abs_nonneg _))
  have hρaw : ρ ≤ a*w :=
    (hScale q hq).trans (le_mul_of_one_le_right ha.le hw)
  have h₀ : ‖ξ q‖ ≤ ‖w • ξ q‖ := by
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hw)]
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hw (norm_nonneg (ξ q)))
  have hJ (v : Point) :
      ‖ρ • fderivWithin ℝ ξ Floer.closedStrip q v‖ ≤
        ‖(a*w) • fderivWithin ℝ ξ Floer.closedStrip q v‖ := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hρ.le,
      Real.norm_of_nonneg (mul_nonneg ha.le (zero_le_one.trans hw))]
    exact mul_le_mul_of_nonneg_right hρaw (norm_nonneg _)
  change ‖jet (ξ ∘ Φ) p‖ ≤ ‖originalDiscNeckCoreJets side node ε δ ξ q‖
  rw [jet_apply,hD (1,0),hD (0,1)]
  change ‖(ξ q,ρ • fderivWithin ℝ ξ Floer.closedStrip q (1,0),
    ρ • fderivWithin ℝ ξ Floer.closedStrip q (0,1))‖ ≤
    ‖(w • ξ q,(a*w) • fderivWithin ℝ ξ Floer.closedStrip q (1,0),
      (a*w) • fderivWithin ℝ ξ Floer.closedStrip q (0,1))‖
  simp only [Prod.norm_def]
  exact max_le_max h₀ (max_le_max (hJ (1,0)) (hJ (0,1)))

/-- info: 'JainFirst.Unconditional.DiscNonlinear.norm_faceValueAffineJet_le_actual_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_faceValueAffineJet_le_actual_core

end JainFirst.Unconditional.DiscNonlinear
