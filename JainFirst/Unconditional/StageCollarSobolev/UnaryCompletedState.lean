module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryClosedCore
import all JainFirst.Floer.UnaryStripPerturbations

/-! Literal completed source state in the original unary coordinates:
the weighted value, two actual real derivatives, and their physical norms. -/

@[expose] public noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip NativeInterface NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {δ : ℝ} (hδ : 0 ≤ δ) (d : PolygonDomain 1)
  (planes : Bool → ℝ → Submodule ℝ V)

local notation "Jets" => V × V × V
local notation "Point" => ℝ × ℝ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem unaryCompletedState_eq_weightedJet (w : StripW1p δ planes 4)
    (ξ : Point → V) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hΞ : (w.val : Point → Jets) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    let data := originalUnarySobolevData d δ
    let e := unarySobolevSourceEquiv d hδ planes 4
    ((e w).val : ℂ → Jets) =ᵐ[data.measure]
      weightedJet data d (ξ ∘ unaryStripCoordinate d) := by
  let data := originalUnarySobolevData d δ
  let e := unarySobolevSourceEquiv d hδ planes 4
  let η := ξ ∘ unaryStripCoordinate d
  change ((e w).val : ℂ → Jets) =ᵐ[data.measure] weightedJet data d η
  have hA := unaryAmbientJets_ae d hδ 4 w.val
  have hRead := (unaryRealRead_measurePreserving d δ).quasiMeasurePreserving.ae_eq_comp hΞ
  have hr : ∀ᵐ q ∂data.measure, q ∈ openDisc := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hSmooth : ContDiffOn ℝ ∞ η d.surface :=
    hξ.comp (fun _ hz ↦ (unaryStripCoordinate_contDiffAt d hz).contDiffWithinAt)
      (fun _ hz ↦ unaryStripCoordinate_mem d hz)
  have hpull : EqOn (η ∘ unaryFullStripChart d) ξ Floer.closedStrip := by
    intro q hq
    simp only [η,Function.comp_apply,unaryStripCoordinate_chart d hq]
  filter_upwards [hA,hRead,hr] with z h₁ h₂ hz
  obtain ⟨p,hp,rfl⟩ := (unaryFullStripChart_bijOn_open d).surjOn hz
  have hp₀ : p ∈ Floer.closedStrip := Ioo_subset_Icc_self hp
  have hco := unaryRealRead_unaryComplexWrite d hp
  rw [unaryComplexWrite,indicator_of_mem hp] at hco
  have hJet := unaryStripJet_eqOn δ hpull hp₀
  change ((unaryAmbientJets d hδ 4 w.val : Lp Jets 4 data.measure) : ℂ → Jets)
    (unaryFullStripChart d p) = weightedJet data d η (unaryFullStripChart d p)
  change (w.val : Point → Jets) (unaryRealRead d (unaryFullStripChart d p)) =
    stripJet δ ξ (unaryRealRead d (unaryFullStripChart d p)) at h₂
  rw [h₁,h₂,hco,unary_polygonJet_eq_original_stripJet d δ hSmooth hp₀,hJet]

theorem unaryCompletedSourceNormBounds (w : StripW1p δ planes 4) :
    let e := unarySobolevSourceEquiv d hδ planes 4
    Real.exp (-(2 * δ)) * ‖w‖ ≤ ‖e w‖ ∧ ‖e w‖ ≤ ‖w‖ := by
  let e := unarySobolevSourceEquiv d hδ planes 4
  let v := w.val
  let r := unaryWeightRatioLpEquiv hδ 4 v
  let γ := Real.exp (-(2 * δ))
  have hγ : 0 ≤ γ := (Real.exp_pos _).le
  have hArea : ‖e w‖ = ‖r‖ := by
    change ‖(unaryAreaLpIsometry d δ 4) r‖ = ‖r‖
    exact (unaryAreaLpIsometry d δ 4).norm_map r
  have hWeight := unaryWeightRatioLpEquiv_ae hδ 4 v
  have hUpper : ‖r‖ ≤ ‖v‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [hWeight] with z hz
    rw [hz, norm_smul, Real.norm_of_nonneg (unaryWeightRatio_pos δ z).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (unaryWeightRatio_bounds hδ z).2)
  have hLower : ‖γ • v‖ ≤ ‖r‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [Lp.coeFn_smul γ v,hWeight] with z hz hW
    rw [hz,hW]
    change ‖γ • v z‖ ≤ ‖unaryWeightRatio δ z • v z‖
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hγ,
      Real.norm_of_nonneg (unaryWeightRatio_pos δ z).le]
    exact mul_le_mul_of_nonneg_right (unaryWeightRatio_bounds hδ z).1 (norm_nonneg _))
  rw [norm_smul,Real.norm_of_nonneg hγ] at hLower
  change γ * ‖v‖ ≤ ‖e w‖ ∧ ‖e w‖ ≤ ‖v‖
  rw [hArea]
  exact ⟨hLower,hUpper⟩

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryCompletedState_eq_weightedJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryCompletedState_eq_weightedJet

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryCompletedSourceNormBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryCompletedSourceNormBounds
