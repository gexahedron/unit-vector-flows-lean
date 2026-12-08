module

public import JainFirst.Unconditional.TrineCollarSobolev.UnaryTarget
public import JainFirst.Unconditional.StageCollarSobolev.UnaryClosedCore

/-! Class-level readback for the actual corrected unary strip, in the
two already identified completed sources. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.UnaryStrip JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.Unconditional.TrineCoherentCorrections
  JainFirst.Unconditional.StageCollarSobolev

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "Fibre" => TrineArcFibre
local notation "Jets" => Fibre × Fibre × Fibre
local notation "Point" => ℝ × ℝ
local notation "S" => Floer.closedStrip
local notation "Planes" => JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)
  (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) (d : PolygonDomain 1)

local notation "Z" => C.regionalZero b ℓ h

/-- Under the exact completed source equivalence, the original correction
is the class of the transported physical displacement's actual weighted
value and both real directional first derivatives. -/
theorem trineOriginalUnaryCorrection_completedJet (hδ₀ : 0 < δ) :
    let data := originalUnarySobolevData d δ
    let e := unarySobolevSourceEquiv d hδ (Planes A b ℓ) 4
    ((e (Z).correction).val : ℂ → Jets) =ᵐ[data.measure]
      weightedJet data d (trineOriginalUnaryDisplacement C b ℓ h d) := by
  let data := originalUnarySobolevData d δ
  let e := unarySobolevSourceEquiv d hδ (Planes A b ℓ) 4
  let η := trineOriginalUnaryDisplacement C b ℓ h d
  let ξ : Point → Fibre := (Z).tube_data.tube.fullBoundedValue (Z).correction
  change ((e (Z).correction).val : ℂ → Jets) =ᵐ[data.measure] weightedJet data d η
  have hA := unaryAmbientJets_ae d hδ 4 (Z).correction.val
  have hΞ : ((Z).correction.val : Point → Jets) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ := (trine_retained_member_original_jet C hδ₀ b ℓ h).2.1
  have hRead := (unaryRealRead_measurePreserving d δ).quasiMeasurePreserving.ae_eq_comp hΞ
  have hr : ∀ᵐ q ∂data.measure, q ∈ openDisc :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hSmooth : ContDiffOn ℝ ∞ η d.surface :=
    trineOriginalUnaryDisplacement_smooth C b ℓ h d hδ₀
  have hpull : EqOn (η ∘ unaryFullStripChart d) ξ S :=
    trineOriginalUnaryDisplacement_pullback C b ℓ h d
  filter_upwards [hA,hRead,hr] with z h₁ h₂ hz
  obtain ⟨p,hp,rfl⟩ := (unaryFullStripChart_bijOn_open d).surjOn hz
  have hp₀ : p ∈ S := Ioo_subset_Icc_self hp
  have hco := unaryRealRead_unaryComplexWrite d hp
  rw [unaryComplexWrite,indicator_of_mem hp] at hco
  have hJet : stripJet δ (η ∘ unaryFullStripChart d) p = stripJet δ ξ p := by
    unfold stripJet
    rw [hpull hp₀,fderivWithin_congr hpull (hpull hp₀)]
  change ((unaryAmbientJets d hδ 4 (Z).correction.val :
    Lp Jets 4 data.measure) : ℂ → Jets) (unaryFullStripChart d p) =
    weightedJet data d η (unaryFullStripChart d p)
  change ((Z).correction.val : Point → Jets) (unaryRealRead d (unaryFullStripChart d p)) =
    stripJet δ ξ (unaryRealRead d (unaryFullStripChart d p)) at h₂
  rw [h₁,h₂,hco,unary_polygonJet_eq_original_stripJet d δ hSmooth hp₀,hJet]

/-- The exact unary reweighting gives uniform numerical bounds on the
norm of every original completed source state, in both directions. -/
theorem trineOriginalUnarySourceNorms (w : StripW1p δ (Planes A b ℓ) 4) :
    let e := unarySobolevSourceEquiv d hδ (Planes A b ℓ) 4
    Real.exp (-(2 * δ)) * ‖w‖ ≤ ‖e w‖ ∧ ‖e w‖ ≤ ‖w‖ := by
  let e := unarySobolevSourceEquiv d hδ (Planes A b ℓ) 4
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

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trineOriginalUnaryCorrection_completedJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trineOriginalUnaryCorrection_completedJet

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trineOriginalUnarySourceNorms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trineOriginalUnarySourceNorms
