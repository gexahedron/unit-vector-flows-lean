module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredValueAffineBoxMeasure
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredValueAffineJets
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceValueScaleComparability
public import JainFirst.NativeInterface.PolygonRectangleMorrey

/-! A genuinely scale-uniform pointwise value estimate on the original
smooth core, using the fixed rectangle Morrey theorem only after the
exact physical affine change of variables. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.Unconditional.DiscNonlinear

open TrineFace DiscSpliceCutoff JainFirst.NativeInterface
open TauCeti.StripSobolev

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Point" => (ℝ × ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_enorm_le_measured_faceCoreJet :
    ∃ B : ℝ≥0, 0 < B ∧ ∀ (side : Bool) (node ε : ℝ) (_hε : 0 < ε)
      (δ : ℝ) (_hδ : 0 ≤ δ) (ξ : Point → E) (_hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
      (z : Point) (_hz : z ∈ Floer.closedStrip),
      ‖ξ z‖ₑ ≤ (B : ℝ≥0∞) * eLpNorm (originalDiscNeckCoreJets side node ε δ ξ)
        4 (faceConformalMeasure side node ε) := by
  obtain ⟨c,hc,_,hCmp⟩ := exists_faceSourceFactor_physical_box_comparison
  obtain ⟨A,hMorrey⟩ := exists_enorm_le_rectangle_eLpNorm_jet (V := E) (p := 4) (by norm_num)
  let C : ℝ := 3/(2*c)
  let κ : ℝ≥0∞ := ENNReal.ofReal (C^2)
  let B₀ : ℝ≥0∞ := κ ^ (1/(4:ℝ≥0∞)).toReal
  have hκ : 0 < κ := ENNReal.ofReal_pos.2 (by dsimp [C]; positivity)
  have hB₀ : B₀ ≠ (⊤ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_ne_zero hκ.ne' ENNReal.ofReal_ne_top
  let B : ℝ≥0 := A*B₀.toNNReal+1
  have hAB : (A : ℝ≥0∞)*B₀ ≤ (B : ℝ≥0∞) := by
    simp only [B,ENNReal.coe_add,ENNReal.coe_mul,ENNReal.coe_one,ENNReal.coe_toNNReal hB₀]
    exact le_self_add
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro side node ε hε δ hδ ξ hξ z hz
  let a := faceSourceFactor side node ε
  let ρ := c*a z
  obtain ⟨hρ,hρ₄,hNear⟩ := hCmp side node ε hε z
  obtain ⟨below,hFit⟩ := faceValueBox_choose_orientation (z:=z) (ρ:=ρ)
    (hρ₄.trans (by norm_num))
  let Φ := faceValueBoxAffine below z hρ
  let Ω := faceValueBoxOpen below z ρ
  let v := ξ ∘ Φ
  let μ₀ := (volume : Measure Point).restrict faceValueUnitBox
  let μa := faceConformalMeasure side node ε
  let g := originalDiscNeckCoreJets side node ε δ ξ
  let t := if below then (1:ℝ) else 0
  obtain ⟨hClosed,hMark,_,hBall⟩ := faceValueBox_physical_geometry below hz hρ hFit
  have ht : t ∈ Icc (0:ℝ) 1 := by cases below <;> simp [t]
  have hΦ : ContDiff ℝ 1 Φ := by
    rw [show ⇑Φ = fun w ↦ ρ • w + faceValueBoxBase below z ρ from
      funext (faceValueBoxAffine_apply below z hρ)]
    exact (contDiff_id.const_smul ρ).add contDiff_const
  have hClosedUnit : faceValueUnitBox ⊆ faceValueClosedUnitBox :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hV : ContDiffOn ℝ 1 v faceValueUnitBox :=
    hξ.comp hΦ.contDiffOn (fun _ hw ↦ hClosed (hClosedUnit hw))
  have hVc : ContinuousOn v faceValueClosedUnitBox :=
    hξ.continuousOn.comp hΦ.continuous.continuousOn hClosed
  have hUnit : IsOpen faceValueUnitBox := isOpen_Ioo.prod isOpen_Ioo
  have hJD (e : Point) :
      ContinuousOn (fun p ↦ fderiv ℝ v p e) faceValueUnitBox :=
    (hV.continuousOn_fderiv_of_isOpen hUnit le_rfl).clm_apply continuousOn_const
  have hJ : ContinuousOn (jet v) faceValueUnitBox := by
    rw [show jet v = (fun p ↦ (v p,fderiv ℝ v p (1,0),fderiv ℝ v p (0,1))) from
      funext (jet_apply v)]
    exact hV.continuousOn.prodMk ((hJD (1,0)).prodMk (hJD (0,1)))
  have hDom : μ₀.map Φ ≤ κ • μa :=
    faceValueBoxAffine_map_le_conformalMeasure side below node hε hz hρ hFit
      (fun w hw ↦ (hNear w (hBall hw)).2.2.2)
  have hJetCmp : ∀ᵐ p ∂μ₀, ‖jet v p‖ ≤ ‖(g ∘ Φ) p‖ := by
    filter_upwards [ae_restrict_mem hUnit.measurableSet] with p hp
    exact norm_faceValueAffineJet_le_actual_core side below node hε hz hρ hFit
      hδ ξ hξ (fun w hw ↦ (hNear w (hBall hw)).2.2.1) hp
  have hLp : eLpNorm (jet v) 4 μ₀ ≤ B₀ * eLpNorm g 4 μa := by
    calc
      eLpNorm (jet v) 4 μ₀ ≤ eLpNorm (g ∘ Φ) 4 μ₀ :=
        eLpNorm_mono_ae (hJ.aestronglyMeasurable hUnit.measurableSet) hJetCmp
      _ = eLpNorm g 4 (μ₀.map Φ) := Φ.measurableEmbedding.eLpNorm_map_measure.symm
      _ ≤ eLpNorm g 4 (κ • μa) := eLpNorm_mono_measure g hDom
      _ = B₀ * eLpNorm g 4 μa := by
        simpa only [B₀,smul_eq_mul] using
          (eLpNorm_smul_measure_of_ne_zero_of_ne_top (f := g) (μ := μa)
            (p := 4) (by norm_num) (by norm_num) κ)
  have hMor : ‖v (0,t)‖ₑ ≤ (A : ℝ≥0∞)*eLpNorm (jet v) 4 μ₀ := by
    simpa only [zero_sub,zero_add,faceValueUnitBox,faceValueClosedUnitBox,μ₀,ENNReal.coe_ofNat] using
      hMorrey 0 (f := v)
        (by simpa only [zero_sub,zero_add,faceValueUnitBox] using hV)
        (by simpa only [zero_sub,zero_add,faceValueClosedUnitBox] using hVc) t ht
  have hValue : v (0,t) = ξ z := congrArg ξ hMark
  calc
    ‖ξ z‖ₑ = ‖v (0,t)‖ₑ := by rw [hValue]
    _ ≤ A*eLpNorm (jet v) 4 μ₀ := hMor
    _ ≤ A*(B₀*eLpNorm g 4 μa) := mul_le_mul_right hLp _
    _ = (A*B₀)*eLpNorm g 4 μa := by rw [mul_assoc]
    _ ≤ (B : ℝ≥0∞)*eLpNorm g 4 μa := mul_le_mul_left hAB _

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_enorm_le_measured_faceCoreJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_enorm_le_measured_faceCoreJet

end JainFirst.Unconditional.DiscNonlinear
