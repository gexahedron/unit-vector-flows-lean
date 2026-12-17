module

public import JainFirst.Pairwise.TrineSpatialSectionEndDefect
public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Pairwise.TrineSpatialSectionEndDefect

/-! The original normalized moving-strip gauge has only an exponentially
decaying zeroth-order defect. The exact limiting time coefficients enter
before subtraction; the original unnormalized potential need not decay. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Native.StripAnalysis JainFirst.Pairwise.TrineAmbient
open JainFirst.Native.Slice.Block (stripOpen_ae stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Inside" => Ioo (0 : ℝ) 1
local notation "tail" b => (ite (b = true) (atBot : Filter ℝ) atTop)
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- The product-rule value error decays once the actual frozen time
cancellation is used on each end and the exact raw coefficients approach
their full time profiles in the original rate. -/
theorem exists_originalGauge_defect_expBound
    (A J S : Point → Endo)
    (hA : ContDiffOn ℝ ∞ A closedStrip)
    (hJ : ContinuousOn J closedStrip) (hS : ContinuousOn S closedStrip)
    (E JEnd SEnd : Bool → ℝ → Endo) (hE : ∀ b, ContDiff ℝ 1 (E b))
    (hPlateau : ∀ b, ∀ᶠ s in tail b, ∀ t ∈ Width, A (s,t) = E b t)
    (hCancel : ∀ b, ∀ t ∈ Inside, ∀ x,
      JEnd b t (deriv (E b) t x) + SEnd b t (E b t x) = 0)
    {r : ℝ} (hr : 0 < r)
    (hRate : ∀ b, ∃ C ≥ (0 : ℝ), ∀ᶠ s in tail b, ∀ t ∈ Width,
      ‖J (s,t) - JEnd b t‖ + ‖S (s,t) - SEnd b t‖ ≤ C * Real.exp (-r * |s|)) :
    ∃ C ≥ (0 : ℝ), MemLp (stripFibreCRCorrection A J 0 S) ∞ ν ∧
      ∀ᵐ z ∂ν, ‖stripFibreCRCorrection A J 0 S z‖ ≤ C * Real.exp (-r * |z.1|) := by
  let D := fderivWithin ℝ A closedStrip
  let F (z : Point) := (S z).comp (A z) + D z (1,0) + (J z).comp (D z (0,1))
  have hA₁ : ContDiffOn ℝ 1 A closedStrip := hA.of_le (by simp)
  have hD : ContinuousOn D closedStrip :=
    hA₁.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl
  have hF : ContinuousOn F closedStrip :=
    ((hS.clm_comp hA.continuousOn).add (hD.clm_apply continuousOn_const)).add
      (hJ.clm_comp (hD.clm_apply continuousOn_const))
  have hTail (b : Bool) : ∃ M ≥ (0 : ℝ), ∀ᶠ s in tail b, ∀ t ∈ Inside,
      ‖F (s,t)‖ ≤ M * Real.exp (-r * |s|) := by
    let a (t : ℝ) := (E b t,deriv (E b) t)
    have ha : Continuous a := (hE b).continuous.prodMk ((hE b).continuous_deriv le_rfl)
    obtain ⟨U,hU⟩ := (isCompact_Icc : IsCompact Width).exists_bound_of_continuousOn ha.continuousOn
    let B := max U 0
    have hB : 0 ≤ B := le_max_right U 0
    have hBt (t : ℝ) (ht : t ∈ Width) : ‖E b t‖ ≤ B ∧ ‖deriv (E b) t‖ ≤ B := by
      have hh := (hU t ht).trans (le_max_left U 0)
      exact ⟨(norm_fst_le (a t)).trans hh,(norm_snd_le (a t)).trans hh⟩
    obtain ⟨C,hC,hRate'⟩ := hRate b
    refine ⟨2*C*B,by positivity,?_⟩
    filter_upwards [hRate',eventually_trineSpatial_plateauDeriv A E hE hPlateau b] with s hRateS hj t ht
    let q : Point := (s,t)
    have htw := Ioo_subset_Icc_self ht
    obtain ⟨hAv,hAd⟩ := hj t htw
    have hR : F q =
        (S q - SEnd b t).comp (E b t) + (J q - JEnd b t).comp (deriv (E b) t) := by
      apply ContinuousLinearMap.ext
      intro x
      change ((S q).comp (A q) + fderivWithin ℝ A closedStrip q (1,0) +
        (J q).comp (fderivWithin ℝ A closedStrip q (0,1))) x = _
      rw [hAv,hAd]
      change S q (E b t x) + fderiv ℝ (E b) t 0 x + J q (deriv (E b) t x) =
        ((S q - SEnd b t).comp (E b t) + (J q - JEnd b t).comp (deriv (E b) t)) x
      rw [map_zero, zero_apply,add_zero]
      simp only [add_apply,ContinuousLinearMap.comp_apply,sub_apply]
      have h0 := hCancel b t ht x
      symm
      calc
        _ = S q (E b t x) + J q (deriv (E b) t x) -
          (JEnd b t (deriv (E b) t x) + SEnd b t (E b t x)) := by abel
        _ = _ := by rw [h0,sub_zero]
    rw [hR]
    have hE₀ := hBt t htw
    have hE₁ := hRateS t htw
    have hS₁ : ‖S q - SEnd b t‖ ≤ C * Real.exp (-r * |s|) :=
      (le_add_of_nonneg_left (norm_nonneg (J q - JEnd b t))).trans hE₁
    have hJ₁ : ‖J q - JEnd b t‖ ≤ C * Real.exp (-r * |s|) :=
      (le_add_of_nonneg_right (norm_nonneg (S q - SEnd b t))).trans hE₁
    calc
      _ ≤ ‖S q - SEnd b t‖ * ‖E b t‖ + ‖J q - JEnd b t‖ * ‖deriv (E b) t‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ (C * Real.exp (-r * |s|))*B + (C * Real.exp (-r * |s|))*B :=
        add_le_add (mul_le_mul hS₁ hE₀.1 (norm_nonneg _) (by positivity))
          (mul_le_mul hJ₁ hE₀.2 (norm_nonneg _) (by positivity))
      _ = _ := by ring
  obtain ⟨C,hC,hBound⟩ := exists_trineSpatial_expBound_of_tails F hF hr hTail
  let R := stripFibreCRCorrection A J 0 S
  have hEq (z : Point) (hz : z ∈ openStrip) : R z = F z := by
    unfold R F D stripFibreCRCorrection
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    simp
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hR : ContinuousOn R openStrip :=
    (hF.mono fun _ hz ↦ Ioo_subset_Icc_self hz).congr hEq
  have hExp : ∀ᵐ z ∂ν, ‖R z‖ ≤ C * Real.exp (-r * |z.1|) := by
    filter_upwards [stripOpen_ae] with z hz
    rw [hEq z hz]
    exact hBound z hz
  refine ⟨C,hC,memLp_top_of_bound (hR.aestronglyMeasurable hOpen.measurableSet) C ?_,hExp⟩
  filter_upwards [hExp] with z hz
  exact hz.trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (abs_nonneg _))))

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.exists_originalGauge_defect_expBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.exists_originalGauge_defect_expBound
