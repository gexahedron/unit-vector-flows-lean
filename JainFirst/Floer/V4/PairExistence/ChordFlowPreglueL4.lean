module

public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueResidual
public import JainFirst.Native.BlockG2NativeError
public import JainFirst.StripGluingCoefficients

/-! The actual coordinate neck residual is an element of the original
native growing-weight target. The pointwise derivative controls the
complete first jet, including the base transverse derivative. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The homogeneous chart equation as a function of a value and its two
actual first derivatives. -/
def chartPreglueJetMap (J : E → E →L[ℝ] E) (w : Jet) : E :=
  w.2.1 + J w.1 w.2.2

/-- The coefficient used in the neck estimate is the full differential of
the actual chart equation on its ordinary first jets. -/
theorem hasFDerivAt_chartPreglueJetMap (J : E → E →L[ℝ] E) {w : Jet}
    (hJ : DifferentiableAt ℝ J w.1) :
    HasFDerivAt (chartPreglueJetMap J)
      (StripGluing.quasilinearJetCoefficient (J w.1) (fderiv ℝ J w.1) 0 w.2.2) w := by
  let S := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let T := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let P := ContinuousLinearMap.fst ℝ E (E × E)
  have h₁ : HasFDerivAt (Prod.fst : Jet → E) P w := hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun x : Jet ↦ x.2.1) S w := S.hasFDerivAt
  have h₃ : HasFDerivAt (fun x : Jet ↦ x.2.2) T w := T.hasFDerivAt
  have h := h₂.add ((hJ.hasFDerivAt.comp w h₁).clm_apply h₃)
  have hCoeff : S + ((J w.1).comp T + ((fderiv ℝ J w.1).comp P).flip w.2.2) =
      StripGluing.quasilinearJetCoefficient (J w.1) (fderiv ℝ J w.1) 0 w.2.2 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [StripGluing.quasilinearJetCoefficient_apply]
    change v.2.1 + (J w.1 v.2.2 + fderiv ℝ J w.1 v.1 w.2.2) = _
    simp only [zero_apply,add_zero]
    abel
  rw [← hCoeff]
  exact h

/-- The fixed growing weight of the native target is used on the physical
cutoff window. The chart residual is extended by zero off that window. -/
def weightedChartPreglueResidual (J : E → E →L[ℝ] E) (η : Point → E) (δ : ℝ) : Point → E :=
  chordPreglueWindow.indicator fun z ↦ Real.exp (δ * |z.1|) •
    chartPreglueJetMap J (η z, fderiv ℝ η z (1,0), fderiv ℝ η z (0,1))

set_option maxHeartbeats 3300000 in
/-- The chart residual on the fixed neck has an actual representative in the
original native L4 target, with its exact growing weight and exponential bound. -/
theorem exists_weightedChartPreglueResidual_L4
    (J : E → E →L[ℝ] E) (η : Point → E) (δ : ℝ) (hδ : 0 ≤ δ)
    {U : Set E} (hJ : ContinuousOn J U) (hU : MapsTo η chordPreglueWindow U)
    (hη : ContDiffOn ℝ ∞ η chordPreglueBuffer)
    {B K κ R : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hbound : ∀ z ∈ chordPreglueWindow, ‖J (η z)‖ ≤ B)
    (hsize : ∀ z ∈ chordPreglueWindow, ‖η z‖ + ‖fderiv ℝ η z‖ ≤ K * Real.exp (-(κ*R))) :
    ∃ e : StripLp (E := E) 4, (e : Point → E) =ᵐ[μ] weightedChartPreglueResidual J η δ ∧
      ‖e‖ ≤ Real.exp δ * ((1+B)*K) * (2 : ℝ) ^ (1/4 : ℝ) * Real.exp (-(κ*R)) := by
  let wide : Set Point := Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1
  have hwide : IsOpen wide := isOpen_Ioo.prod isOpen_Ioo
  have hWide : wide ⊆ chordPreglueBuffer := fun _ h ↦ ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hWin : chordPreglueWindow ⊆ wide :=
    fun _ h ↦ ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,h.2⟩
  have hηW := (hη.mono (hWin.trans hWide)).continuousOn
  have hDeriv := ((hη.mono hWide).continuousOn_fderiv_of_isOpen hwide (by simp)).mono hWin
  have hc : ContinuousOn (fun z ↦ chartPreglueJetMap J (η z, fderiv ℝ η z (1,0), fderiv ℝ η z (0,1)))
      chordPreglueWindow := by
    unfold chartPreglueJetMap
    exact (hDeriv.clm_apply continuousOn_const).add
      ((hJ.comp hηW hU).clm_apply (hDeriv.clm_apply continuousOn_const))
  have hWeight : Continuous (fun z : Point ↦ Real.exp (δ * |z.1|)) := by fun_prop
  have hMeas : MeasurableSet chordPreglueWindow := measurableSet_Icc.prod measurableSet_Ioo
  have hf : AEStronglyMeasurable (weightedChartPreglueResidual J η δ) TauCeti.StripSobolev.stripMeasure := by
    apply (aestronglyMeasurable_indicator_iff hMeas).mpr
    exact (hWeight.continuousOn.smul hc).aestronglyMeasurable hMeas
  let D := Real.exp δ * ((1+B)*K) * Real.exp (-(κ*R))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hNorm (z : Point) (hz : z ∈ chordPreglueWindow) :
      ‖chartPreglueJetMap J (η z, fderiv ℝ η z (1,0), fderiv ℝ η z (0,1))‖ ≤
        ((1+B)*K) * Real.exp (-(κ*R)) := by
    let d := fderiv ℝ η z
    have h₁ : ‖d (1,0)‖ ≤ ‖d‖ := (d.le_opNorm _).trans_eq (by simp [Prod.norm_def])
    have h₂ : ‖d (0,1)‖ ≤ ‖d‖ := (d.le_opNorm _).trans_eq (by simp [Prod.norm_def])
    change ‖d (1,0) + J (η z) (d (0,1))‖ ≤ _
    have hA := ((J (η z)).le_opNorm _).trans
      (mul_le_mul (hbound z hz) h₂ (norm_nonneg _) hB)
    have hd := (le_add_of_nonneg_left (norm_nonneg _)).trans (hsize z hz)
    calc
      _ ≤ ‖d‖ + B * ‖d‖ := (norm_add_le _ _).trans (add_le_add h₁ hA)
      _ = (1+B) * ‖d‖ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)
  have hKne (z : Point) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      ‖weightedChartPreglueResidual J η δ z‖ ≤ D := by
    by_cases hn : z ∈ chordPreglueWindow
    · rw [weightedChartPreglueResidual,indicator_of_mem hn,norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hW : Real.exp (δ * |z.1|) ≤ Real.exp δ := Real.exp_le_exp.mpr
        (by nlinarith [mul_le_mul_of_nonneg_left (abs_le.mpr hz.1) hδ])
      exact (mul_le_mul hW (hNorm z hn) (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by dsimp [D]; ring)
    · rw [weightedChartPreglueResidual,indicator_of_notMem hn,norm_zero]
      exact hD
  have hSupp (z : Point) (_ : z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) (hz : 1 < |z.1|) :
      weightedChartPreglueResidual J η δ z = 0 := by
    apply indicator_of_notMem
    intro h
    exact hz.not_ge (abs_le.mpr h.1)
  have h := StripGluing.exists_stripLp_of_neck_bound hf hD hKne hSupp 4
  rw [Native.BlockG2.stripMeasure_eq_v2] at h
  obtain ⟨e,he,hn⟩ := h
  refine ⟨e,he,hn.trans_eq ?_⟩
  simp only [D,ENNReal.toReal_ofNat]
  ring

end JainFirst.Floer.V4
