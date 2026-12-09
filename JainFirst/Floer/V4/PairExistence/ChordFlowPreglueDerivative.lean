module

public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
public import JainFirst.Native.StripAnalysis.JetOperator
import all JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4

/-! The localized difference of the actual neck jet derivatives acts
on the original growing four-integrable jet completion. -/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Floer.V4

open NativeInterface.V2 Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Localizing the difference of the full pointwise chart-jet derivatives
gives an operator on the actual weighted L4 jet slots with the same bound. -/
theorem exists_chartPreglueDerivativeDefectL4 (δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ E)
    (J : E → E →L[ℝ] E) (η : Point → E) {U : Set E}
    (hU : IsOpen U) (hJ : ContDiffOn ℝ ∞ J U)
    (hη : ContDiffOn ℝ ∞ η chordPreglueBuffer) (hmap : MapsTo η chordPreglueWindow U)
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ z ∈ chordPreglueWindow,
      ‖fderiv ℝ (chartPreglueJetMap J) (η z, fderiv ℝ η z (1,0), fderiv ℝ η z (0,1)) -
        fderiv ℝ (chartPreglueJetMap J) (0,0,0)‖ ≤ K) :
    ∃ D : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4, ‖D‖ ≤ K ∧
      ∀ x, (D x : Point → E) =ᵐ[μ]
        chordPreglueWindow.indicator (fun z ↦
          (fderiv ℝ (chartPreglueJetMap J) (η z, fderiv ℝ η z (1,0), fderiv ℝ η z (0,1)) -
            fderiv ℝ (chartPreglueJetMap J) (0,0,0)) (x.val z)) := by
  let V : Set Jet := (Prod.fst : Jet → E) ⁻¹' U
  let j (z : Point) : Jet := (η z, fderiv ℝ η z (1,0), fderiv ℝ η z (0,1))
  let coeff (z : Point) := fderiv ℝ (chartPreglueJetMap J) (j z) -
    fderiv ℝ (chartPreglueJetMap J) (0,0,0)
  let cut := chordPreglueWindow.indicator coeff
  have hV : IsOpen V := hU.preimage continuous_fst
  have hJet : ContDiffOn ℝ ∞ (chartPreglueJetMap J) V := by
    have hs : ContDiff ℝ ∞ (fun z : Jet ↦ z.2.1) := contDiff_fst.comp contDiff_snd
    have ht : ContDiff ℝ ∞ (fun z : Jet ↦ z.2.2) := contDiff_snd.comp contDiff_snd
    have h₁ : ContDiffOn ℝ ∞ (fun z : Jet ↦ J z.1) V :=
      hJ.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz)
    exact hs.contDiffOn.add (h₁.clm_apply ht.contDiffOn)
  let wide : Set Point := Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1
  have hWide : wide ⊆ chordPreglueBuffer := fun _ h ↦ ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hWindow : chordPreglueWindow ⊆ wide :=
    fun _ h ↦ ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,h.2⟩
  have hη' := (hη.mono (hWindow.trans hWide)).continuousOn
  have hd := ((hη.mono hWide).continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) (by simp)).mono hWindow
  have hj : ContinuousOn j chordPreglueWindow :=
    hη'.prodMk ((hd.clm_apply continuousOn_const).prodMk (hd.clm_apply continuousOn_const))
  have hC : ContinuousOn coeff chordPreglueWindow :=
    (((hJet.continuousOn_fderiv_of_isOpen hV (by simp)).comp hj (fun _ hz ↦ hmap hz)).sub continuousOn_const)
  have hs : MeasurableSet chordPreglueWindow := measurableSet_Icc.prod measurableSet_Ioo
  have hMeas : AEStronglyMeasurable cut μ :=
    (aestronglyMeasurable_indicator_iff hs).mpr (hC.aestronglyMeasurable hs)
  have hb (z : Point) : ‖cut z‖ ≤ K := by
    by_cases hz : z ∈ chordPreglueWindow
    · rw [show cut z = coeff z from indicator_of_mem hz _]
      exact hBound z hz
    · rw [show cut z = 0 from indicator_of_notMem hz _,norm_zero]
      exact hK
  have hLp : MemLp cut ∞ μ := memLp_top_of_bound hMeas K (ae_of_all _ hb)
  let D := stripJetOperator δ planes 4 (hLp.toLp cut)
  have hOp (x : StripW1p δ planes 4) : (D x : Point → E) =ᵐ[μ] fun z ↦ cut z (x.val z) := by
    filter_upwards [stripJetOperator_ae δ planes 4 (hLp.toLp cut) x,hLp.coeFn_toLp] with z hD hz
    rw [hD,hz]
  refine ⟨D,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro x
    change ‖D x‖ ≤ K * ‖x.val‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul (f := D x) (g := x.val)
    filter_upwards [hOp x] with z hz
    rw [hz]
    exact ((cut z).le_opNorm (x.val z)).trans
      (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))
  intro x
  apply (hOp x).mono
  intro z hz
  rw [hz]
  by_cases h : z ∈ chordPreglueWindow
  · simp only [cut,indicator_of_mem h,coeff,j]
  · simp only [cut,indicator_of_notMem h,zero_apply]

end JainFirst.Floer.V4
