module

public import JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames
public import JainFirst.Native.StripAnalysis.StripExteriorSpliceWeight
public import JainFirst.Native.StripAnalysis.StripNeckSpliceSymbol
public import JainFirst.Native.StripAnalysis.StripEdgeGauge
import all JainFirst.Native.BlockF2FibreFieldTransport

/-! The growing middle comparison and the two exact exterior
comparisons give the literal small symbol defect of the finite splice. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (E →L[ℝ] E)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Symbol" => Lp (Jet →L[ℝ] E) ∞ ν
local notation "Id" => (ContinuousLinearMap.id ℝ E)

private theorem bounded_centralFrame_inverse
    (B : Point → Endo) {z : Point} {U : Set Point} (hU : IsOpen U) (hz : z ∈ U)
    (hB : ContDiffOn ℝ ∞ B U) (hInv : ∀ q ∈ U, (B q).IsInvertible)
    (hSmall : ‖(B z).inverse-Id‖ ≤ 1/2)
    (hDeriv : ‖fderiv ℝ (fun q ↦ (B q).inverse) z‖ ≤ 1) :
    ‖(B z).inverse‖ ≤ 2 ∧ ‖B z‖ ≤ 2 ∧ ‖fderiv ℝ B z‖ ≤ 4 := by
  let C (z : Point) := (B z).inverse
  have hId : Id.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  have hIdinv : Id.inverse = Id := by
    exact ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ E)
  have hBase : ‖Id.inverse‖ ≤ 1 := hIdinv ▸ ContinuousLinearMap.norm_id_le
  have hSmall' : (1 : ℝ)*‖C z-Id‖ < 1 := by
    rw [one_mul]
    exact hSmall.trans_lt (by norm_num)
  have hN := hId.norm_inverse_le_of_mul_norm_sub_lt hBase hSmall'
  rw [one_mul] at hN
  have hD : 0 < 1-‖C z-Id‖ := by linarith only [hSmall]
  have hD' : 1/(1-‖C z-Id‖) ≤ 2 := (div_le_iff₀ hD).2 (by linarith only [hSmall])
  have hN' : ‖B z‖ ≤ 2 := by
    have hv : (C z).inverse = B z := (hInv z hz).inverse_inverse
    rw [← hv]
    exact hN.trans hD'
  have hCB : (fun q ↦ (C q).inverse) =ᶠ[𝓝 z] B :=
    (hU.mem_nhds hz).mono fun q hq ↦ (hInv q hq).inverse_inverse
  have hBc := ((hB z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hCc : DifferentiableAt ℝ C z := hBc.clm_inverse_of_completeSpace (hInv z hz)
  have hCi : (C z).IsInvertible := (hInv z hz).inverse
  have hNorm : ‖C z‖ ≤ 2 := calc
    _ = ‖(C z-Id)+Id‖ := by rw [sub_add_cancel]
    _ ≤ ‖C z-Id‖+‖Id‖ := norm_add_le _ _
    _ ≤ 2 := by linarith only [hSmall,ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)]
  refine ⟨hNorm,hN',?_⟩
  have hb := norm_fderiv_clm_inverse_le C z hCc hCi
  rw [hCB.fderiv_eq,(hInv z hz).inverse_inverse] at hb
  exact hb.trans (by
    calc
      _ ≤ (2 : ℝ)^2*1 := by gcongr
      _ = 4 := by norm_num)

/-- Uniform frame bounds from the genuinely computed centre inverse
and its complete first derivative on the growing central chart. -/
theorem eventually_spatialSpliceFrame_norms (eL eR : E ≃L[ℝ] E)
    (B : ℝ → Point → Endo)
    (hSmooth : ∀ᶠ R : ℝ in atTop, let U := spatialSpliceFramePatch R 1 ∩ openStrip
      ContDiffOn ℝ ∞ (B R) U ∧ ∀ z ∈ U, (B R z).IsInvertible)
    (hClose : ∀ᶠ R : ℝ in atTop, ∀ z ∈ spatialSpliceFramePatch R 1 ∩ openStrip,
      ‖(B R z).inverse-Id‖ ≤ 1/2 ∧ ‖fderiv ℝ (fun q ↦ (B R q).inverse) z‖ ≤ 1) :
    ∃ M₀ M₁ M₂ M₃ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      ∀ᶠ R : ℝ in atTop, ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
        ‖spatialSpliceToWholeFrame eL eR (B R) i z‖ ≤ M₀ ∧
        ‖fderiv ℝ (spatialSpliceToWholeFrame eL eR (B R) i) z‖ ≤ M₁ ∧
        ‖spatialSpliceFromWholeFrame eL eR (B R) i z‖ ≤ M₂ ∧
        ‖fderiv ℝ (spatialSpliceFromWholeFrame eL eR (B R) i) z‖ ≤ M₃ := by
  let L := max 2 (max ‖eL.symm.toContinuousLinearMap‖ ‖eR.symm.toContinuousLinearMap‖)
  let R := max 2 (max ‖eL.toContinuousLinearMap‖ ‖eR.toContinuousLinearMap‖)
  refine ⟨L,1,R,4,(by positivity),zero_le_one,(by positivity),(by norm_num),?_⟩
  filter_upwards [hSmooth,hClose] with ℓ hS hCloseℓ i z hz
  fin_cases i
  · change ‖eL.symm.toContinuousLinearMap‖ ≤ L ∧
      ‖fderiv ℝ (fun _ : Point ↦ eL.symm.toContinuousLinearMap) z‖ ≤ 1 ∧
      ‖eL.toContinuousLinearMap‖ ≤ R ∧
      ‖fderiv ℝ (fun _ : Point ↦ eL.toContinuousLinearMap) z‖ ≤ 4
    simp only [fderiv_const_apply,norm_zero]
    exact ⟨(le_max_left _ _).trans (le_max_right _ _),zero_le_one,
      (le_max_left _ _).trans (le_max_right _ _),by norm_num⟩
  · have hU : IsOpen (spatialSpliceFramePatch ℓ 1 ∩ openStrip) :=
      (isOpen_spatialSpliceFramePatch _ _).inter (isOpen_Ioo.preimage continuous_snd)
    obtain ⟨h₀,h₁,h₂⟩ := bounded_centralFrame_inverse (B ℓ) hU hz hS.1 hS.2 (hCloseℓ z hz).1 (hCloseℓ z hz).2
    exact ⟨h₀.trans (le_max_left _ _),(hCloseℓ z hz).2,h₁.trans (le_max_left _ _),h₂⟩
  · change ‖eR.symm.toContinuousLinearMap‖ ≤ L ∧
      ‖fderiv ℝ (fun _ : Point ↦ eR.symm.toContinuousLinearMap) z‖ ≤ 1 ∧
      ‖eR.toContinuousLinearMap‖ ≤ R ∧
      ‖fderiv ℝ (fun _ : Point ↦ eR.toContinuousLinearMap) z‖ ≤ 4
    simp only [fderiv_const_apply,norm_zero]
    exact ⟨(le_max_right _ _).trans (le_max_right _ _),zero_le_one,
      (le_max_right _ _).trans (le_max_right _ _),by norm_num⟩

/-- Small natural size in the common stationary frame gives a small
comparison at the exact chosen weight. -/
theorem neckSpliceSymbol_commutator_of_close
    (B : Point → Endo) (z : Point) (A A₀ : Jet →L[ℝ] E) (J J₀ K : Endo) (a : ℝ)
    (hA : ∀ j : Jet, A j = j.2.1 + J j.2.2 + K j.1 - a • j.1)
    (hA₀ : ∀ j : Jet, A₀ j = j.2.1 + J₀ j.2.2 - a • j.1)
    {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hJ : ‖J-J₀‖ ≤ ε) (hK : ‖K‖ ≤ ε)
    (hB : ‖B z-Id‖ ≤ ε) (hD : ‖fderiv ℝ B z‖ ≤ ε) :
    ‖A.comp (stripFibreJetField B z)-(B z).comp A₀‖ ≤ ε*(6+3*‖J₀‖) := by
  have hNormJ : ‖J‖ ≤ 1+‖J₀‖ := by
    calc
      _ = ‖(J-J₀)+J₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖J-J₀‖+‖J₀‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (hJ.trans hε₁) _
  have hNormB : ‖B z‖ ≤ 2 := by
    calc
      _ = ‖(B z-Id)+Id‖ := by rw [sub_add_cancel]
      _ ≤ ‖B z-Id‖+‖Id‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hB,hε₁,ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)]
  have hm := norm_neckSpliceSymbol_commutator_le B z A A₀ J J₀ K a hA hA₀
  refine hm.trans ?_
  calc
    _ ≤ ε*(1+(1+‖J₀‖))+ε*2+ε*2+(2*‖J₀‖)*ε := by gcongr
    _ = _ := by ring

private theorem eventually_exteriorSpliceWeight_small
    (δ : ℝ) (hδ : 0 ≤ δ) (e : Endo) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, R/16 ≤ |s| →
      s ≠ 0 ∧ (δ/(|s|^2))*‖e‖ ≤ ε := by
  let q := δ*‖e‖/ε
  have hq : 0 ≤ q := by dsimp [q]; positivity
  filter_upwards [eventually_ge_atTop (16*(q+1))] with R hR s hs
  have hqS : q+1 ≤ |s| := (by linarith only [hR] : q+1 ≤ R/16).trans hs
  have hOne : 1 ≤ |s| := by linarith only [hq,hqS]
  have hN : 0 < |s| := zero_lt_one.trans_le hOne
  refine ⟨abs_pos.mp hN,?_⟩
  have hPow : |s| ≤ |s|^2 := by
    rw [pow_two]
    have he := mul_le_mul_of_nonneg_right hOne hN.le
    rwa [one_mul] at he
  have hE : q*ε = δ*‖e‖ := div_mul_cancel₀ _ hε.ne'
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hN 2)).2
  rw [← hE,mul_comm ε]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (hqS.trans hPow)) hε.le

/-- Exact translated exterior coefficients and the genuine stationary
middle comparison yield the three small commutators against the literal
directional and stationary operators. -/
theorem eventually_spatialSplice_modelCommutators
    (δ : ℝ) (hδ : 0 ≤ δ) (eL eR : E ≃L[ℝ] E) (B : ℝ → Point → Endo)
    (A : ℝ → Symbol) (L R : Symbol) (J₀ : Endo)
    (hLeft : ∀ᶠ ℓ : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 0 →
      ∀ j : Jet, A ℓ z (eL.symm j.1,eL.symm j.2.1,eL.symm j.2.2) =
        eL.symm (L (z+(ℓ,0)) j))
    (hRight : ∀ᶠ ℓ : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 2 →
      ∀ j : Jet, A ℓ z (eR.symm j.1,eR.symm j.2.1,eR.symm j.2.2) =
        eR.symm (R (z+(-ℓ,0)) j))
    (hMiddle : ∀ ε > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 1 →
      ∃ J K : Endo, (∀ j : Jet, A ℓ z j = j.2.1+J j.2.2+K j.1) ∧
        ‖J-J₀‖ ≤ ε ∧ ‖K‖ ≤ ε ∧ ‖(B ℓ z).inverse-Id‖ ≤ ε ∧
        ‖fderiv ℝ (fun q ↦ (B ℓ q).inverse) z‖ ≤ ε) :
    let models := (![stripDirectionalSymbol L (-δ),stripSmoothWeightSpliceSymbol (constantStripJetSymbol J₀) δ,
      stripDirectionalSymbol R δ] : Fin 3 → Symbol)
    ∀ ε > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop, ∀ i : Fin 3, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ i →
      ‖(stripSmoothWeightSpliceSymbol (A ℓ) δ z).comp
        (stripFibreJetField (spatialSpliceToWholeFrame eL eR (B ℓ) i) z)-
       (spatialSpliceToWholeFrame eL eR (B ℓ) i z).comp (models i (z+((![ℓ,0,-ℓ] : Fin 3 → ℝ) i,0)))‖ ≤ ε := by
  dsimp only
  intro ε hε
  let C := 6+3*‖J₀‖
  have hC : 0 < C := by dsimp [C]; positivity
  let η := min 1 (ε/C)
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε hC)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηC : η*C ≤ ε := (le_div_iff₀ hC).1 (min_le_right _ _)
  let aL := eL.symm.toContinuousLinearMap
  let aR := eR.symm.toContinuousLinearMap
  filter_upwards [hLeft,hRight,hMiddle η hη,eventually_ge_atTop (1 : ℝ),
    eventually_exteriorSpliceWeight_small δ hδ aL hε,
    eventually_exteriorSpliceWeight_small δ hδ aR hε]
    with ℓ hL hR hM hℓ hOuterL hOuterR i
  let A' := stripSmoothWeightSpliceSymbol (A ℓ) δ
  have hA' := stripSmoothWeightSpliceSymbol_ae (A ℓ) δ
  fin_cases i
  · have he := (measurePreserving_nativeStripShift ℓ).quasiMeasurePreserving.tendsto_ae.eventually
      (stripDirectionalSymbol_ae L (-δ))
    filter_upwards [hA',hL,he] with z hA₀ hL₀ hL' hz
    have hzL : z.1 < -ℓ/16 := hz
    have hzn : z.1 < 0 := by linarith only [hℓ,hzL]
    have hLarge : ℓ/16 ≤ |z.1| := by
      rw [abs_of_neg hzn]
      linarith only [hzL]
    change ‖(A' z).comp (stripFibreJetField (fun _ : Point ↦ aL) z) -
      aL.comp (stripDirectionalSymbol L (-δ) (z+(ℓ,0)))‖ ≤ ε
    exact (norm_exteriorSpliceWeight_commutator_le z aL (A' z) (A ℓ z)
      (stripDirectionalSymbol L (-δ) (z+(ℓ,0))) (L (z+(ℓ,0))) hδ
      (hOuterL z.1 hLarge).1 (hL₀ hz) hA₀ (fun j ↦ by
        rw [ite_eq_right (not_le_of_gt hzn)]
        exact hL' j)).trans (hOuterL z.1 hLarge).2
  · filter_upwards [hA',hM,stripSmoothWeightSpliceSymbol_ae (constantStripJetSymbol J₀) δ,
      constantStripJetSymbol_ae J₀] with z hA₀ hM₀ hStat hStat₀ hz
    obtain ⟨J,K,hRead,hJ,hK,hB,hD⟩ := hM₀ hz
    let W (p : Point) := (B ℓ p).inverse
    change ‖(A' z).comp (stripFibreJetField W z)-
      (W z).comp (stripSmoothWeightSpliceSymbol (constantStripJetSymbol J₀) δ (z+(0,0)))‖ ≤ ε
    rw [show ((0,0) : Point) = 0 from rfl,add_zero]
    exact (neckSpliceSymbol_commutator_of_close W z (A' z)
      (stripSmoothWeightSpliceSymbol (constantStripJetSymbol J₀) δ z) J J₀ K (stripWeightLogDerivative δ z.1)
      (fun j ↦ (hA₀ j).trans (by rw [hRead j]))
      (fun j ↦ (hStat j).trans (by rw [hStat₀ j])) hη.le hη₁ hJ hK hB hD).trans hηC
  · have he := (measurePreserving_nativeStripShift (-ℓ)).quasiMeasurePreserving.tendsto_ae.eventually
      (stripDirectionalSymbol_ae R δ)
    filter_upwards [hA',hR,he] with z hA₀ hR₀ hR' hz
    have hzR : ℓ/16 < z.1 := hz
    have hzp : 0 < z.1 := by linarith only [hℓ,hzR]
    have hLarge : ℓ/16 ≤ |z.1| := hzR.le.trans_eq (abs_of_pos hzp).symm
    change ‖(A' z).comp (stripFibreJetField (fun _ : Point ↦ aR) z) -
      aR.comp (stripDirectionalSymbol R δ (z+(-ℓ,0)))‖ ≤ ε
    exact (norm_exteriorSpliceWeight_commutator_le z aR (A' z) (A ℓ z)
      (stripDirectionalSymbol R δ (z+(-ℓ,0))) (R (z+(-ℓ,0))) hδ
      (hOuterR z.1 hLarge).1 (hR₀ hz) hA₀ (fun j ↦ by
        rw [ite_eq_left hzp.le]
        exact hR' j)).trans (hOuterR z.1 hLarge).2

end JainFirst.Floer.V4
