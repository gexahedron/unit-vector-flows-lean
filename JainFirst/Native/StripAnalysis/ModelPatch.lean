module

public import JainFirst.Native.StripAnalysis.TransverseModel
public import JainFirst.Native.StripAnalysis.FibreCutoff
public import JainFirst.Native.StripAnalysis.DefectBounds
import all JainFirst.Native.BlockF2ClosedCore
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Localized exact transverse-model patches

The frame and inverse are cut off together. Uniform value bounds, first-jet
decay, and a localized scalar derivative yield the explicit compact defects.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripOpen_ae)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
/-- Bounded localized frame fields with exact principal matching and decaying
derivatives give a corner patch with the two explicit compact defects. -/
theorem exists_stripTransverseModelPatch_of_frame
    (c : StripTransverseModel V) (P : PlaneField) (J S : Point → Endomorphism)
    (hJ : ContinuousOn J Floer.openStrip) (hS : ContinuousOn S Floer.openStrip)
    (A : StripFibreMap P c.planes) (B : StripFibreMap c.planes P)
    (hA : ∀ᵐ z ∂μStrip, ∀ v, c.principal z (A.toFun z v) = A.toFun z (J z v))
    (hB : ∀ᵐ z ∂μStrip, ∀ v, J z (B.toFun z v) = B.toFun z (c.principal z v))
    {B₀ L C κ : ℝ} (hB₀ : 0 ≤ B₀) (hL : 0 ≤ L) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hbound : ∀ᵐ z ∂μStrip, ‖A.toFun z‖ ≤ B₀ ∧ ‖B.toFun z‖ ≤ B₀ ∧
      ‖J z‖ ≤ L ∧ ‖c.principal z‖ ≤ L)
    (hdecay : ∀ᵐ z ∂μStrip, ‖S z‖ + ‖fderiv ℝ A.toFun z‖ + ‖fderiv ℝ B.toFun z‖ ≤
      C * Real.exp (-κ * |z.1|)) :
    ∃ F : StripTransverseModelPatch P J S,
      F.model = c ∧ F.intoModel.toFun = A.toFun ∧ F.outOfModel.toFun = B.toFun := by
  have h₁ : ∀ᵐ z ∂μStrip, ‖A.toFun z‖ ≤ B₀ ∧ ‖c.principal z‖ ≤ L :=
    hbound.mono (fun _ h ↦ ⟨h.1, h.2.2.2⟩)
  have h₂ : ∀ᵐ z ∂μStrip, ‖B.toFun z‖ ≤ B₀ ∧ ‖J z‖ ≤ L :=
    hbound.mono (fun _ h ↦ ⟨h.2.1, h.2.2.1⟩)
  have h₃ : ∀ᵐ z ∂μStrip, ‖S z‖ + ‖(0 : Point → Endomorphism) z‖ + ‖fderiv ℝ A.toFun z‖ ≤
      C * Real.exp (-κ * |z.1|) := by
    filter_upwards [hdecay] with z hz
    simp only [Pi.zero_apply, ContinuousLinearMap.opNorm_zero, add_zero]
    exact (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ B.toFun z))).trans hz
  have h₄ : ∀ᵐ z ∂μStrip, ‖(0 : Point → Endomorphism) z‖ + ‖S z‖ + ‖fderiv ℝ B.toFun z‖ ≤
      C * Real.exp (-κ * |z.1|) := by
    filter_upwards [hdecay] with z hz
    simp only [Pi.zero_apply, ContinuousLinearMap.opNorm_zero, zero_add]
    have hsub : ‖S z‖ + ‖fderiv ℝ B.toFun z‖ ≤
        ‖S z‖ + ‖fderiv ℝ A.toFun z‖ + ‖fderiv ℝ B.toFun z‖ := by
      linarith [norm_nonneg (fderiv ℝ A.toFun z)]
    exact hsub.trans hz
  have hA' : ContDiffOn ℝ 1 A.toFun Floer.openStrip :=
    (A.smooth.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hB' : ContDiffOn ℝ 1 B.toFun Floer.openStrip :=
    (B.smooth.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hcorner : ContinuousOn (c.principal) Floer.openStrip := continuousOn_const
  obtain ⟨hAm, hAe⟩ := memLp_and_expDecay_stripFibreCRCorrection_of_endBounds
    A.toFun (c.principal) S 0 hA' hcorner hS continuousOn_const hB₀ hL hC hκ h₁ h₃
  obtain ⟨hBm, hBe⟩ := memLp_and_expDecay_stripFibreCRCorrection_of_endBounds
    B.toFun J 0 S hB' hJ continuousOn_const hS hB₀ hL hC hκ h₂ h₄
  refine ⟨⟨c, A, B, hA, hB, hAm, hBm, ?_, ?_⟩, rfl, rfl, rfl⟩
  · exact ⟨(B₀ + 1 + L) * C, by positivity, κ, hκ, hAe⟩
  · exact ⟨(B₀ + 1 + L) * C, by positivity, κ, hκ, hBe⟩

/-- Cut off a local smooth inverse frame at a transverse reference model. The pointwise
composition is the squared cutoff and both defect coefficients have the
required exponential decay. -/
theorem exists_stripTransverseModelPatch_of_cutoff
    (c : StripTransverseModel V) (P : PlaneField) (J S : Point → Endomorphism)
    (hJ : ContinuousOn J Floer.openStrip) (hS : ContinuousOn S Floer.openStrip)
    {U : Set Point} (hU : IsOpen U)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (A B : Point → Endomorphism) (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip))
    (hB : ContDiffOn ℝ ∞ B (U ∩ Floer.closedStrip))
    (hBA : ∀ z ∈ U ∩ Floer.closedStrip, LeftInverse (B z) (A z))
    (hAB : ∀ z ∈ U ∩ Floer.closedStrip, RightInverse (B z) (A z))
    (hInter : ∀ z ∈ U ∩ Floer.closedStrip, ∀ v, c.principal z (A z v) = A z (J z v))
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) (c.lowerPlane)) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) (c.upperPlane)))
    (hQ : ∀ s, ((s, 0) ∈ U → MapsTo (B (s, 0)) (c.lowerPlane) (P false s)) ∧
      ((s, 1) ∈ U → MapsTo (B (s, 1)) (c.upperPlane) (P true s)))
    {B₀ C K L κ : ℝ} (hB₀ : 0 ≤ B₀) (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hχB : ∀ z ∈ Floer.openStrip, |χ z| ≤ 1)
    (hχD : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ χ z‖ ≤ K * Real.exp (-κ * |z.1|))
    (hABound : ∀ z ∈ U ∩ Floer.openStrip, ‖A z‖ ≤ B₀ ∧ ‖B z‖ ≤ B₀)
    (hADecay : ∀ z ∈ U ∩ Floer.openStrip, ‖fderiv ℝ A z‖ ≤ C * Real.exp (-κ * |z.1|) ∧
      ‖fderiv ℝ B z‖ ≤ C * Real.exp (-κ * |z.1|))
    (hJBound : ∀ z ∈ Floer.openStrip, ‖J z‖ ≤ L ∧ ‖c.principal z‖ ≤ L)
    (hSDecay : ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    ∃ F : StripTransverseModelPatch P J S, F.model = c ∧
      ∀ z ∈ Floer.closedStrip, ∀ v, F.outOfModel.toFun z (F.intoModel.toFun z v) = (χ z)^2 • v := by
  obtain ⟨α, hα, hαsize⟩ := exists_stripFibreMap_cutoff P c.planes hU χ hχ hχU A hA hP
    hB₀ hC hK hκ hχB hχD (fun z hz ↦ (hABound z hz).1) (fun z hz ↦ (hADecay z hz).1)
  obtain ⟨β, hβ, hβsize⟩ := exists_stripFibreMap_cutoff c.planes P hU χ hχ hχU B hB hQ
    hB₀ hC hK hκ hχB hχD (fun z hz ↦ (hABound z hz).2) (fun z hz ↦ (hADecay z hz).2)
  have hrev (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) (v : V) :
      J z (B z v) = B z (c.principal z v) := by
    apply (hBA z hz).injective
    rw [← hInter z hz, hAB z hz v, hAB z hz (c.principal z v)]
  have hin : ∀ᵐ z ∂μStrip, ∀ v, c.principal z (α.toFun z v) = α.toFun z (J z v) := by
    filter_upwards [stripOpen_ae] with z hz
    intro v
    rw [hα]
    simp only [smul_apply, map_smul]
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul]
    · rw [hInter z ⟨hχU (subset_tsupport χ hχz), Ioo_subset_Icc_self hz⟩]
  have hout : ∀ᵐ z ∂μStrip, ∀ v, J z (β.toFun z v) = β.toFun z (c.principal z v) := by
    filter_upwards [stripOpen_ae] with z hz
    intro v
    rw [hβ]
    simp only [smul_apply, map_smul]
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul]
    · rw [hrev z ⟨hχU (subset_tsupport χ hχz), Ioo_subset_Icc_self hz⟩]
  have hb : ∀ᵐ z ∂μStrip, ‖α.toFun z‖ ≤ B₀ ∧ ‖β.toFun z‖ ≤ B₀ ∧
      ‖J z‖ ≤ L ∧ ‖c.principal z‖ ≤ L := by
    filter_upwards [stripOpen_ae] with z hz
    exact ⟨(hαsize z hz).1, (hβsize z hz).1, hJBound z hz⟩
  let D := C + (C + K * B₀) + (C + K * B₀)
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hdec : ∀ᵐ z ∂μStrip, ‖S z‖ + ‖fderiv ℝ α.toFun z‖ + ‖fderiv ℝ β.toFun z‖ ≤
      D * Real.exp (-κ * |z.1|) := by
    filter_upwards [stripOpen_ae] with z hz
    simpa only [D, add_mul] using add_le_add (add_le_add (hSDecay z hz) (hαsize z hz).2)
      (hβsize z hz).2
  obtain ⟨F, hFc, hFα, hFβ⟩ := exists_stripTransverseModelPatch_of_frame
    c P J S hJ hS α β hin hout hB₀ hL hd hκ hb hdec
  refine ⟨F, hFc, fun z hz v ↦ ?_⟩
  rw [hFα, hFβ, hα, hβ]
  simp only [smul_apply, map_smul, smul_smul, ← pow_two]
  by_cases hχz : χ z = 0
  · simp [hχz]
  · rw [hBA z ⟨hχU (subset_tsupport χ hχz), hz⟩ v]

end JainFirst.Native.StripAnalysis
