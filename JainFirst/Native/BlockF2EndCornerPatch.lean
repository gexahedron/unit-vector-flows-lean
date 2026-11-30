module

public import JainFirst.Native.BlockF2CornerParametrix
public import JainFirst.Native.BlockF2EndDefectBounds
public import JainFirst.Native.BlockF2WithinCutoff
import all JainFirst.Native.BlockF2FibreCutoff
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2WithinCutoff
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Localized exact corner patches at infinity

The frame and inverse are cut off together. Uniform value bounds, first-jet
decay, and a localized scalar derivative yield the explicit compact defects.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => CornerCoordinates
local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Pcorner" c => (fun (side : Bool) (_ : ℝ) ↦
  ite (side = true) (upperCornerPlane c) (lowerCornerPlane c))

private theorem norm_fderiv_cutoff_mul_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (χ : Point → ℝ) (A : Point → W)
    {z : Point} (hχ : DifferentiableAt ℝ χ z) (hA : DifferentiableAt ℝ A z) :
    ‖fderiv ℝ (fun w ↦ χ w • A w) z‖ ≤
      |χ z| * ‖fderiv ℝ A z‖ + ‖fderiv ℝ χ z‖ * ‖A z‖ := by
  have hF := (hχ.hasFDerivAt.smul hA.hasFDerivAt).fderiv
  change fderiv ℝ (fun w ↦ χ w • A w) z = _ at hF
  rw [hF]
  have hs : ‖χ z • fderiv ℝ A z‖ ≤ |χ z| * ‖fderiv ℝ A z‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le (χ z) (fderiv ℝ A z)
  have hr : ‖(fderiv ℝ χ z).smulRight (A z)‖ ≤ ‖fderiv ℝ χ z‖ * ‖A z‖ :=
    (ContinuousLinearMap.norm_smulRight_apply (fderiv ℝ χ z) (A z)).le
  exact (norm_add_le (χ z • fderiv ℝ A z) ((fderiv ℝ χ z).smulRight (A z))).trans
    (add_le_add hs hr)

private theorem cutoff_mul_tsupport_subset (χ : Point → ℝ) (A : Point → Endomorphism) :
    tsupport (fun z ↦ χ z • A z) ⊆ tsupport χ := by
  apply closure_mono
  intro z hz hzero
  exact hz (by change χ z • A z = 0; rw [hzero]; exact zero_smul ℝ (A z))

private theorem exists_blockStripFibreMap_endCutoff
    (P Q : PlaneField) {U : Set Point} (hU : IsOpen U)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (A : Point → Endomorphism) (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip))
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) (Q false s)) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) (Q true s)))
    {B C K κ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hχB : ∀ z ∈ Floer.openStrip, |χ z| ≤ 1)
    (hχD : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ χ z‖ ≤ K * Real.exp (-κ * |z.1|))
    (hAB : ∀ z ∈ U ∩ Floer.openStrip, ‖A z‖ ≤ B)
    (hAD : ∀ z ∈ U ∩ Floer.openStrip, ‖fderiv ℝ A z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    ∃ F : BlockStripFibreMap P Q, F.toFun = (fun z ↦ χ z • A z) ∧
      ∀ z ∈ Floer.openStrip, ‖F.toFun z‖ ≤ B ∧
        ‖fderiv ℝ F.toFun z‖ ≤ (C + K * B) * Real.exp (-κ * |z.1|) := by
  let D := fun z ↦ χ z • A z
  have hD : ContDiffOn ℝ ∞ D Floer.closedStrip :=
    contDiffOn_closedStrip_cutoff_smul hU hχ hχU hA
  have hDo : ContDiffOn ℝ ∞ D Floer.openStrip := hD.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hD₁ : ContDiffOn ℝ 1 D Floer.openStrip := hDo.of_le (by simp)
  have hDsize (z : Point) (hz : z ∈ Floer.openStrip) :
      ‖D z‖ ≤ B ∧ ‖fderiv ℝ D z‖ ≤ (C + K * B) * Real.exp (-κ * |z.1|) := by
    by_cases hzU : z ∈ U
    · have hzA : z ∈ U ∩ Floer.openStrip := ⟨hzU, hz⟩
      have hn := inter_mem (hU.mem_nhds hzU) (stripClosed_mem_nhds hz)
      have hAd := ((hA z ⟨hzU, Ioo_subset_Icc_self hz⟩).contDiffAt hn).differentiableAt (by simp)
      have hχd := hχ.differentiable (by simp) z
      refine ⟨?_, (norm_fderiv_cutoff_mul_le χ A hχd hAd).trans ?_⟩
      · change ‖χ z • A z‖ ≤ B
        rw [norm_smul, Real.norm_eq_abs]
        exact ((mul_le_of_le_one_left (norm_nonneg _) (hχB _ hz))).trans (hAB _ hzA)
      · have h₁ := mul_le_mul (hχB _ hz) (hAD _ hzA) (norm_nonneg (fderiv ℝ A z)) zero_le_one
        have h₂ := mul_le_mul (hχD _ hz) (hAB _ hzA) (norm_nonneg _) (by positivity)
        simpa only [one_mul, add_mul, mul_assoc, mul_comm, mul_left_comm] using add_le_add h₁ h₂
    · have hz' : z ∉ tsupport χ := fun h ↦ hzU (hχU h)
      have hz'' : z ∉ tsupport D := fun h ↦ hz' (cutoff_mul_tsupport_subset χ A h)
      rw [image_eq_zero_of_notMem_tsupport hz'', fderiv_of_notMem_tsupport ℝ hz'']
      simp only [ContinuousLinearMap.opNorm_zero]
      exact ⟨hB, by positivity⟩
  have hDb : MemLp D ∞ μStrip := by
    apply memLp_top_of_bound
      (hDo.continuousOn.aestronglyMeasurable (isOpen_Ioo.preimage continuous_snd).measurableSet) B
    filter_upwards [stripOpen_ae] with z hz
    exact (hDsize z hz).1
  have hDj : MemLp (stripFibreJetField D) ∞ μStrip := by
    apply memLp_top_stripFibreJetField_of_bound D hD₁ (B + (C + K * B))
    intro z hz
    have he : Real.exp (-κ * |z.1|) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (abs_nonneg _))
    exact add_le_add (hDsize z hz).1 ((hDsize z hz).2.trans
      (mul_le_of_le_one_right (by positivity) he))
  let F : BlockStripFibreMap P Q := ⟨D, hD, hDj, hDb, fun s ↦
    ⟨cutoff_maps_plane χ A hχU (s, 0) _ _ (hP s).1,
      cutoff_maps_plane χ A hχU (s, 1) _ _ (hP s).2⟩⟩
  exact ⟨F, rfl, hDsize⟩

/-- Bounded localized frame fields with exact principal matching and decaying
derivatives give a corner patch with the two explicit compact defects. -/
theorem exists_blockStripCornerPatch_of_endFrame
    {t : ℝ} (c : Corner t) (P : PlaneField) (J S : Point → Endomorphism)
    (hJ : ContinuousOn J Floer.openStrip) (hS : ContinuousOn S Floer.openStrip)
    (A : BlockStripFibreMap P (Pcorner c)) (B : BlockStripFibreMap (Pcorner c) P)
    (hA : ∀ᵐ z ∂μStrip, ∀ v, cornerPrincipalField c z (A.toFun z v) = A.toFun z (J z v))
    (hB : ∀ᵐ z ∂μStrip, ∀ v, J z (B.toFun z v) = B.toFun z (cornerPrincipalField c z v))
    {B₀ L C κ : ℝ} (hB₀ : 0 ≤ B₀) (hL : 0 ≤ L) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hbound : ∀ᵐ z ∂μStrip, ‖A.toFun z‖ ≤ B₀ ∧ ‖B.toFun z‖ ≤ B₀ ∧
      ‖J z‖ ≤ L ∧ ‖cornerPrincipalField c z‖ ≤ L)
    (hdecay : ∀ᵐ z ∂μStrip, ‖S z‖ + ‖fderiv ℝ A.toFun z‖ + ‖fderiv ℝ B.toFun z‖ ≤
      C * Real.exp (-κ * |z.1|)) :
    ∃ F : BlockStripCornerPatch (t := t) P J S,
      F.corner = c ∧ F.intoModel.toFun = A.toFun ∧ F.outOfModel.toFun = B.toFun := by
  have h₁ : ∀ᵐ z ∂μStrip, ‖A.toFun z‖ ≤ B₀ ∧ ‖cornerPrincipalField c z‖ ≤ L :=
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
  have hcorner : ContinuousOn (cornerPrincipalField c) Floer.openStrip := continuousOn_const
  obtain ⟨hAm, hAe⟩ := memLp_and_expDecay_stripFibreCRCorrection_of_endBounds
    A.toFun (cornerPrincipalField c) S 0 hA' hcorner hS continuousOn_const hB₀ hL hC hκ h₁ h₃
  obtain ⟨hBm, hBe⟩ := memLp_and_expDecay_stripFibreCRCorrection_of_endBounds
    B.toFun J 0 S hB' hJ continuousOn_const hS hB₀ hL hC hκ h₂ h₄
  refine ⟨⟨c, A, B, hA, hB, hAm, hBm, ?_, ?_⟩, rfl, rfl, rfl⟩
  · exact ⟨(B₀ + 1 + L) * C, by positivity, κ, hκ, hAe⟩
  · exact ⟨(B₀ + 1 + L) * C, by positivity, κ, hκ, hBe⟩

/-- Cut off a local smooth inverse frame at an actual corner. The pointwise
composition is the squared cutoff and both defect coefficients have the
required exponential decay. -/
theorem exists_blockStripCornerPatch_of_endCutoff
    {t : ℝ} (c : Corner t) (P : PlaneField) (J S : Point → Endomorphism)
    (hJ : ContinuousOn J Floer.openStrip) (hS : ContinuousOn S Floer.openStrip)
    {U : Set Point} (hU : IsOpen U)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (A B : Point → Endomorphism) (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip))
    (hB : ContDiffOn ℝ ∞ B (U ∩ Floer.closedStrip))
    (hBA : ∀ z ∈ U ∩ Floer.closedStrip, LeftInverse (B z) (A z))
    (hAB : ∀ z ∈ U ∩ Floer.closedStrip, RightInverse (B z) (A z))
    (hInter : ∀ z ∈ U ∩ Floer.closedStrip, ∀ v, cornerPrincipalField c z (A z v) = A z (J z v))
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) (lowerCornerPlane c)) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) (upperCornerPlane c)))
    (hQ : ∀ s, ((s, 0) ∈ U → MapsTo (B (s, 0)) (lowerCornerPlane c) (P false s)) ∧
      ((s, 1) ∈ U → MapsTo (B (s, 1)) (upperCornerPlane c) (P true s)))
    {B₀ C K L κ : ℝ} (hB₀ : 0 ≤ B₀) (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hχB : ∀ z ∈ Floer.openStrip, |χ z| ≤ 1)
    (hχD : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ χ z‖ ≤ K * Real.exp (-κ * |z.1|))
    (hABound : ∀ z ∈ U ∩ Floer.openStrip, ‖A z‖ ≤ B₀ ∧ ‖B z‖ ≤ B₀)
    (hADecay : ∀ z ∈ U ∩ Floer.openStrip, ‖fderiv ℝ A z‖ ≤ C * Real.exp (-κ * |z.1|) ∧
      ‖fderiv ℝ B z‖ ≤ C * Real.exp (-κ * |z.1|))
    (hJBound : ∀ z ∈ Floer.openStrip, ‖J z‖ ≤ L ∧ ‖cornerPrincipalField c z‖ ≤ L)
    (hSDecay : ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    ∃ F : BlockStripCornerPatch (t := t) P J S, F.corner = c ∧
      ∀ z ∈ Floer.closedStrip, ∀ v, F.outOfModel.toFun z (F.intoModel.toFun z v) = (χ z)^2 • v := by
  obtain ⟨α, hα, hαsize⟩ := exists_blockStripFibreMap_endCutoff P (Pcorner c) hU χ hχ hχU A hA hP
    hB₀ hC hK hκ hχB hχD (fun z hz ↦ (hABound z hz).1) (fun z hz ↦ (hADecay z hz).1)
  obtain ⟨β, hβ, hβsize⟩ := exists_blockStripFibreMap_endCutoff (Pcorner c) P hU χ hχ hχU B hB hQ
    hB₀ hC hK hκ hχB hχD (fun z hz ↦ (hABound z hz).2) (fun z hz ↦ (hADecay z hz).2)
  have hrev (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) (v : V) :
      J z (B z v) = B z (cornerPrincipalField c z v) := by
    apply (hBA z hz).injective
    rw [← hInter z hz, hAB z hz v, hAB z hz (cornerPrincipalField c z v)]
  have hin : ∀ᵐ z ∂μStrip, ∀ v, cornerPrincipalField c z (α.toFun z v) = α.toFun z (J z v) := by
    filter_upwards [stripOpen_ae] with z hz
    intro v
    rw [hα]
    simp only [smul_apply, map_smul]
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul]
    · rw [hInter z ⟨hχU (subset_tsupport χ hχz), Ioo_subset_Icc_self hz⟩]
  have hout : ∀ᵐ z ∂μStrip, ∀ v, J z (β.toFun z v) = β.toFun z (cornerPrincipalField c z v) := by
    filter_upwards [stripOpen_ae] with z hz
    intro v
    rw [hβ]
    simp only [smul_apply, map_smul]
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul]
    · rw [hrev z ⟨hχU (subset_tsupport χ hχz), Ioo_subset_Icc_self hz⟩]
  have hb : ∀ᵐ z ∂μStrip, ‖α.toFun z‖ ≤ B₀ ∧ ‖β.toFun z‖ ≤ B₀ ∧
      ‖J z‖ ≤ L ∧ ‖cornerPrincipalField c z‖ ≤ L := by
    filter_upwards [stripOpen_ae] with z hz
    exact ⟨(hαsize z hz).1, (hβsize z hz).1, hJBound z hz⟩
  let D := C + (C + K * B₀) + (C + K * B₀)
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hdec : ∀ᵐ z ∂μStrip, ‖S z‖ + ‖fderiv ℝ α.toFun z‖ + ‖fderiv ℝ β.toFun z‖ ≤
      D * Real.exp (-κ * |z.1|) := by
    filter_upwards [stripOpen_ae] with z hz
    simpa only [D, add_mul] using add_le_add (add_le_add (hSDecay z hz) (hαsize z hz).2)
      (hβsize z hz).2
  obtain ⟨F, hFc, hFα, hFβ⟩ := exists_blockStripCornerPatch_of_endFrame
    c P J S hJ hS α β hin hout hB₀ hL hd hκ hb hdec
  refine ⟨F, hFc, fun z hz v ↦ ?_⟩
  rw [hFα, hFβ, hα, hβ]
  simp only [smul_apply, map_smul, smul_smul, ← pow_two]
  by_cases hχz : χ z = 0
  · simp [hχz]
  · rw [hBA z ⟨hχU (subset_tsupport χ hχz), hz⟩ v]

end JainFirst.Native.Slice.Block
