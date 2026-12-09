module

public import JainFirst.Native.BlockF2CornerParametrix
public import JainFirst.Native.BlockF2FibreCutoff
import all JainFirst.Native.BlockF2FibreCutoff
import all JainFirst.Native.BlockF2ClosedCore

/-!
# A compact-core patch from an actual local plane-preserving frame

The two cutoffs are the same scalar function. Thus their compositions yield
its square pointwise, while both exact CR defects are compactly supported.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "V" => CornerCoordinates
local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "Pcorner" c => (fun (side : Bool) (_ : ℝ) ↦
  ite (side = true) (upperCornerPlane c) (lowerCornerPlane c))

/-- Cut off a smooth local inverse pair around a compact-core patch. This constructs
both localized maps, their product, and the defect bounds from the local frame. -/
theorem exists_blockStripCornerPatch_of_compactCore {t : ℝ} (c : Corner t)
    (P : PlaneField) (J S : Point → Endomorphism)
    (hJ : ContinuousOn J Floer.closedStrip) (hS : ContinuousOn S Floer.closedStrip)
    {U : Set Point} (hU : IsOpen U)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U)
    (A B : Point → Endomorphism)
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hBA : ∀ z ∈ U ∩ Floer.closedStrip, LeftInverse (B z) (A z))
    (hAB : ∀ z ∈ U ∩ Floer.closedStrip, RightInverse (B z) (A z))
    (hInter : ∀ z ∈ U ∩ Floer.closedStrip, ∀ v, cornerPrincipalField c z (A z v) = A z (J z v))
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) (lowerCornerPlane c)) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) (upperCornerPlane c)))
    (hQ : ∀ s, ((s, 0) ∈ U → MapsTo (B (s, 0)) (lowerCornerPlane c) (P false s)) ∧
      ((s, 1) ∈ U → MapsTo (B (s, 1)) (upperCornerPlane c) (P true s))) :
    ∃ F : BlockStripCornerPatch (t := t) P J S, F.corner = c ∧
      ∀ z ∈ Floer.closedStrip, ∀ v, F.outOfModel.toFun z (F.intoModel.toFun z v) = (χ z)^2 • v := by
  let α : BlockStripFibreMap P (Pcorner c) := .cutoff χ hχ hχc hU hχU A hA hP
  let β : BlockStripFibreMap (Pcorner c) P := .cutoff χ hχ hχc hU hχU B hB hQ
  have hα : α.toFun = fun z ↦ χ z • A z :=
    BlockStripFibreMap.cutoff_toFun χ hχ hχc hU hχU A hA hP
  have hβ : β.toFun = fun z ↦ χ z • B z :=
    BlockStripFibreMap.cutoff_toFun χ hχ hχc hU hχU B hB hQ
  have hcJ : ContinuousOn (cornerPrincipalField c) Floer.closedStrip := by
    unfold cornerPrincipalField
    exact continuousOn_const
  have hαD : ContDiff ℝ 1 α.toFun := by
    rw [hα]
    exact (contDiff_cutoff_smul hU hχ hχU hA).of_le (by norm_num)
  have hβD : ContDiff ℝ 1 β.toFun := by
    rw [hβ]
    exact (contDiff_cutoff_smul hU hχ hχU hB).of_le (by norm_num)
  have hαc : HasCompactSupport α.toFun := by
    rw [hα]
    exact hasCompactSupport_cutoff_smul hχc A
  have hβc : HasCompactSupport β.toFun := by
    rw [hβ]
    exact hasCompactSupport_cutoff_smul hχc B
  obtain ⟨hαm, hαe⟩ := memLp_and_expDecay_stripFibreCRCorrection_of_compactSupport
    α.toFun (cornerPrincipalField c) S 0 hαD hαc hcJ hS continuousOn_const
  obtain ⟨hβm, hβe⟩ := memLp_and_expDecay_stripFibreCRCorrection_of_compactSupport
    β.toFun J 0 S hβD hβc hJ continuousOn_const hS
  have hrev (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) (v : V) :
      J z (B z v) = B z (cornerPrincipalField c z v) := by
    apply (hBA z hz).injective
    rw [← hInter z hz, hAB z hz v, hAB z hz (cornerPrincipalField c z v)]
  have hin z (hz : z ∈ Floer.openStrip) v :
      cornerPrincipalField c z (α.toFun z v) = α.toFun z (J z v) := by
    rw [hα]
    simp only [smul_apply, map_smul]
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul]
    · rw [hInter z ⟨hχU (subset_tsupport χ hχz), Ioo_subset_Icc_self hz⟩]
  have hout z (hz : z ∈ Floer.openStrip) v :
      J z (β.toFun z v) = β.toFun z (cornerPrincipalField c z v) := by
    rw [hβ]
    simp only [smul_apply, map_smul]
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul]
    · rw [hrev z ⟨hχU (subset_tsupport χ hχz), Ioo_subset_Icc_self hz⟩]
  let F : BlockStripCornerPatch (t := t) P J S :=
    ⟨c, α, β, stripOpen_ae.mono hin, stripOpen_ae.mono hout, hαm, hβm, hαe, hβe⟩
  refine ⟨F, rfl, fun z hz v ↦ ?_⟩
  change β.toFun z (α.toFun z v) = _
  rw [hα, hβ]
  simp only [smul_apply, map_smul, smul_smul, ← pow_two]
  by_cases hχz : χ z = 0
  · simp [hχz]
  · rw [hBA z ⟨hχU (subset_tsupport χ hχz), hz⟩ v]

end JainFirst.Native.Slice.Block
