module

public import JainFirst.Native.StripAnalysis.TransverseModel
public import JainFirst.Native.StripAnalysis.CompactDefect
import all JainFirst.Native.StripAnalysis.FibreCutoff
import all JainFirst.Native.BlockF2ClosedCore

/-!
# A compact-core patch from an actual local plane-preserving frame

The two cutoffs are the same scalar function. Thus their compositions yield
its square pointwise, while both exact CR defects are compactly supported.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripOpen_ae)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
/-- Cut off a smooth local inverse pair around a compact-core patch. This constructs
both localized maps, their product, and the defect bounds from the local frame. -/
theorem exists_stripTransverseModelPatch_of_compactCore (c : StripTransverseModel V)
    (P : PlaneField) (J S : Point → Endomorphism)
    (hJ : ContinuousOn J Floer.closedStrip) (hS : ContinuousOn S Floer.closedStrip)
    {U : Set Point} (hU : IsOpen U)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U)
    (A B : Point → Endomorphism)
    (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip)) (hB : ContDiffOn ℝ ∞ B (U ∩ Floer.closedStrip))
    (hBA : ∀ z ∈ U ∩ Floer.closedStrip, LeftInverse (B z) (A z))
    (hAB : ∀ z ∈ U ∩ Floer.closedStrip, RightInverse (B z) (A z))
    (hInter : ∀ z ∈ U ∩ Floer.closedStrip, ∀ v, c.principal z (A z v) = A z (J z v))
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) (c.lowerPlane)) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) (c.upperPlane)))
    (hQ : ∀ s, ((s, 0) ∈ U → MapsTo (B (s, 0)) (c.lowerPlane) (P false s)) ∧
      ((s, 1) ∈ U → MapsTo (B (s, 1)) (c.upperPlane) (P true s))) :
    ∃ F : StripTransverseModelPatch P J S, F.model = c ∧
      ∀ z ∈ Floer.closedStrip, ∀ v, F.outOfModel.toFun z (F.intoModel.toFun z v) = (χ z)^2 • v := by
  obtain ⟨α, hα⟩ := exists_stripFibreMap_cutoffClosed P c.planes hU χ hχ hχc hχU A hA hP
  obtain ⟨β, hβ⟩ := exists_stripFibreMap_cutoffClosed c.planes P hU χ hχ hχc hχU B hB hQ
  have hcJ : ContinuousOn c.principal Floer.closedStrip := continuousOn_const
  have hαD : ContDiffOn ℝ 1 α.toFun Floer.closedStrip := α.smooth.of_le (by norm_num)
  have hβD : ContDiffOn ℝ 1 β.toFun Floer.closedStrip := β.smooth.of_le (by norm_num)
  have hαc : HasCompactSupport α.toFun := by
    rw [hα]
    exact hasCompactSupport_cutoff_smul hχc A
  have hβc : HasCompactSupport β.toFun := by
    rw [hβ]
    exact hasCompactSupport_cutoff_smul hχc B
  obtain ⟨hαm, hαe⟩ := memLp_and_expDecay_stripFibreCRCorrection_of_compactSupport
    α.toFun (c.principal) S 0 hαD hαc hcJ hS continuousOn_const
  obtain ⟨hβm, hβe⟩ := memLp_and_expDecay_stripFibreCRCorrection_of_compactSupport
    β.toFun J 0 S hβD hβc hJ continuousOn_const hS
  have hrev (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) (v : V) :
      J z (B z v) = B z (c.principal z v) := by
    apply (hBA z hz).injective
    rw [← hInter z hz, hAB z hz v, hAB z hz (c.principal z v)]
  have hin z (hz : z ∈ Floer.openStrip) v :
      c.principal z (α.toFun z v) = α.toFun z (J z v) := by
    rw [hα]
    simp only [smul_apply, map_smul]
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul]
    · rw [hInter z ⟨hχU (subset_tsupport χ hχz), Ioo_subset_Icc_self hz⟩]
  have hout z (hz : z ∈ Floer.openStrip) v :
      J z (β.toFun z v) = β.toFun z (c.principal z v) := by
    rw [hβ]
    simp only [smul_apply, map_smul]
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul]
    · rw [hrev z ⟨hχU (subset_tsupport χ hχz), Ioo_subset_Icc_self hz⟩]
  let F : StripTransverseModelPatch P J S :=
    ⟨c, α, β, stripOpen_ae.mono hin, stripOpen_ae.mono hout, hαm, hβm, hαe, hβe⟩
  refine ⟨F, rfl, fun z hz v ↦ ?_⟩
  change β.toFun z (α.toFun z v) = _
  rw [hα, hβ]
  simp only [smul_apply, map_smul, smul_smul, ← pow_two]
  by_cases hχz : χ z = 0
  · simp [hχz]
  · rw [hBA z ⟨hχU (subset_tsupport χ hχz), hz⟩ v]

end JainFirst.Native.StripAnalysis
