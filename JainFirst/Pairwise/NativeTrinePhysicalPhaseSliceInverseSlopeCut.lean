module

public import JainFirst.Native.StripAnalysis.StripScalarCutoffJet
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
public import JainFirst.Native.StripAnalysis.StripThreePieceFibreMaps
import all JainFirst.Native.StripAnalysis.FibrePartition

/-! Compact completed jet commutators for literal scalar cutoffs on the
*same* moving trace planes. Only their value-slot coefficients matter. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open NativeInterface.V2 Native.StripAnalysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "PField" => (Bool → ℝ → Submodule ℝ V)
local notation "Coeff" => Lp (Jet →L[ℝ] V) ∞ ν
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem stripJet_longitudinal_scalar (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (z : Point) (j : Jet) :
    stripFibreJetField (fun w : Point ↦ χ w.1 • ContinuousLinearMap.id ℝ V) z j =
      χ z.1 • j + (0, deriv χ z.1 • j.1, 0) := by
  let f : Point → ℝ := fun w ↦ χ w.1
  have hd := (hχ.differentiable (by simp) z.1).hasDerivAt
  have hdf : fderiv ℝ f z = deriv χ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (hd.comp_hasFDerivAt z hasFDerivAt_fst).fderiv
  have hc : stripFibreJetField (fun _ : Point ↦ ContinuousLinearMap.id ℝ V) z j = j := by
    simp [stripFibreJetField_apply]
  change stripFibreJetField (fun w : Point ↦ f w • ContinuousLinearMap.id ℝ V) z j = _
  rw [stripFibreJetField_scalar_cutoff f (fun _ : Point ↦ ContinuousLinearMap.id ℝ V)
    ((hχ.comp contDiff_fst).differentiable (by simp) z) (differentiableAt_const (ContinuousLinearMap.id ℝ V)) j,
    hc, hdf]
  simp [f]

variable [FiniteDimensional ℝ V] [CompleteSpace V]

/-- Exactly the commutator between the two native lifted jet equations,
provided their slope discrepancy agrees wherever the cutoff is active
outside a compact longitudinal interval. -/
theorem isCompactOperator_nativeSlope_cutoff_commutator
    (P : PField) (M E N : Coeff)
    (sE sN χ : ℝ → ℝ) (hE : Continuous sE) (hN : Continuous sN)
    (hχ : ContDiff ℝ ∞ χ) (F : StripFibreMap P P)
    (hF : F.toFun = fun z : Point ↦ χ z.1 • ContinuousLinearMap.id ℝ V)
    (hM : ∀ᵐ z ∂ν, ∀ v : V, M z (0, v, 0) = v)
    (hEa : ∀ᵐ z ∂ν, ∀ j : Jet, E z j = M z j - sE z.1 • j.1)
    (hNa : ∀ᵐ z ∂ν, ∀ j : Jet, N z j = M z j - sN z.1 • j.1)
    (R : ℝ)
    (hTail : ∀ s, R < |s| → deriv χ s + (sN s - sE s) * χ s = 0) :
    IsCompactOperator ((stripJetOperator 0 P 4 E).comp (F.sourceMap 0 4) -
      (F.targetMap 4).comp (stripJetOperator 0 P 4 N)) := by
  let d (s : ℝ) := deriv χ s + (sN s - sE s) * χ s
  have hd₀ : Continuous d := ((contDiff_infty_iff_deriv.mp hχ).2).continuous.add
    ((hN.sub hE).mul hχ.continuous)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hd₀.continuousOn
  have hB (s : ℝ) : |d s| ≤ max K 0 := by
    by_cases hs : |s| ≤ R
    · have h : |d s| ≤ K := by simpa only [Real.norm_eq_abs] using hK s (abs_le.mp hs)
      exact h.trans (le_max_left _ _)
    · rw [show d s = 0 from hTail s (lt_of_not_ge hs), abs_zero]
      exact le_max_right _ _
  let f (z : Point) := d z.1 • ContinuousLinearMap.id ℝ V
  have hf : MemLp f ∞ ν := by
    apply memLp_top_of_bound ((hd₀.comp continuous_fst).smul continuous_const).aestronglyMeasurable
      (max K 0)
    exact ae_of_all _ fun z ↦ by
      change ‖d z.1 • ContinuousLinearMap.id ℝ V‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))).trans
        (hB _)
  let C := hf.toLp f
  let S := F.sourceMap 0 4
  let T := F.targetMap 4
  let A := stripJetOperator 0 P 4 E
  let B := stripJetOperator 0 P 4 N
  let L := (Lp.operatorMultiplication 4 C).comp (stripGrowingValueL 0 P 4)
  have he : A.comp S - T.comp B = L := by
    ext1 x
    apply Lp.ext
    change A (S x) - T (B x) =ᵐ[ν] L x
    filter_upwards [Lp.coeFn_sub (A (S x)) (T (B x)),
      stripJetOperator_ae 0 P 4 E (S x), stripJetOperator_ae 0 P 4 N x,
      F.targetMap_ae 4 (B x),
      stripFibreFieldTransport_ae F.toFun F.smooth F.jetBound 0 P P F.mapsPlanes 4 x,
      Lp.operatorMultiplication_ae C (stripGrowingValueL 0 P 4 x),
      hf.coeFn_toLp, stripGrowingValueL_ae 0 P 4 x, hM, hEa, hNa]
      with z hz hA hB' hT hS hL hC hv hm hEa' hNa'
    change A (S x) z = _ at hA
    change B x z = _ at hB'
    change T (B x) z = _ at hT
    have hS' : (S x).val z = stripFibreJetField F.toFun z (x.val z) := by
      unfold S StripFibreMap.sourceMap
      exact hS
    change L x z = _ at hL
    change C z = f z at hC
    rw [hz, Pi.sub_apply, hA, hT, hB', hS', hL, hC, hv, hF,
      stripJet_longitudinal_scalar χ hχ, hEa', hNa']
    let j := x.val z
    change M z (χ z.1 • j + (0, deriv χ z.1 • j.1, 0)) -
      sE z.1 • (χ z.1 • j.1 + 0) - χ z.1 • (M z j - sN z.1 • j.1) = d z.1 • j.1
    rw [map_add, map_smul, hm, add_zero, smul_sub]
    dsimp only [d]
    module
  change IsCompactOperator (A.comp S - T.comp B)
  rw [he]
  apply isCompactOperator_stripGrowingValue_mul_of_boundedSupport 0 le_rfl P
    (p := (4 : ℝ≥0)) (by norm_num) C R (max K 0) (le_max_right _ _)
  · filter_upwards [hf.coeFn_toLp] with z hz
    change C z = f z at hz
    rw [hz]
    change ‖d z.1 • ContinuousLinearMap.id ℝ V‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))).trans
      (hB _)
  · filter_upwards [hf.coeFn_toLp] with z hz hTail'
    change C z = f z at hz
    rw [hz]
    change d z.1 • ContinuousLinearMap.id ℝ V = 0
    rw [show d z.1 = 0 from hTail z.1 hTail']
    exact zero_smul ℝ _

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
