module

public import JainFirst.Unconditional.Polygon.Centre.EndMaps
public import JainFirst.Native.StripAnalysis.StripScalarCutoffJet
public import JainFirst.StripCapsRadial
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Jet calculus for the end commutators (package C2)

Pointwise facts used by `Centre/EndCommutators.lean`:

* `stripFibreJetField_comp`: the first-jet lift of fibre fields is multiplicative (product rule);
* `stripFibreJetField_congr`: it depends only on the germ of the field;
* derivative bounds and support of the strip tail cutoff `stripTailModelCutoff`;
* `continuousOn_cutoffDeriv_smul`: a cutoff derivative times a deep-smooth frame is continuous on
  the closed strip.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Centre

open JainFirst.Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The first-jet lift of fibre fields is multiplicative. -/
theorem stripFibreJetField_comp (C : Point → W →L[ℝ] U) (B : Point → V →L[ℝ] W) {q : Point}
    (hC : DifferentiableAt ℝ C q) (hB : DifferentiableAt ℝ B q) (j : V × V × V) :
    stripFibreJetField C q (stripFibreJetField B q j) =
      stripFibreJetField (fun q ↦ (C q).comp (B q)) q j := by
  rw [stripFibreJetField_apply, stripFibreJetField_apply, stripFibreJetField_apply,
    fderiv_clm_comp hC hB]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, map_add]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [] <;> abel

/-- The first-jet lift depends only on the germ of the field. -/
theorem stripFibreJetField_congr {A A' : Point → V →L[ℝ] W} {q : Point} (h : A =ᶠ[𝓝 q] A') :
    stripFibreJetField A q = stripFibreJetField A' q := by
  refine ContinuousLinearMap.ext fun j ↦ ?_
  rw [stripFibreJetField_apply, stripFibreJetField_apply, h.eq_of_nhds, h.fderiv_eq]

/-- The first-jet lift of a constant field. -/
theorem stripFibreJetField_const (L : V →L[ℝ] W) (q : Point) (j : V × V × V) :
    stripFibreJetField (fun _ ↦ L) q j = (L j.1, L j.2.1, L j.2.2) := by
  simp [stripFibreJetField_apply]

/-- One constant bounds the derivative of every strip tail cutoff. -/
theorem exists_bound_fderiv_stripTailModelCutoff :
    ∃ K > (0 : ℝ), ∀ (out : Bool) (R : ℝ) (q : Point),
      ‖fderiv ℝ (stripTailModelCutoff out R) q‖ ≤ K := by
  obtain ⟨K, hK, hB⟩ := exists_stripCapTransition_deriv_bound
  refine ⟨K, hK, fun out R q ↦ ?_⟩
  let h := fun q : Point ↦ signedStripTailLength out q - R
  have hD : DifferentiableAt ℝ h q :=
    (((contDiff_signedStripTailLength out).sub contDiff_const).differentiable (by simp)) q
  have hn : ‖fderiv ℝ h q‖ ≤ 1 := by
    change ‖fderiv ℝ (fun q : Point ↦ signedStripTailLength out q - R) q‖ ≤ 1
    rw [fderiv_sub_const]
    have hFst : ‖(ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun v ↦ by change ‖v.1‖ ≤ 1 * ‖v‖; simpa only [one_mul] using norm_fst_le v)
    have hf : HasFDerivAt (Prod.fst : Point → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      hasFDerivAt_fst
    cases out
    · change ‖fderiv ℝ (Prod.fst : Point → ℝ) q‖ ≤ 1
      rwa [hf.fderiv]
    · change ‖fderiv ℝ (fun z : Point ↦ -z.1) q‖ ≤ 1
      have hg : HasFDerivAt (fun z : Point ↦ -z.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) q := hf.neg
      rw [hg.fderiv, norm_neg]
      exact hFst
  change ‖fderiv ℝ (Real.smoothTransition ∘ h) q‖ ≤ K
  have hS : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hT : DifferentiableAt ℝ Real.smoothTransition (h q) :=
    hS.differentiable one_ne_zero (h q)
  rw [(hT.hasFDerivAt.comp q hD.hasFDerivAt).fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [← norm_deriv_eq_norm_fderiv]
  exact (mul_le_mul (hB _) hn (norm_nonneg _) hK.le).trans_eq (mul_one _)

/-- The strip tail cutoff is locally constant off its unit transition interval, so its
derivative vanishes there. -/
theorem fderiv_stripTailModelCutoff_eq_zero (out : Bool) (R : ℝ) {q : Point}
    (hq : signedStripTailLength out q < R ∨ R + 1 < signedStripTailLength out q) :
    fderiv ℝ (stripTailModelCutoff out R) q = 0 := by
  have hc := (contDiff_signedStripTailLength out).continuous
  rcases hq with hq | hq
  · have hEv : stripTailModelCutoff out R =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hq] with q' hq'
      exact stripTailModelCutoff_eq_zero out R (le_of_lt hq')
    rw [hEv.fderiv_eq, fderiv_const_apply]
  · have hEv : stripTailModelCutoff out R =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hq] with q' hq'
      exact stripTailModelCutoff_eq_one out R (le_of_lt hq')
    rw [hEv.fderiv_eq, fderiv_const_apply]

/-- The cutoff vanishes near every point of depth below its start. -/
theorem stripTailModelCutoff_eventually_zero (out : Bool) (R : ℝ) {q : Point}
    (hq : signedStripTailLength out q < R) :
    stripTailModelCutoff out R =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
  filter_upwards [(isOpen_lt (contDiff_signedStripTailLength out).continuous
    continuous_const).mem_nhds hq] with q' hq'
  exact stripTailModelCutoff_eq_zero out R (le_of_lt hq')

/-- A cutoff derivative times a frame that is smooth on the deep collar is continuous on the
closed strip. -/
theorem continuousOn_cutoffDeriv_smul (out : Bool) {start R : ℝ} (hR : start < R)
    (A : Point → V →L[ℝ] W) (hA : ContDiffOn ℝ ∞ A (endDeep out start)) (v : Point) :
    ContinuousOn (fun q ↦ fderiv ℝ (stripTailModelCutoff out R) q v • A q) closedStrip := by
  have hc := (contDiff_signedStripTailLength out).continuous
  have hχ := contDiff_stripTailModelCutoff out R
  have hβ : Continuous (fun q ↦ fderiv ℝ (stripTailModelCutoff out R) q v) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  intro q hq
  by_cases hd : start < signedStripTailLength out q
  · have hN : endDeep out start ∈ 𝓝[closedStrip] q := by
      unfold endDeep
      rw [inter_comm]
      exact inter_mem_nhdsWithin _ ((isOpen_lt continuous_const hc).mem_nhds hd)
    exact hβ.continuousAt.continuousWithinAt.smul
      ((hA.continuousOn.continuousWithinAt ⟨hd, hq⟩).mono_of_mem_nhdsWithin hN)
  · have hlt : signedStripTailLength out q < R := lt_of_le_of_lt (le_of_not_gt hd) hR
    have hEv : (fun q ↦ fderiv ℝ (stripTailModelCutoff out R) q v • A q) =ᶠ[𝓝 q]
        fun _ ↦ (0 : V →L[ℝ] W) := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hlt] with q' hq'
      rw [fderiv_stripTailModelCutoff_eq_zero out R (Or.inl hq'), zero_apply,
        zero_smul]
    exact (continuousAt_const.congr hEv.symm).continuousWithinAt

end JainFirst.Unconditional.Polygon.Centre
