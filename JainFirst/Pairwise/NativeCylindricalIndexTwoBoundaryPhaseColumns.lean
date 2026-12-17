module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseCorrection
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseWindow
public import JainFirst.Native.StripAnalysis.StripCutoffSpliceSymbol
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhysicalColumnAlgebra

import all JainFirst.Native.BlockF2WeightGauge
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Literal phase response of original directional orbit fields after
the true weighted cylindrical patch. The formula is independent of any
compact target and keeps the original fixed δ gauge. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block JainFirst.StripGluing
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations PhaseWindow

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance phaseColumnsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}
  (v : StripW1p 0 P 4) (ξ : Point → E) (α : ℝ)
  (hVal : (fun z ↦ (v.val z).1) =ᵐ[ν] fun z ↦ Real.exp (α*z.1) • ξ z)

include hVal in
/-- The original δ-jet readout of the translated directional kernel
vector, after its literal comparison-frame cutoff and the inverse of
the original smooth gauge. -/
theorem cylindrical_patchedOrbit_value_ae (a : ℝ)
    (b : StripFibreMap (shiftedStripPlanes P a) Q) :
    let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b v)
    (fun z ↦ (u.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1))) •
        b.toFun z (Real.exp (α * (z.1 + a)) •
          ξ (z + (a, 0))) := by
  let w := translateStripSource P a 4 v
  let u₀ := b.sourceMap 0 4 w
  let u := stripWeightGauge 0 δ Q 4 u₀
  change (fun z ↦ (u.val z).1) =ᵐ[ν] _
  filter_upwards [stripWeightGauge_ae 0 δ Q 4 u₀,
    b.sourceMap_value_ae 0 4 w,
    stripGrowingValueL_ae 0 Q 4 u₀,
    stripGrowingValueL_ae 0 (shiftedStripPlanes P a) 4 w,
    translateStripSource_ae P a 4 v,
    (measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp
      hVal] with z hu hb h₀ h₁ hw hv
  have hU := congrArg Prod.fst hu
  have hW := congrArg Prod.fst hw
  change (u.val z).1 =
    Real.exp ((0 - δ) * (Real.sqrt (z.1 ^ 2 + 1) - |z.1|)) • (u₀.val z).1 at hU
  change (w.val z).1 = (v.val (z + (a, 0))).1 at hW
  change (v.val (z + (a, 0))).1 = _ at hv
  simp only [Function.comp_apply, Prod.fst_add] at hv
  rw [h₀, h₁] at hb
  rw [hU, hb, hW, hv]
  rw [show (0 - δ) * (Real.sqrt (z.1 ^ 2 + 1) - |z.1|) =
    δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1)) by ring]

include hVal in
/-- Every part of the plateau test is read through the same retained
alignment, so the scaled phase of the patched directional orbit is
its original compact moment with one explicit smooth-gauge factor. -/
theorem scaled_phase_of_cylindrical_patchedOrbit (hδ : 0 ≤ δ)
    (K : InteriorPhaseTest E) (a : ℝ)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hPlateau : ∀ z : Point, z + (a, 0) ∈ tsupport K.cutoff →
      b.toFun z = e.symm.toContinuousLinearMap) :
    let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b v)
    Real.exp (δ * |a|) * K.sourceFunctional hδ a e u =
      ∫ w, (K.cutoff w * K.covector
        (ξ w)) *
        Real.exp (δ * |a| -
          δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1) ∂ν := by
  let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b v)
  change Real.exp (δ * |a|) * K.ambientFunctional δ hδ a e u.val = _
  rw [K.ambientFunctional_apply, ← integral_const_mul]
  let g : Point → ℝ := fun w ↦
    (K.cutoff w * K.covector
      (ξ w)) *
      Real.exp (δ * |a| - δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1)
  have hemb : MeasurableEmbedding (fun z : Point ↦ z + (a, 0)) :=
    (Homeomorph.addRight ((a, 0) : Point)).measurableEmbedding
  refine Eq.trans ?_ ((measurePreserving_nativeStripShift a).integral_comp hemb g)
  apply integral_congr_ae
  filter_upwards [cylindrical_patchedOrbit_value_ae v ξ α hVal a b] with z hz
  change (u.val z).1 = _ at hz
  by_cases hs : z + (a, 0) ∈ tsupport K.cutoff
  · let γ := Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1)))
    let η := Real.exp (α * (z.1 + a))
    let W := ξ (z + (a, 0))
    have hField : e ((u.val z).1) = γ • (η • W) := by
      rw [hz, hPlateau z hs]
      change e (γ • e.symm (η • W)) = γ • (η • W)
      rw [map_smul, e.apply_symm_apply]
    rw [hField]
    simp only [map_smul, smul_eq_mul]
    dsimp only [g, γ, η, W, Prod.fst_add]
    rw [add_sub_cancel_right]
    have hExp :
        Real.exp (δ * |a| - δ * Real.sqrt (z.1 ^ 2 + 1) + α * (z.1 + a)) =
          Real.exp (δ * |a|) * Real.exp (-δ * |z.1|) *
            Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1))) *
            Real.exp (α * (z.1 + a)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hExp]
    ring
  · have hZero : K.cutoff (z + (a, 0)) = 0 := image_eq_zero_of_notMem_tsupport hs
    simp [g, hZero]

include hVal in
/-- At the opposite component's physical support, the original
source cutoff vanishes, and hence so does the exact crossed phase. -/
theorem crossed_phase_of_cylindrical_patchedOrbit_zero (hδ : 0 ≤ δ)
    (K : InteriorPhaseTest E) (a a' : ℝ)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hDisjoint : ∀ z : Point, z + (a', 0) ∈ tsupport K.cutoff → b.toFun z = 0) :
    K.sourceFunctional hδ a' e
      (stripWeightGauge 0 δ Q 4 (nativeFibrePatch 4 a b v)) = 0 := by
  let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b v)
  change K.ambientFunctional δ hδ a' e u.val = 0
  rw [K.ambientFunctional_apply]
  have hEq : (fun z : Point ↦ K.cutoff (z + (a', 0)) *
      (Real.exp (-δ * |z.1|) * K.covector (e ((u.val z).1)))) =ᵐ[ν] (0 : Point → ℝ) := by
    filter_upwards [cylindrical_patchedOrbit_value_ae v ξ α hVal a b] with z hz
    change (u.val z).1 = _ at hz
    by_cases hs : z + (a', 0) ∈ tsupport K.cutoff
    · simp [hz, hDisjoint z hs]
    · simp [image_eq_zero_of_notMem_tsupport hs]
  exact (integral_congr_ae hEq).trans (integral_zero' _ _)

/-- Actual residual of a cut-off original directional orbit in the
original growing-weight centre operator. The bound is the very same
forward cutoff error used for its fixed-weight right inverse. -/
theorem norm_cylindrical_patchedOrbit_residual
    (a : ℝ) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (M₀ N : Lp (E × E × E →L[ℝ] E) ∞ ν)
    (hA : ∀ᵐ z ∂ν, ∀ x : E, M₀ z (0,x,0) = x)
    {η : ℝ} (hη : 0 ≤ η)
    (hForward : ∀ᵐ z ∂ν,
      ‖(stripSmoothWeightSpliceSymbol M₀ δ z).comp (stripFibreJetField b.toFun z) -
        (b.toFun z).comp (N (z+(a,0)))‖ ≤ η)
    (hv : stripJetOperator 0 P 4 N v = 0) :
    ‖stripJetOperator δ Q 4 M₀ (stripWeightGauge 0 δ Q 4 (nativeFibrePatch 4 a b v))‖ ≤
      Real.exp (|δ|) * (η * ‖v‖) := by
  let T := stripWeightTargetGauge (V := E) δ 4
  let Tb := stripWeightTargetGauge (V := E) (-δ) 4
  let G := stripWeightGauge δ 0 Q 4
  let G₀ := stripWeightGauge 0 δ Q 4
  let U : StripW1p 0 P 4 →L[ℝ] StripW1p 0 Q 4 :=
    nativeFibrePatch (P := P) (Q := Q) 4 a b
  let V : StripLp (E := E) 4 →L[ℝ] StripLp (E := E) 4 := nativeFibreMerge (P := P) (Q := Q) 4 a b
  let M := stripSmoothWeightSpliceSymbol M₀ δ
  let D₀ : StripW1p 0 Q 4 →L[ℝ] StripLp (E := E) 4 := stripJetOperator 0 Q 4 M
  let Dδ : StripW1p δ Q 4 →L[ℝ] StripLp (E := E) 4 := stripJetOperator δ Q 4 M₀
  let A : StripW1p 0 P 4 →L[ℝ] StripLp (E := E) 4 := stripJetOperator 0 P 4 N
  let H : StripW1p 0 P 4 →L[ℝ] StripLp (E := E) 4 := D₀.comp U - V.comp A
  have hGauge : D₀.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp Dδ :=
    stripJetOperator_smoothWeightSplice_gauge Q 4 M₀ δ hA
  have hPoint : D₀ (G (G₀ (U v))) = T (Dδ (G₀ (U v))) :=
    DFunLike.congr_fun hGauge (G₀ (U v))
  have hGG : G (G₀ (U v)) = U v := G.apply_symm_apply (U v)
  have hTT : Tb (T (Dδ (G₀ (U v)))) = Dδ (G₀ (U v)) := T.symm_apply_apply _
  have hTransfer : Dδ (G₀ (U v)) = Tb (D₀ (U v)) :=
    hTT.symm.trans ((congrArg (fun y : StripLp (E := E) 4 ↦ Tb y) hPoint.symm).trans
      (congrArg (fun w : StripW1p 0 Q 4 ↦ Tb (D₀ w)) hGG))
  have hB : ‖H‖ ≤ η := norm_nativeFibre_spliceCommutator_le
    (P := P) (Q := Q) 4 a b M N hη hForward
  have hv₀ : A v = 0 := hv
  have he : H v = D₀ (U v) := by
    change D₀ (U v) - V (A v) = D₀ (U v)
    simp only [hv₀, map_zero, sub_zero]
  have hSmall : ‖D₀ (U v)‖ ≤ η * ‖v‖ := by
    calc
      _ = ‖H v‖ := congrArg (fun y : StripLp (E := E) 4 ↦ ‖y‖) he.symm
      _ ≤ ‖H‖ * ‖v‖ := H.le_opNorm v
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have hNorm : ‖Tb.toContinuousLinearMap‖ ≤ Real.exp (|δ|) := by
    simpa only [Tb, abs_neg] using norm_stripWeightTargetGauge_le (E := E) (-δ) 4
  calc
    _ = ‖Tb (D₀ (U v))‖ := congrArg (fun y : StripLp (E := E) 4 ↦ ‖y‖) hTransfer
    _ ≤ ‖Tb.toContinuousLinearMap‖ * ‖D₀ (U v)‖ := Tb.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul hNorm hSmall (norm_nonneg _) (Real.exp_nonneg _)


/-- The diagonal physical moment differs from its original normalized
value by at most the scalar weight error times the absolute compact
moment. The field is the original uncut longitudinal field. -/
theorem cylindrical_phaseWeightedMoment_error
    (K : InteriorPhaseTest E) (hξ : ContDiffOn ℝ ∞ ξ openStrip)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w) ∂ν) = 1)
    {g : Point → ℝ} (hg : Continuous g) {ε : ℝ} (_hε : 0 ≤ ε)
    (hSmall : ∀ w ∈ tsupport K.cutoff, |g w - 1| ≤ ε) :
    let d (w : Point) := K.cutoff w * K.covector (ξ w)
    |(∫ w, d w * g w ∂ν) - 1| ≤ ε * ∫ w, |d w| ∂ν := by
  intro d
  have hc : HasCompactSupport d := K.compact.mul_right
  have hd : Continuous d :=
    ((K.covector.contDiff.comp_contDiffOn hξ).contDiff_smul_of_tsupport_subset
      (isOpen_Ioo.preimage continuous_snd) K.smooth.contDiffOn K.interior).continuous
  have hdi : Integrable d ν := hd.integrable_of_hasCompactSupport hc
  have hgi : Integrable (fun w ↦ d w * g w) ν := (hd.mul hg).integrable_of_hasCompactSupport hc.mul_right
  have hdiff : Integrable (fun w ↦ d w * (g w - 1)) ν :=
    (hd.mul (hg.sub continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have hEq : (fun w ↦ d w * g w - d w) = fun w ↦ d w * (g w - 1) := by
    funext w
    ring
  rw [← hOne,← integral_sub hgi hdi,hEq,← integral_const_mul]
  calc
    |∫ w, d w * (g w - 1) ∂ν| ≤ ∫ w, |d w * (g w - 1)| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := ν) (fun w ↦ d w * (g w - 1)))
    _ ≤ ∫ w, ε * |d w| ∂ν := by
      apply integral_mono_ae hdiff.abs (hdi.abs.const_mul ε)
      filter_upwards with w
      by_cases hw : w ∈ tsupport K.cutoff
      · rw [abs_mul,mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hSmall w hw) (abs_nonneg _)
      · have hz : d w = 0 := by simp [d,image_eq_zero_of_notMem_tsupport hw]
        simp [hz]

/-- At the two actual source cutoffs the two diagonal scaled phase
responses tend to one, with a bound in the original compact moments.
The cutoff plateaux, signs of directions and original δ are literal. -/
theorem left_cylindrical_patched_phase_error
    (K : InteriorPhaseTest E) (hξ : ContDiffOn ℝ ∞ ξ openStrip) (hδ : 0 ≤ δ)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w) ∂ν) = 1)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2*R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P ℓ) Q)
    (hV : (fun z ↦ (v.val z).1) =ᵐ[ν] fun z ↦ Real.exp (-δ*z.1) • ξ z)
    (hB : b.toFun = fun z ↦ threeStripSourceWeight ℓ 0 z.1 • e.symm.toContinuousLinearMap) :
    let u := stripWeightGauge 0 δ Q 4 (nativeFibrePatch 4 ℓ b v)
    |Real.exp (δ*ℓ) * K.sourceFunctional hδ ℓ e u - 1| ≤
      (δ/ℓ) * ∫ w, |K.cutoff w * K.covector (ξ w)| ∂ν := by
  dsimp only
  have hp (z : Point) (hz : z+(ℓ,0) ∈ tsupport K.cutoff) : b.toFun z = e.symm.toContinuousLinearMap := by
    have hz' := hK (z+(ℓ,0)) hz
    change |z.1+ℓ| ≤ R at hz'
    simp only [hB,(sourceCutoffs_left_window hℓ hR hz').1,one_smul]
  have hRead := scaled_phase_of_cylindrical_patchedOrbit v ξ (-δ) hV hδ K ℓ e b hp
  rw [abs_of_pos hℓ] at hRead
  rw [hRead]
  exact cylindrical_phaseWeightedMoment_error ξ K hξ hOne (by fun_prop) (div_nonneg hδ hℓ.le)
    (fun w hw ↦ left_diagonal_phase_factor_bound δ hδ hℓ hR (hK w hw))

theorem right_cylindrical_patched_phase_error
    (K : InteriorPhaseTest E) (hξ : ContDiffOn ℝ ∞ ξ openStrip) (hδ : 0 ≤ δ)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w) ∂ν) = 1)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2*R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P (-ℓ)) Q)
    (hV : (fun z ↦ (v.val z).1) =ᵐ[ν] fun z ↦ Real.exp (δ*z.1) • ξ z)
    (hB : b.toFun = fun z ↦ threeStripSourceWeight ℓ 2 z.1 • e.symm.toContinuousLinearMap) :
    let u := stripWeightGauge 0 δ Q 4 (nativeFibrePatch 4 (-ℓ) b v)
    |Real.exp (δ*ℓ) * K.sourceFunctional hδ (-ℓ) e u - 1| ≤
      (δ/ℓ) * ∫ w, |K.cutoff w * K.covector (ξ w)| ∂ν := by
  dsimp only
  have hp (z : Point) (hz : z+(-ℓ,0) ∈ tsupport K.cutoff) : b.toFun z = e.symm.toContinuousLinearMap := by
    have hz' := hK (z+(-ℓ,0)) hz
    change |z.1+-ℓ| ≤ R at hz'
    rw [← sub_eq_add_neg] at hz'
    simp only [hB,(sourceCutoffs_right_window hℓ hR hz').1,one_smul]
  have hRead := scaled_phase_of_cylindrical_patchedOrbit v ξ δ hV hδ K (-ℓ) e b hp
  rw [abs_neg,abs_of_pos hℓ] at hRead
  rw [hRead]
  exact cylindrical_phaseWeightedMoment_error ξ K hξ hOne (by fun_prop) (div_nonneg hδ hℓ.le)
    (fun w hw ↦ by
      simpa only [sub_neg_eq_add] using right_diagonal_phase_factor_bound δ hδ hℓ hR (hK w hw))


/-- The two approximate kernel columns are exactly the original two
directional translation orbits, patched through the same actual source
maps as the right inverse. Both crossed physical phases vanish exactly,
and the two diagonal phase errors are O(1/ℓ). -/
theorem exists_actual_cylindrical_phaseColumns
    (PL PR : Bool → ℝ → Submodule ℝ E) (M₀ NL NR : Lp (E × E × E →L[ℝ] E) ∞ ν)
    (hA : ∀ᵐ z ∂ν, ∀ x : E, M₀ z (0,x,0) = x)
    (l : StripW1p 0 PL 4) (r : StripW1p 0 PR 4)
    (ξL ξR : Point → E) (hξL : ContDiffOn ℝ ∞ ξL openStrip) (hξR : ContDiffOn ℝ ∞ ξR openStrip)
    (hL : (fun z ↦ (l.val z).1) =ᵐ[ν] fun z ↦ Real.exp (-δ*z.1) • ξL z)
    (hR : (fun z ↦ (r.val z).1) =ᵐ[ν] fun z ↦ Real.exp (δ*z.1) • ξR z)
    (hl : stripJetOperator 0 PL 4 NL l = 0) (hr : stripJetOperator 0 PR 4 NR r = 0)
    (KL KR : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (hKL : (∫ w, KL.cutoff w * KL.covector (ξL w) ∂ν) = 1)
    (hKR : (∫ w, KR.cutoff w * KR.covector (ξR w) ∂ν) = 1)
    {ℓ R K η : ℝ} (hℓ : 0 < ℓ) (hWindow : 2*R ≤ ℓ) (hη : 0 ≤ η)
    (hSuppL : ∀ w ∈ tsupport KL.cutoff, |w.1| ≤ R)
    (hSuppR : ∀ w ∈ tsupport KR.cutoff, |w.1| ≤ R)
    (eL eR : E ≃L[ℝ] E)
    (bL : StripFibreMap (shiftedStripPlanes PL ℓ) Q)
    (bR : StripFibreMap (shiftedStripPlanes PR (-ℓ)) Q)
    (hBL : bL.toFun = fun z ↦ threeStripSourceWeight ℓ 0 z.1 • eL.symm.toContinuousLinearMap)
    (hBR : bR.toFun = fun z ↦ threeStripSourceWeight ℓ 2 z.1 • eR.symm.toContinuousLinearMap)
    (hNormL : ‖nativeFibrePatch 4 ℓ bL‖ ≤ K)
    (hNormR : ‖nativeFibrePatch 4 (-ℓ) bR‖ ≤ K)
    (hDefectL : ∀ᵐ z ∂ν,
      ‖(stripSmoothWeightSpliceSymbol M₀ δ z).comp (stripFibreJetField bL.toFun z) -
        (bL.toFun z).comp (NL (z+(ℓ,0)))‖ ≤ η)
    (hDefectR : ∀ᵐ z ∂ν,
      ‖(stripSmoothWeightSpliceSymbol M₀ δ z).comp (stripFibreJetField bR.toFun z) -
        (bR.toFun z).comp (NR (z+(-ℓ,0)))‖ ≤ η) :
    let Λ := cylindricalPhysicalPhase (planes := Q) KL KR hδ ℓ eL eR
    let D := stripJetOperator δ Q 4 M₀
    let mL := ∫ w, |KL.cutoff w * KL.covector (ξL w)| ∂ν
    let mR := ∫ w, |KR.cutoff w * KR.covector (ξR w)| ∂ν
    ∃ U : Point →L[ℝ] StripW1p δ Q 4,
      ‖U‖ ≤ (Real.exp (|δ|)*(1+|δ|))*K*(‖l‖+‖r‖) ∧
      ‖D.comp U‖ ≤ Real.exp (|δ|)*(η*(‖l‖+‖r‖)) ∧
      ‖Λ.comp U - ContinuousLinearMap.id ℝ Point‖ ≤ (δ/ℓ)*(mL+mR) := by
  intro Λ D mL mR
  let G := stripWeightGauge 0 δ Q 4
  let wL := G (nativeFibrePatch 4 ℓ bL l)
  let wR := G (nativeFibrePatch 4 (-ℓ) bR r)
  let U := physicalTwoColumns wL wR
  have hG : ‖G.toContinuousLinearMap‖ ≤ Real.exp (|δ|)*(1+|δ|) := by
    simpa only [zero_sub,abs_neg] using norm_stripWeightGauge_le 0 δ Q 4
  have hNC (P : Bool → ℝ → Submodule ℝ E) (a : ℝ) (b : StripFibreMap (shiftedStripPlanes P a) Q)
      (x : StripW1p 0 P 4) (hx : ‖nativeFibrePatch 4 a b‖ ≤ K) :
      ‖G (nativeFibrePatch 4 a b x)‖ ≤ (Real.exp (|δ|)*(1+|δ|))*(K*‖x‖) :=
    (G.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul hG (((nativeFibrePatch 4 a b).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (norm_nonneg _) (by positivity))
  refine ⟨U,?_,?_,?_⟩
  · exact (norm_physicalTwoColumns_le wL wR).trans
      ((add_le_add (hNC PL ℓ bL l hNormL) (hNC PR (-ℓ) bR r hNormR)).trans_eq (by ring))
  · exact (norm_comp_physicalTwoColumns_le D wL wR).trans
      ((add_le_add (norm_cylindrical_patchedOrbit_residual l ℓ bL M₀ NL hA hη hDefectL hl)
        (norm_cylindrical_patchedOrbit_residual r (-ℓ) bR M₀ NR hA hη hDefectR hr)).trans_eq (by ring))
  · have hmL : 0 ≤ mL := integral_nonneg (fun _ ↦ abs_nonneg _)
    have hmR : 0 ≤ mR := integral_nonneg (fun _ ↦ abs_nonneg _)
    have hδℓ := div_nonneg hδ hℓ.le
    let A₀ := Real.exp (δ*ℓ) • KL.sourceFunctional (planes := Q) hδ ℓ eL
    let A₁ := Real.exp (δ*ℓ) • KR.sourceFunctional (planes := Q) hδ (-ℓ) eR
    have hΛ : Λ = A₀.prod A₁ := by simp only [Λ,cylindricalPhysicalPhase,abs_of_pos hℓ,A₀,A₁]
    rw [hΛ]
    apply norm_physicalTwoColumns_phase_error_le _ _ _ _ (mul_nonneg hδℓ (add_nonneg hmL hmR))
    · exact (left_cylindrical_patched_phase_error l ξL KL hξL hδ hKL hℓ hWindow hSuppL eL bL hL hBL).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hmR) hδℓ)
    · exact (right_cylindrical_patched_phase_error r ξR KR hξR hδ hKR hℓ hWindow hSuppR eR bR hR hBR).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmL) hδℓ)
    · have hCross : KR.sourceFunctional hδ (-ℓ) eR wL = 0 := by
        apply crossed_phase_of_cylindrical_patchedOrbit_zero l ξL (-δ) hL hδ KR ℓ (-ℓ) eR bL
        intro z hz
        have hSupp := hSuppR (z+(-ℓ,0)) hz
        change |z.1+-ℓ| ≤ R at hSupp
        rw [← sub_eq_add_neg] at hSupp
        simp only [hBL,(sourceCutoffs_right_window hℓ hWindow hSupp).2,zero_smul]
      change Real.exp (δ*ℓ) • KR.sourceFunctional hδ (-ℓ) eR wL = 0
      rw [hCross,smul_zero]
    · have hCross : KL.sourceFunctional hδ ℓ eL wR = 0 := by
        apply crossed_phase_of_cylindrical_patchedOrbit_zero r ξR δ hR hδ KL (-ℓ) ℓ eL bR
        intro z hz
        have hSupp := hSuppL (z+(ℓ,0)) hz
        change |z.1+ℓ| ≤ R at hSupp
        simp only [hBR,(sourceCutoffs_left_window hℓ hWindow hSupp).2,zero_smul]
      change Real.exp (δ*ℓ) • KL.sourceFunctional hδ ℓ eL wR = 0
      rw [hCross,smul_zero]

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_patchedOrbit_value_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_patchedOrbit_value_ae

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.scaled_phase_of_cylindrical_patchedOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.scaled_phase_of_cylindrical_patchedOrbit

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.crossed_phase_of_cylindrical_patchedOrbit_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.crossed_phase_of_cylindrical_patchedOrbit_zero

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.norm_cylindrical_patchedOrbit_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.norm_cylindrical_patchedOrbit_residual

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_phaseWeightedMoment_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_phaseWeightedMoment_error

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.left_cylindrical_patched_phase_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.left_cylindrical_patched_phase_error

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.right_cylindrical_patched_phase_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.right_cylindrical_patched_phase_error

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_actual_cylindrical_phaseColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_actual_cylindrical_phaseColumns
