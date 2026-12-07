module

public import JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndSplice
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndReference
import all JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Native.BlockF2TwoTailCover
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Native.BlockF2FibreTransport

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
The actual timed stationary limiting operators give both directional end
models at the original absolute weight. Scalar shifting preserves every
actual fibre commutator and all moving boundary planes.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "Point" => (ℝ × ℝ)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Jet" V:max => (V × V × V)
local notation "Symbol" V:max => (Jet V →L[ℝ] V)
local notation "PlaneField" V:max => (Bool → ℝ → Submodule ℝ V)
local instance directionalFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section TimeEndFrame

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "JetV" => (V × V × V)
local notation "SymbolV" => (JetV →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b:max => (ite (b = true) (atTop : Filter ℝ) atBot)

omit [FiniteDimensional ℝ V] in
/-- Keep the entire signed shift while extending the true timed reference
by the actual overlap principal. No autonomous angular coefficient is used
and the spectral test is exactly the directional operator at weight zero. -/
theorem exists_directional_timeEndReference [CompleteSpace V]
    (out : Bool) (start a : ℝ) (P : Planes) (J₀ J : Point → (V →L[ℝ] V)) (M₀ : Lp SymbolV ∞ ν)
    (hM₀ : ∀ᵐ z ∂ν, ∀ q : JetV, M₀ z q = q.2.1 + J₀ z q.2.2)
    (h₀ : ContinuousOn J₀ openStrip)
    (hJ : ContinuousOn J {q | q ∈ openStrip ∧ start < signedStripTailLength out q})
    (h₀b : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖J₀ z‖ ≤ L)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, start < signedStripTailLength out z → ‖J z‖ ≤ L)
    (hClose : ∀ ε > (0 : ℝ), ∃ L : ℝ, ∀ q ∈ openStrip,
      L < signedStripTailLength out q → ‖J q - J₀ q‖ ≤ ε)
    (hInv : (stripJetOperator 0 P 4 (stripDirectionalSymbol M₀ a)).IsInvertible) :
    ∃ (R : ℝ) (K : Point → (V →L[ℝ] V)) (M : Lp SymbolV ∞ ν), start < R ∧
      ContinuousOn K openStrip ∧ (∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖K z‖ ≤ L) ∧
      (∀ z, R < signedStripTailLength out z → K z = J z) ∧
      (∀ᵐ z ∂ν, ∀ q : JetV, M z q = q.2.1 + K z q.2.2) ∧
      (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsInvertible := by
  let c : (V →L[ℝ] V) := (-a) • ContinuousLinearMap.id ℝ V
  let A₀ (z : Point) := stripCRJetCoefficient (J₀ z) c
  let A (z : Point) := stripCRJetCoefficient (J z) c
  have hA₀ : ContinuousOn A₀ openStrip :=
    (continuousOn_const.add (h₀.clm_comp continuousOn_const)).add continuousOn_const
  have hA : ContinuousOn A {q | q ∈ openStrip ∧ start < signedStripTailLength out q} :=
    (continuousOn_const.add (hJ.clm_comp continuousOn_const)).add continuousOn_const
  have ha : (stripDirectionalSymbol M₀ a : Point → SymbolV) =ᵐ[ν] A₀ := by
    filter_upwards [hM₀, stripDirectionalSymbol_ae M₀ a] with z h₀z hs
    apply ContinuousLinearMap.ext
    intro v
    rw [hs, h₀z]
    simp only [A₀, c, stripCRJetCoefficient_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [neg_smul, sub_eq_add_neg]
  have hClose' (ε : ℝ) (hε : 0 < ε) : ∃ L : ℝ, ∀ q ∈ openStrip,
      L < signedStripTailLength out q → ‖A q - A₀ q‖ ≤ ε := by
    obtain ⟨L, hL⟩ := hClose ε hε
    refine ⟨L, fun q hq hdepth ↦ ?_⟩
    have hCancel :
        A q - A₀ q = stripCRJetCoefficient (J q) 0 - stripCRJetCoefficient (J₀ q) 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [A, A₀, sub_apply, stripCRJetCoefficient_apply, zero_apply, add_zero]
      abel
    rw [hCancel]
    exact (norm_fixedBoundary_principalSymbol_sub_le _ _).trans (hL q hq hdepth)
  obtain ⟨R, hR, N, hN, hInvN⟩ := exists_cobordismFixedBoundary_invertible_timeEndSplice
    out start 0 P A₀ A (stripDirectionalSymbol M₀ a) ha hA₀ hA hClose' hInv
  let M := stripDirectionalSymbol N (-a)
  have hInvM : (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsInvertible := by
    have hCancel : stripDirectionalSymbol M a = N := by
      simpa only [M, neg_neg] using stripDirectionalSymbol_neg_cancel N (-a)
    rw [hCancel]
    exact hInvN
  let K (z : Point) := J₀ z + stripTailModelCutoff out R z • (J z - J₀ z)
  have hRs : start < R := by linarith
  refine ⟨R + 1, K, M, by linarith,
    continuousOn_fixedBoundary_principalSplice out start R hRs J₀ J h₀ hJ, ?_, ?_, ?_, hInvM⟩
  · obtain ⟨L₀, hL₀, H₀⟩ := h₀b
    obtain ⟨L₁, hL₁, H₁⟩ := hJb
    refine ⟨L₀ + (L₁ + L₀), by positivity, ?_⟩
    intro z hz
    by_cases h : signedStripTailLength out z ≤ R
    · simpa [K, stripTailModelCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)] using
        (H₀ z hz).trans (le_add_of_nonneg_right (add_nonneg hL₁ hL₀))
    · have hdepth := hRs.trans (lt_of_not_ge h)
      apply (norm_add_le _ _).trans (add_le_add (H₀ z hz) ?_)
      rw [norm_smul, Real.norm_eq_abs, stripTailModelCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        ((norm_sub_le _ _).trans (add_le_add (H₁ z hz hdepth) (H₀ z hz)))
  · intro z hz
    dsimp [K]
    rw [stripTailModelCutoff, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    abel
  · filter_upwards [hN, stripDirectionalSymbol_ae N (-a)] with z hz hUnshift
    intro v
    change stripDirectionalSymbol N (-a) z v = _
    rw [hUnshift, hz]
    have hSplice :
        cobordismFixedBoundary_timeEndSplice out R A₀ A z v =
          (cobordismFixedBoundary_timeEndSplice out R
            (fun q ↦ stripCRJetCoefficient (J₀ q) 0)
            (fun q ↦ stripCRJetCoefficient (J q) 0) z) v + c v.1 := by
      simp only [cobordismFixedBoundary_timeEndSplice, A₀, A, stripCRJetCoefficient_apply,
        add_apply, smul_apply, sub_apply, zero_apply, add_zero]
      rw [show v.2.1 + J z v.2.2 + c v.1 - (v.2.1 + J₀ z v.2.2 + c v.1) =
        v.2.1 + J z v.2.2 - (v.2.1 + J₀ z v.2.2) by abel]
      abel
    rw [hSplice, fixedBoundary_splice_principalSymbol]
    simp only [K, c, smul_apply, ContinuousLinearMap.id_apply, add_sub_cancel_right]


/-- The actual two moving traces and full timed limiting principal on one signed end. -/
structure CylindricalDirectionalTimeEndFrame (positive : Bool) (a r : ℝ)
    (P : Planes) (J : Point → (V →L[ℝ] V)) where
  depth : ℝ
  planes : Planes
  principal : Point → (V →L[ℝ] V)
  principalContinuous : ContinuousOn principal openStrip
  principalBound : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖principal z‖ ≤ L
  symbol : Lp SymbolV ∞ ν
  symbolExact : ∀ᵐ z ∂ν, ∀ q : JetV, symbol z q = q.2.1 + principal z q.2.2
  directionalInvertible : (stripJetOperator 0 planes 4 (stripDirectionalSymbol symbol a)).IsInvertible
  intoModel : Point → (V →L[ℝ] V)
  outOfModel : Point → (V →L[ℝ] V)
  intoSmooth : ContDiffOn ℝ ∞ intoModel ({z | depth < signedStripTailLength (!positive) z} ∩ closedStrip)
  outSmooth : ContDiffOn ℝ ∞ outOfModel ({z | depth < signedStripTailLength (!positive) z} ∩ closedStrip)
  inverse : ∀ z ∈ ({z | depth < signedStripTailLength (!positive) z} ∩ closedStrip),
    LeftInverse (outOfModel z) (intoModel z) ∧ RightInverse (outOfModel z) (intoModel z)
  intertwines : ∀ z ∈ ({z | depth < signedStripTailLength (!positive) z} ∩ closedStrip), ∀ v,
    principal z (intoModel z v) = intoModel z (J z v)
  intoPlanes : ∀ s,
    (depth < signedStripTailLength (!positive) (s,0) → MapsTo (intoModel (s,0)) (P false s) (planes false s)) ∧
    (depth < signedStripTailLength (!positive) (s,1) → MapsTo (intoModel (s,1)) (P true s) (planes true s))
  outPlanes : ∀ s,
    (depth < signedStripTailLength (!positive) (s,0) → MapsTo (outOfModel (s,0)) (planes false s) (P false s)) ∧
    (depth < signedStripTailLength (!positive) (s,1) → MapsTo (outOfModel (s,1)) (planes true s) (P true s))
  frameBound : ∃ B ≥ (0 : ℝ), ∀ z ∈ ({z | depth < signedStripTailLength (!positive) z} ∩ openStrip),
    ‖intoModel z‖ ≤ B ∧ ‖outOfModel z‖ ≤ B
  jetBound : ∃ C ≥ (0 : ℝ), ∀ z ∈ ({z | depth < signedStripTailLength (!positive) z} ∩ openStrip),
    ‖fderiv ℝ intoModel z‖ ≤ C * Real.exp (-r * |z.1|) ∧
    ‖fderiv ℝ outOfModel z‖ ≤ C * Real.exp (-r * |z.1|)

/-- The native angular fibre readout, preserving original traces, with a directional reference. -/
theorem exists_cylindrical_directional_timeEndFrame
    (positive : Bool) (a : ℝ) {r : ℝ} (hr : 0 < r)
    (P Q : Planes) (J J₀ : Point → (V →L[ℝ] V))
    (Proj : Bool → ℝ → (V →L[ℝ] V)) (ProjZero : Bool → (V →L[ℝ] V))
    (hP : ∀ b s, (Proj b s).range = P b s) (hQ : ∀ b s, (ProjZero b).range = Q b s)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v) (hQi : ∀ b v, ProjZero b (ProjZero b v) = ProjZero b v)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hRate : ∀ b, ∃ C > (0 : ℝ), ∀ᶠ s in tail positive,
      ‖Proj b s - ProjZero b‖ + ‖deriv (Proj b) s‖ ≤ C * Real.exp (-r * |s|))
    (hJ : ContinuousOn J openStrip) (hJ₀ : ContinuousOn J₀ openStrip)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖J z‖ ≤ L)
    (hJ₀b : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖J₀ z‖ ≤ L)
    (hCoeff : ∀ ε > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖J (s,t) - J₀ (s,t)‖ ≤ ε)
    (M₀ : Lp SymbolV ∞ ν)
    (hM₀ : ∀ᵐ z ∂ν, ∀ q : JetV, M₀ z q = q.2.1 + J₀ z q.2.2)
    (hMInv : (stripJetOperator 0 Q 4 (stripDirectionalSymbol M₀ a)).IsInvertible) :
    ∃ F : CylindricalDirectionalTimeEndFrame positive a r P J, F.planes = Q := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨C₀, hC₀, hR₀⟩ := hRate false
  obtain ⟨C₁, hC₁, hR₁⟩ := hRate true
  obtain ⟨A, B, C, hC, hA, hB, hFrame⟩ := exists_cobordismFixedBoundary_traceAngularGauge
    (Proj false) (Proj true) (ProjZero false) (ProjZero true) (hProj false) (hProj true)
    (hQi false) (hQi true) (hPi false) (hPi true) positive hr hC₀ hC₁ hR₀ hR₁
  obtain ⟨L, hL, hJL⟩ := hJb
  obtain ⟨L₀, hL₀, hJ₀L⟩ := hJ₀b
  have hExp := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
  have hS : ∀ᶠ s in tail positive, C * Real.exp (-r * |s|) ≤ 1 := by
    have H := hExp.const_mul C
    rw [mul_zero] at H
    exact H.eventually (Iic_mem_nhds one_pos)
  have hBoth := hFrame.and hS
  obtain ⟨start, hStart⟩ := exists_cobordismFixedBoundary_depth_of_eventually positive _ hBoth
  let U₀ : Set Point := {z | start < signedStripTailLength (!positive) z}
  let K (z : Point) := A z * J z * B z
  have hBs : ContDiffOn ℝ ∞ B (U₀ ∩ closedStrip) := fun z hz ↦
    ((hStart z hz.1).1.2.2.2.2 z.2 hz.2).2.1.contDiffWithinAt
  have hK : ContinuousOn K {q | q ∈ openStrip ∧ start < signedStripTailLength (!positive) q} := by
    let O : Set Point := {q | q ∈ openStrip ∧ start < signedStripTailLength (!positive) q}
    have hJ' : ContinuousOn J O := hJ.mono (fun _ hz ↦ hz.1)
    have hB' : ContinuousOn B O := hBs.continuousOn.mono (fun _ hz ↦ ⟨hz.2, Ioo_subset_Icc_self hz.1⟩)
    exact (hA.continuous.continuousOn.mul hJ').mul hB'
  have hABb (z : Point) (hz : z ∈ U₀ ∩ openStrip) : ‖A z‖ ≤ 2 ∧ ‖B z‖ ≤ 2 := by
    have H := hStart z hz.1
    have H₁ := H.1.2.2.2.2 z.2 (Ioo_subset_Icc_self hz.2)
    have hId : ‖(1 : (V →L[ℝ] V))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have near (X : (V →L[ℝ] V)) (hX : ‖X - 1‖ ≤ 1) : ‖X‖ ≤ 2 := by
      calc
        ‖X‖ = ‖(X - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖X - 1‖ + ‖(1 : (V →L[ℝ] V))‖ := norm_add_le _ _
        _ ≤ 2 := by linarith
    exact ⟨near _ (((le_add_of_nonneg_right (fderivWithin ℝ A closedStrip z).opNorm_nonneg).trans H₁.2.2.1).trans H.2),
      near _ (((le_add_of_nonneg_right (fderivWithin ℝ B closedStrip z).opNorm_nonneg).trans H₁.2.2.2).trans H.2)⟩
  have hKb : ∃ L' ≥ (0 : ℝ), ∀ z ∈ openStrip, start < signedStripTailLength (!positive) z → ‖K z‖ ≤ L' := by
    refine ⟨4 * L, by positivity, ?_⟩
    intro z hz hdepth
    obtain ⟨hAz, hBz⟩ := hABb z ⟨hdepth, hz⟩
    calc
      _ ≤ (‖A z‖ * ‖J z‖) * ‖B z‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (2 * L) * 2 := mul_le_mul
        (mul_le_mul hAz (hJL z hz) (norm_nonneg _) (by norm_num)) hBz (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hClose (ε : ℝ) (hε : 0 < ε) : ∃ L' : ℝ, ∀ z ∈ openStrip,
      L' < signedStripTailLength (!positive) z → ‖K z - J₀ z‖ ≤ ε := by
    have hExp' := hExp.const_mul (3 * L₀ * C)
    rw [mul_zero] at hExp'
    have hSmall := hExp'.eventually (Iic_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
    obtain ⟨R, hR⟩ := exists_cobordismFixedBoundary_depth_of_eventually positive _
      ((hCoeff (ε / 8) (by positivity)).and hSmall)
    refine ⟨max start R, ?_⟩
    intro z hz hdepth
    have hs := (le_max_left _ _).trans_lt hdepth
    have H := hStart z hs
    have H₁ := H.1.2.2.2.2 z.2 (Ioo_subset_Icc_self hz)
    have H₂ := hR z ((le_max_right _ _).trans_lt hdepth)
    obtain ⟨hAz, hBz⟩ := hABb z ⟨hs, hz⟩
    have He := fixedBoundary_conj_close (A z) (B z) (J z) (J₀ z) _ L₀ (ε / 8)
      (mul_nonneg hC.le (Real.exp_nonneg _)) hL₀ (by positivity) hAz hBz (hJ₀L z hz)
      ((le_add_of_nonneg_right (fderivWithin ℝ A closedStrip z).opNorm_nonneg).trans H₁.2.2.1)
      ((le_add_of_nonneg_right (fderivWithin ℝ B closedStrip z).opNorm_nonneg).trans H₁.2.2.2) (H₂.1 z.2 hz)
    exact He.trans (by rw [← mul_assoc]; linarith only [H₂.2])
  obtain ⟨R, J', M, hR, hJ', hJ'b, hFar, hM, hMinv⟩ :=
    exists_directional_timeEndReference (!positive) start a Q J₀ K M₀ hM₀
      hJ₀ hK ⟨L₀, hL₀, hJ₀L⟩ hKb hClose hMInv
  let U : Set Point := {z | R < signedStripTailLength (!positive) z}
  have hSub : U ⊆ U₀ := fun _ hz ↦ hR.trans hz
  have hInverse (z : Point) (hz : z ∈ U ∩ closedStrip) :
      LeftInverse (B z) (A z) ∧ RightInverse (B z) (A z) := by
    have hI := ((hStart z (hSub hz.1)).1.2.2.2.2 z.2 hz.2).1
    rw [hB]
    exact ⟨hI.inverse_apply_self, hI.self_apply_inverse⟩
  refine ⟨{
    depth := R, planes := Q, principal := J', principalContinuous := hJ', principalBound := hJ'b,
    symbol := M, symbolExact := hM, directionalInvertible := hMinv, intoModel := A, outOfModel := B,
    intoSmooth := hA.contDiffOn, outSmooth := hBs.mono (inter_subset_inter_left _ hSub),
    inverse := hInverse, intertwines := ?_, intoPlanes := ?_, outPlanes := ?_,
    frameBound := ⟨2, by norm_num, fun z hz ↦ hABb z ⟨hSub hz.1, hz.2⟩⟩,
    jetBound := ?_ }, rfl⟩
  · intro z hz v
    rw [hFar z hz.1]
    change A z (J z (B z (A z v))) = A z (J z v)
    rw [(hInverse z hz).1 v]
  · intro s
    constructor <;> intro H
    · rw [← hP, ← hQ]; exact (hStart (s,0) (hSub H)).1.1
    · rw [← hP, ← hQ]; exact (hStart (s,1) (hSub H)).1.2.2.1
  · intro s
    constructor <;> intro H
    · rw [← hP, ← hQ]; exact (hStart (s,0) (hSub H)).1.2.1
    · rw [← hP, ← hQ]; exact (hStart (s,1) (hSub H)).1.2.2.2.1
  · refine ⟨C, hC.le, fun z hz ↦ ?_⟩
    have hNear : closedStrip ∈ 𝓝 z := mem_of_superset
      ((isOpen_Ioo.preimage continuous_snd : IsOpen openStrip).mem_nhds hz.2) (fun _ hv ↦ Ioo_subset_Icc_self hv)
    have H := ((hStart z (hSub hz.1)).1.2.2.2.2 z.2 (Ioo_subset_Icc_self hz.2)).2.2
    rw [fderivWithin_of_mem_nhds hNear, fderivWithin_of_mem_nhds hNear] at H
    exact ⟨(le_add_of_nonneg_left (A z - 1).opNorm_nonneg).trans H.1,
      (le_add_of_nonneg_left (B z - 1).opNorm_nonneg).trans H.2⟩


end TimeEndFrame

end JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

/-- info: 'JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.exists_directional_timeEndReference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.exists_directional_timeEndReference

/-- info: 'JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.exists_cylindrical_directional_timeEndFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.exists_cylindrical_directional_timeEndFrame
