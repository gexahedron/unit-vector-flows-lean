module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedEnd
import all JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedEnd
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmShiftFrame
import all JainFirst.GluingSpliceSpectral
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndInverse
public import JainFirst.Native.StripAnalysis.FibreGaugeConjugacy
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
public import JainFirst.Native.BlockF2FibreFieldBounds
import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Geometry.Symplectic.Lagrangian.Constructions

/-! Invertibility for each signed asymptotic end on the literal completed
native strip, at an arbitrary supplied shift inside the old end gap. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open NativeInterface.V2 Native.StripAnalysis StripGluing
open Native.Slice.Block (stripFibreJetField stripFibreJetField_apply
  memLp_top_stripFibreJetField_of_bound)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Width" => Icc (0 : ℝ) 1
local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance continuationClosedWidth_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- An absolutely smooth flow on the closed width does not require the
original ACS to extend smoothly through the two end times. -/
private theorem contDiffOn_shiftForward_width
    (J : ℝ → AlmostComplexStructure V) (a : ℝ)
    (hc : Continuous (shiftGenerator J a))
    (hc' : ContDiffOn ℝ ∞ (shiftGenerator J a) Width) :
    ContDiffOn ℝ ∞ (shiftForward J a) Width := by
  let T := shiftForward J a
  let C := shiftGenerator J a
  have hD (t : ℝ) : HasDerivAt T (C t * T t) t := hasDerivAt_dysonSeriesLeft hc t
  have h : UniqueDiffOn ℝ Width := uniqueDiffOn_Icc_zero_one
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr
      (continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_derivWithin (n := (n : ℕ∞ω)) h).2
      ⟨fun t _ ↦ (hD t).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((hc'.of_le (by simp)).mul ih).congr
      (fun t ht ↦ (hD t).hasDerivWithinAt.derivWithin (h t ht))

private theorem contDiffOn_shiftInverse_width
    (J : ℝ → AlmostComplexStructure V) (a : ℝ)
    (hc : Continuous (shiftGenerator J a))
    (hc' : ContDiffOn ℝ ∞ (shiftGenerator J a) Width) :
    ContDiffOn ℝ ∞ (shiftInverse J a) Width := by
  let T := shiftInverse J a
  let C := -(shiftGenerator J a)
  have hD (t : ℝ) : HasDerivAt T (T t * C t) t := hasDerivAt_dysonSeries hc.neg t
  have h : UniqueDiffOn ℝ Width := uniqueDiffOn_Icc_zero_one
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr
      (continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_derivWithin (n := (n : ℕ∞ω)) h).2
      ⟨fun t _ ↦ (hD t).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih.mul (hc'.neg.of_le (by simp))).congr
      (fun t ht ↦ (hD t).hasDerivWithinAt.derivWithin (h t ht))

private def timeFibreMap_width
    (T : ℝ → V →L[ℝ] V) (hT : ContDiffOn ℝ ∞ T Width)
    (P Q : Planes) (hP : ∀ s, MapsTo (T 0) (P false s) (Q false s) ∧
      MapsTo (T 1) (P true s) (Q true s)) : StripFibreMap P Q := by
  let A (z : Point) := T z.2
  have hA : ContDiffOn ℝ ∞ A Floer.closedStrip :=
    hT.comp contDiff_snd.contDiffOn (fun _ hz ↦ hz)
  have hAO : ContDiffOn ℝ 1 A Floer.openStrip :=
    (hA.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  let boundK := isCompact_Icc.exists_bound_of_continuousOn
    (hT.continuousOn_fderivWithin uniqueDiffOn_Icc_zero_one (by simp))
  let boundB := isCompact_Icc.exists_bound_of_continuousOn hT.continuousOn
  let K := boundK.choose
  let B := boundB.choose
  have hBD (z : Point) (hz : z ∈ Floer.openStrip) :
      ‖fderiv ℝ A z‖ ≤ ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ * K := by
    have hn : Width ∈ 𝓝 z.2 := Icc_mem_nhds hz.1 hz.2
    have hd := (hT.differentiableOn (by simp) _ (Ioo_subset_Icc_self hz)).differentiableAt hn
    have hcomp := (hd.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).fderiv
    simp only [Function.comp_def] at hcomp
    change ‖fderiv ℝ (fun z : Point ↦ T z.2) z‖ ≤ _
    rw [hcomp, ← fderivWithin_of_mem_nhds hn]
    simpa only [mul_comm] using (ContinuousLinearMap.opNorm_comp_le
      (fderivWithin ℝ T Width z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)).trans
        (mul_le_mul_of_nonneg_right (boundK.choose_spec z.2 (Ioo_subset_Icc_self hz)) (norm_nonneg _))
  refine ⟨A, hA, ?_, ?_, hP⟩
  · exact memLp_top_stripFibreJetField_of_bound A hAO
      (B + ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ * K) (fun z hz ↦
        add_le_add (boundB.choose_spec z.2 (Ioo_subset_Icc_self hz)) (hBD z hz))
  · exact memLp_top_of_bound (hAO.continuousOn.aestronglyMeasurable
      (isOpen_Ioo.preimage continuous_snd).measurableSet) B
      (Floer.openStrip_ae.mono fun z hz ↦ boundB.choose_spec z.2 (Ioo_subset_Icc_self hz))

/-- An end model with the recorded spectral gap is invertible at the exact
signed shift. The input symbol already reads the actual `J(t)` coefficient
in its symplectic frame and both actual fixed chord tangent planes. -/
theorem signedEnd_isInvertible_of_shiftTransverse_on_closedWidth
    (σ : SymplecticForm V) (J : ℝ → AlmostComplexStructure V)
    (hJ : ∀ t ∈ Width, σ.Compatible (J t))
    (hJC : Continuous (fun t ↦ (J t).toLinearMap.toContinuousLinearMap))
    (hJ' : ContDiffOn ℝ ∞ (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Width)
    {L₀ L₁ : Submodule ℝ V} (h₀ : σ.IsLagrangian L₀) (h₁ : σ.IsLagrangian L₁)
    {a : ℝ} (hTrans : TransverseChordPlanes (shiftGenerator J a) L₀ L₁)
    (M : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J z.2 q.2.2) :
    (stripJetOperator 0 (fun side (_ : ℝ) ↦ if side = true then L₁ else L₀) 4
      (stripDirectionalSymbol M a)).IsInvertible := by
  let c := shiftGenerator J a
  have hc : Continuous c := hJC.const_smul (-a)
  have hc' : ContDiffOn ℝ ∞ c Width := hJ'.const_smul (-a)
  let T := shiftForward J a
  let T' := shiftInverse J a
  let e (t : ℝ) := shiftEquiv J a hc t
  let U := L₁.comap (T 1).toLinearMap
  let P (side : Bool) (_ : ℝ) := if side = true then U else L₀
  let Q (side : Bool) (_ : ℝ) := if side = true then L₁ else L₀
  have hU : σ.IsLagrangian U := by
    have hEq : L₁.map (e 1).toLinearEquiv.symm.toLinearMap = U := by
      ext x
      change (∃ y ∈ L₁, T' 1 y = x) ↔ T 1 x ∈ L₁
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [shiftForward_inverse J a hc]
      · intro hx
        exact ⟨T 1 x, hx, shiftInverse_forward J a hc 1 x⟩
    have h' := h₁.map_transport (e := (e 1).toLinearEquiv.symm)
    rw [shiftForm_transport_inverse σ J a hc hJ 1 ⟨zero_le_one, le_rfl⟩, hEq] at h'
    exact h'
  have htrans : Disjoint L₀ U := hTrans
  let A (t : ℝ) := (J t).transport (e t).toLinearEquiv.symm
  have hA (t : ℝ) (ht : t ∈ Width) : σ.Compatible (A t) := by
    have h' := (hJ t ht).transport (e t).toLinearEquiv.symm
    rwa [shiftForm_transport_inverse σ J a hc hJ t ht] at h'
  have hT : ContDiffOn ℝ ∞ T Width := contDiffOn_shiftForward_width J a hc hc'
  have hT' : ContDiffOn ℝ ∞ T' Width := contDiffOn_shiftInverse_width J a hc hc'
  have hTd : Differentiable ℝ T :=
    fun t ↦ (hasDerivAt_dysonSeriesLeft hc t).differentiableAt
  have hAS : ContDiffOn ℝ ∞ (fun t ↦ (A t).toLinearMap.toContinuousLinearMap) Width := by
    have hEq : (fun t ↦ (A t).toLinearMap.toContinuousLinearMap) =
        fun t ↦ T' t * (J t).toLinearMap.toContinuousLinearMap * T t := by
      funext t
      ext x
      rfl
    rw [hEq]
    exact (hT'.mul hJ').mul hT
  obtain ⟨N, hN, ε, hε, hInv⟩ :=
    exists_cobordismFixedBoundary_timeEndInvertible σ A hA hAS.continuousOn h₀ hU htrans
  obtain ⟨I, hI⟩ := hInv 0 (by simpa using hε)
  have hFw (s : ℝ) : MapsTo (T 0) (P false s) (Q false s) ∧
      MapsTo (T 1) (P true s) (Q true s) := by
    constructor
    · intro x hx
      simpa [T, shiftForward, Q] using (show x ∈ L₀ from hx)
    · intro x hx
      exact hx
  have hInvP (s : ℝ) : MapsTo (T' 0) (Q false s) (P false s) ∧
      MapsTo (T' 1) (Q true s) (P true s) := by
    constructor
    · intro x hx
      simpa [T', shiftInverse, P] using (show x ∈ L₀ from hx)
    · intro x hx
      change T 1 (T' 1 x) ∈ L₁
      rwa [shiftForward_inverse J a hc]
  let F := timeFibreMap_width T hT P Q hFw
  let G := timeFibreMap_width T' hT' Q P hInvP
  have hGF : ∀ᵐ z ∂ν, ∀ v, G.toFun z (F.toFun z v) = v :=
    Eventually.of_forall fun z ↦ shiftInverse_forward J a hc z.2
  have hFG : ∀ᵐ z ∂ν, ∀ v, F.toFun z (G.toFun z v) = v :=
    Eventually.of_forall fun z ↦ shiftForward_inverse J a hc z.2
  have hRule : ∀ᵐ z ∂ν, ∀ q : Jet,
      stripDirectionalSymbol M a z (stripFibreJetField F.toFun z q) = F.toFun z (N z q) := by
    filter_upwards [stripDirectionalSymbol_ae M a, hM, hN] with z hDz hMz hNz
    intro q
    have hd := (hasDerivAt_dysonSeriesLeft hc z.2).deriv
    have hd' : deriv T z.2 = c z.2 * T z.2 := hd
    have hF : F.toFun = fun z : Point ↦ T z.2 := rfl
    have hConj (v : V) : T z.2 ((A z.2).toLinearMap.toContinuousLinearMap v) = J z.2 (T z.2 v) := by
      change T z.2 (T' z.2 (J z.2 (T z.2 v))) = _
      exact shiftForward_inverse J a hc z.2 _
    have hShift (v : V) : J z.2 ((c z.2 * T z.2) v) = a • T z.2 v := by
      change J z.2 (shiftGenerator J a z.2 (T z.2 v)) = _
      rw [shiftGenerator_apply, map_smul, (J z.2).apply_apply, smul_neg, neg_smul, neg_neg]
    rw [hDz, stripFibreJetField_apply, hMz, hNz, hF,
      fderiv_timeFibre T hTd, hd']
    have hs : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) = 0 := rfl
    have ht : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), (1 : ℝ)) = 1 := rfl
    simp only [ContinuousLinearMap.smulRight_apply, hs, ht, zero_smul, one_smul,
      zero_apply, add_zero, map_add, hConj, hShift]
    abel
  have hComp := stripJetOperator_intertwines_fibreMap 0 P Q 4 F N (stripDirectionalSymbol M a) hRule
  let X := F.sourceEquiv G hGF hFG 0 le_rfl 4
  let Y := F.targetEquiv G hGF hFG 4
  refine ⟨(X.symm.trans I).trans Y, ?_⟩
  ext1 q
  obtain ⟨v, rfl⟩ := X.surjective q
  have hq := DFunLike.congr_fun hComp v
  have hv := DFunLike.congr_fun hI v
  change Y (I (X.symm (X v))) = stripJetOperator 0 Q 4 (stripDirectionalSymbol M a) (X v)
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (congrArg Y hv).trans hq.symm

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
