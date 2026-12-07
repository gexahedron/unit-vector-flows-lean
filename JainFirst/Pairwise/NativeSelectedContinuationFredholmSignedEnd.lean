module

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
open scoped ContDiff ENNReal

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
local instance continuationSignedEnd_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem contDiff_shiftForward (J : ℝ → AlmostComplexStructure V) (a : ℝ)
    (hc : ContDiff ℝ ∞ (shiftGenerator J a)) : ContDiff ℝ ∞ (shiftForward J a) := by
  rw [contDiff_infty]
  intro n
  have hh : ContDiff ℝ (n : ℕ∞ω) (shiftGenerator J a) := hc.of_le (by simp)
  exact (contDiff_dysonSeriesLeft (n := n) hh).of_le (by exact_mod_cast n.le_succ)

private theorem contDiff_shiftInverse (J : ℝ → AlmostComplexStructure V) (a : ℝ)
    (hc : ContDiff ℝ ∞ (shiftGenerator J a)) : ContDiff ℝ ∞ (shiftInverse J a) := by
  let A := -(shiftGenerator J a)
  have hA : ContDiff ℝ ∞ A := hc.neg
  have hd (t : ℝ) : HasDerivAt (shiftInverse J a) (shiftInverse J a t * A t) t :=
    hasDerivAt_dysonSeries hA.continuous t
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ]
    refine (contDiff_succ_iff_deriv (n := (n : ℕ∞ω))).mpr
      ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
    rw [show deriv (shiftInverse J a) = fun t ↦ shiftInverse J a t * A t from
      funext fun t ↦ (hd t).deriv]
    exact ih.mul (hA.of_le (by simp))

omit [FiniteDimensional ℝ V] in
private theorem fderiv_timeFibre (T : ℝ → V →L[ℝ] V) (hT : Differentiable ℝ T) (z : Point) :
    fderiv ℝ (fun z : Point ↦ T z.2) z =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv T z.2) := by
  have hd : HasFDerivAt (fun z : Point ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hh := ((hT z.2).hasFDerivAt.comp z hd).fderiv
  simp only [Function.comp_def] at hh
  rw [hh]
  apply ContinuousLinearMap.ext
  intro w
  change fderiv ℝ T z.2 w.2 = w.2 • deriv T z.2
  calc
    _ = fderiv ℝ T z.2 (w.2 • (1 : ℝ)) := by simp
    _ = _ := by rw [map_smul]; rfl

private def timeFibreMap (T : ℝ → V →L[ℝ] V) (hT : ContDiff ℝ ∞ T)
    (P Q : Planes) (hP : ∀ s, MapsTo (T 0) (P false s) (Q false s) ∧
      MapsTo (T 1) (P true s) (Q true s)) : StripFibreMap P Q := by
  let A (z : Point) := T z.2
  have hd := hT.differentiable (by simp)
  have hA : ContDiff ℝ ∞ A := hT.comp contDiff_snd
  let boundK := isCompact_Icc.exists_bound_of_continuousOn
    ((hT.continuous_fderiv (by simp)).continuousOn :
      ContinuousOn (fderiv ℝ T) Width)
  let K := boundK.choose
  have hK := boundK.choose_spec
  let boundB := isCompact_Icc.exists_bound_of_continuousOn
    (hT.continuous.continuousOn : ContinuousOn T Width)
  let B := boundB.choose
  have hB := boundB.choose_spec
  have hBD (z : Point) (hz : z ∈ Floer.openStrip) :
      ‖fderiv ℝ A z‖ ≤ ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ * K := by
    have hcomp := ((hd z.2).hasFDerivAt.comp z
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).fderiv
    simp only [Function.comp_def] at hcomp
    change ‖fderiv ℝ (fun z : Point ↦ T z.2) z‖ ≤ _
    rw [hcomp]
    simpa only [mul_comm] using (ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ T z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)).trans
        (mul_le_mul_of_nonneg_right (hK z.2 (Ioo_subset_Icc_self hz)) (norm_nonneg _))
  refine ⟨A, hA.contDiffOn, ?_, ?_, hP⟩
  · exact memLp_top_stripFibreJetField_of_bound A (hA.of_le (by simp)).contDiffOn
      (B + ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ * K) (fun z hz ↦
        add_le_add (hB z.2 (Ioo_subset_Icc_self hz)) (hBD z hz))
  · exact memLp_top_of_bound hA.continuous.aestronglyMeasurable B
      (Floer.openStrip_ae.mono fun z hz ↦ hB z.2 (Ioo_subset_Icc_self hz))

private theorem shiftForm_transport_inverse (σ : SymplecticForm V)
    (J : ℝ → AlmostComplexStructure V) (a : ℝ) (hc : Continuous (shiftGenerator J a))
    (hJ : ∀ t ∈ Width, σ.Compatible (J t)) (t : ℝ) (ht : t ∈ Width) :
    σ.transport (shiftEquiv J a hc t).toLinearEquiv.symm = σ := by
  apply SymplecticForm.toBilinForm_injective
  ext x y
  change σ.transport (shiftEquiv J a hc t).toLinearEquiv.symm x y = σ x y
  rw [SymplecticForm.transport_apply]
  exact shiftForward_preserves_form J a σ hJ hc t ht x y

/-- An end model with the recorded spectral gap is invertible at the exact
signed shift. The input symbol already reads the actual `J(t)` coefficient
in its symplectic frame and both actual fixed chord tangent planes. -/
theorem signedEnd_isInvertible_of_shiftTransverse
    (σ : SymplecticForm V) (J : ℝ → AlmostComplexStructure V)
    (hJ : ∀ t ∈ Width, σ.Compatible (J t))
    (hJ' : ContDiff ℝ ∞ (fun t ↦ (J t).toLinearMap.toContinuousLinearMap))
    {L₀ L₁ : Submodule ℝ V} (h₀ : σ.IsLagrangian L₀) (h₁ : σ.IsLagrangian L₁)
    {a : ℝ} (hTrans : TransverseChordPlanes (shiftGenerator J a) L₀ L₁)
    (M : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J z.2 q.2.2) :
    (stripJetOperator 0 (fun side (_ : ℝ) ↦ if side = true then L₁ else L₀) 4
      (stripDirectionalSymbol M a)).IsInvertible := by
  let c := shiftGenerator J a
  have hc : ContDiff ℝ ∞ c := hJ'.const_smul (-a)
  let T := shiftForward J a
  let T' := shiftInverse J a
  let e (t : ℝ) := shiftEquiv J a hc.continuous t
  let U := L₁.comap (T 1).toLinearMap
  let P (side : Bool) (_ : ℝ) := if side = true then U else L₀
  let Q (side : Bool) (_ : ℝ) := if side = true then L₁ else L₀
  have hU : σ.IsLagrangian U := by
    have hEq : L₁.map (e 1).toLinearEquiv.symm.toLinearMap = U := by
      ext x
      change (∃ y ∈ L₁, T' 1 y = x) ↔ T 1 x ∈ L₁
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [shiftForward_inverse J a hc.continuous]
      · intro hx
        exact ⟨T 1 x, hx, shiftInverse_forward J a hc.continuous 1 x⟩
    have h' := h₁.map_transport (e := (e 1).toLinearEquiv.symm)
    rw [shiftForm_transport_inverse σ J a hc.continuous hJ 1 ⟨zero_le_one, le_rfl⟩, hEq] at h'
    exact h'
  have htrans : Disjoint L₀ U := hTrans
  let A (t : ℝ) := (J t).transport (e t).toLinearEquiv.symm
  have hA (t : ℝ) (ht : t ∈ Width) : σ.Compatible (A t) := by
    have h' := (hJ t ht).transport (e t).toLinearEquiv.symm
    rwa [shiftForm_transport_inverse σ J a hc.continuous hJ t ht] at h'
  have hT : ContDiff ℝ ∞ T := contDiff_shiftForward J a hc
  have hT' : ContDiff ℝ ∞ T' := contDiff_shiftInverse J a hc
  have hAS : ContDiff ℝ ∞ (fun t ↦ (A t).toLinearMap.toContinuousLinearMap) := by
    have hEq : (fun t ↦ (A t).toLinearMap.toContinuousLinearMap) =
        fun t ↦ T' t * (J t).toLinearMap.toContinuousLinearMap * T t := by
      funext t
      ext x
      rfl
    rw [hEq]
    exact (hT'.mul hJ').mul hT
  obtain ⟨N, hN, ε, hε, hInv⟩ :=
    exists_cobordismFixedBoundary_timeEndInvertible σ A hA hAS.continuous.continuousOn h₀ hU htrans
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
      rwa [shiftForward_inverse J a hc.continuous]
  let F := timeFibreMap T hT P Q hFw
  let G := timeFibreMap T' hT' Q P hInvP
  have hGF : ∀ᵐ z ∂ν, ∀ v, G.toFun z (F.toFun z v) = v :=
    Eventually.of_forall fun z ↦ shiftInverse_forward J a hc.continuous z.2
  have hFG : ∀ᵐ z ∂ν, ∀ v, F.toFun z (G.toFun z v) = v :=
    Eventually.of_forall fun z ↦ shiftForward_inverse J a hc.continuous z.2
  have hRule : ∀ᵐ z ∂ν, ∀ q : Jet,
      stripDirectionalSymbol M a z (stripFibreJetField F.toFun z q) = F.toFun z (N z q) := by
    filter_upwards [stripDirectionalSymbol_ae M a, hM, hN] with z hDz hMz hNz
    intro q
    have hd := (hasDerivAt_dysonSeriesLeft hc.continuous z.2).deriv
    have hd' : deriv T z.2 = c z.2 * T z.2 := hd
    have hF : F.toFun = fun z : Point ↦ T z.2 := rfl
    have hConj (v : V) : T z.2 ((A z.2).toLinearMap.toContinuousLinearMap v) = J z.2 (T z.2 v) := by
      change T z.2 (T' z.2 (J z.2 (T z.2 v))) = _
      exact shiftForward_inverse J a hc.continuous z.2 _
    have hShift (v : V) : J z.2 ((c z.2 * T z.2) v) = a • T z.2 v := by
      change J z.2 (shiftGenerator J a z.2 (T z.2 v)) = _
      rw [shiftGenerator_apply, map_smul, (J z.2).apply_apply, smul_neg, neg_smul, neg_neg]
    rw [hDz, stripFibreJetField_apply, hMz, hNz, hF,
      fderiv_timeFibre T (hT.differentiable (by simp)), hd']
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

/-- Same exact signed inverse using the gap in the literal spectral frame.
The comparison with the geometric chart is a fixed linear equivalence at
this chord, not an isometry or a hypothesis comparing numerical gaps. -/
theorem signedEnd_isInvertible_of_retainedGap_via_linearEquiv
    (σ : SymplecticForm V) (J : ℝ → AlmostComplexStructure V)
    (hJ : ∀ t ∈ Width, σ.Compatible (J t))
    (hJ' : ContDiff ℝ ∞ (fun t ↦ (J t).toLinearMap.toContinuousLinearMap))
    {L₀ L₁ L₀ref L₁ref : Submodule ℝ V} (h₀ : σ.IsLagrangian L₀) (h₁ : σ.IsLagrangian L₁)
    {gap a : ℝ} (Jref : ℝ → AlmostComplexStructure V) (E : V ≃L[ℝ] V)
    (hJref : ∀ t ∈ Width, ∀ v, E (J t v) = Jref t (E v))
    (h₀ref : MapsTo E L₀ L₀ref) (h₁ref : MapsTo E L₁ L₁ref)
    (hgap : SpectralGapRealization (TauCeti.Floer.asymptoticOperator Jref (fun _ ↦ 0)) L₀ref L₁ref gap)
    (ha : |a| < gap)
    (M : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J z.2 q.2.2) :
    (stripJetOperator 0 (fun side (_ : ℝ) ↦ if side = true then L₁ else L₀) 4
      (stripDirectionalSymbol M a)).IsInvertible := by
  have hc : Continuous (shiftGenerator J a) := hJ'.continuous.const_smul (-a)
  exact signedEnd_isInvertible_of_shiftTransverse σ J hJ hJ' h₀ h₁
    (transverse_shiftChordPlanes_of_retainedGap_via_linearEquiv J a hc Jref E
      hJref h₀ref h₁ref hgap ha) M hM

/-- This specializes the same inverse to the original spectral frame. -/
theorem signedEnd_isInvertible_of_retainedGap
    (σ : SymplecticForm V) (J : ℝ → AlmostComplexStructure V)
    (hJ : ∀ t ∈ Width, σ.Compatible (J t))
    (hJ' : ContDiff ℝ ∞ (fun t ↦ (J t).toLinearMap.toContinuousLinearMap))
    {L₀ L₁ : Submodule ℝ V} (h₀ : σ.IsLagrangian L₀) (h₁ : σ.IsLagrangian L₁)
    {gap a : ℝ}
    (hgap : SpectralGapRealization (TauCeti.Floer.asymptoticOperator J (fun _ ↦ 0)) L₀ L₁ gap)
    (ha : |a| < gap)
    (M : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J z.2 q.2.2) :
    (stripJetOperator 0 (fun side (_ : ℝ) ↦ if side = true then L₁ else L₀) 4
      (stripDirectionalSymbol M a)).IsInvertible :=
  signedEnd_isInvertible_of_retainedGap_via_linearEquiv σ J hJ hJ' h₀ h₁ J
    (ContinuousLinearEquiv.refl ℝ V) (fun _ _ _ ↦ rfl)
    (fun _ hx ↦ hx) (fun _ hx ↦ hx) hgap ha M hM

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.signedEnd_isInvertible_of_shiftTransverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedEnd_isInvertible_of_shiftTransverse

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.signedEnd_isInvertible_of_retainedGap_via_linearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedEnd_isInvertible_of_retainedGap_via_linearEquiv

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.signedEnd_isInvertible_of_retainedGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedEnd_isInvertible_of_retainedGap

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
