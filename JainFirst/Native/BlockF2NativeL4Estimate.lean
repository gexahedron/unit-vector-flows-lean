module

public import JainFirst.Native.BlockF2ClosedCore
public import JainFirst.Native.BlockF2L4ValueEstimate
public import JainFirst.Floer.V5.Native.Fredholm2Shift
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2L4ValueEstimate
import all JainFirst.Floer.V5.Native.Fredholm2Shift
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all JainFirst.StripGluingSobolev
import all JainFirst.StripGluingWeak
import all TauCeti.Analysis.Sobolev.Strip.Jet
import all TauCeti.Analysis.Sobolev.Strip.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exponent-four value coercivity on the literal strip completion

The global estimate on smooth transverse tests extends by density to the fixed-plane
test completion. Finite reflection reads the literal unweighted V2 core into that
completion with both fixed planes and every raw jet entry preserved. The estimate
is transported back to the value and Cauchy--Riemann readings on the actual V2 carrier.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.StripSobolev
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2 JainFirst.Floer.V5.Native StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

private abbrev Point := ℝ × ℝ
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem integral_norm_four_eq {ν : Measure Point} (f : Lp V 4 ν) :
    (∫ z, ‖f z‖ ^ 4 ∂ν) = ‖f‖ ^ 4 := by
  simpa only [ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast] using
    Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num) f

omit [FiniteDimensional ℝ V] in
private theorem exists_compact_test_representative {F₀ F₁ : Submodule ℝ V}
    (ξ : testSection F₀ F₁) : ∃ η : Point → V, ContDiff ℝ 2 η ∧ HasCompactSupport η ∧
      EqOn η (ξ : Point → V) Floer.closedStrip := by
  obtain ⟨hξ, -, -, R, hR⟩ := mem_testSection_iff.1 ξ.property
  let K : Set Point := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨β, hβ, -, hβ₁, hβc, -⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_univ (subset_univ K)
  refine ⟨fun z ↦ β z • ξ.val z, (hβ.of_le (by simp)).smul hξ, hβc.smul_right, ?_⟩
  intro z hz
  change β z • ξ.val z = ξ.val z
  by_cases h : |z.1| ≤ R
  · rw [(hβ₁ z ⟨abs_le.mp h, hz⟩).self_of_nhds, one_smul]
  · rw [show ξ.val z = 0 from hR z.1 z.2 (lt_of_not_ge h).le, smul_zero]

private theorem norm_valueL_le_shiftedStripDbar_four {form : SymplecticForm V}
    {J : AlmostComplexStructure V} {F₀ F₁ : Submodule ℝ V}
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (h₀ : form.IsIsotropic F₀) (h₁ : form.IsIsotropic F₁) (htrans : Disjoint F₀ F₁) :
    ∃ C > (0 : ℝ), ∀ x : W1p F₀ F₁ 4,
      ‖valueL F₀ F₁ 4 x‖ ≤ C *
        ‖shiftedStripDbar 0 F₀ F₁ 4 J.toLinearMap.toContinuousLinearMap x‖ := by
  obtain ⟨B, hB, hcore⟩ := exists_integral_norm_four_le_mul_constantStripCRDefect_four hg h₀ h₁ htrans
  let C := Real.sqrt (Real.sqrt B)
  have hC : 0 < C := Real.sqrt_pos.2 (Real.sqrt_pos.2 hB)
  have hCB : C ^ 4 = B := by
    change (Real.sqrt (Real.sqrt B)) ^ 4 = B
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hB.le]
  let D := shiftedStripDbar 0 F₀ F₁ 4 J.toLinearMap.toContinuousLinearMap
  let A := valueL F₀ F₁ 4
  have hclosed : IsClosed {x | ‖A x‖ ≤ C * ‖D x‖} :=
    isClosed_le A.continuous.norm (continuous_const.mul D.continuous.norm)
  refine ⟨C, hC, fun x ↦ (denseRange_toW1p F₀ F₁ 4).induction_on x hclosed ?_⟩
  intro ξ
  let w := toW1p F₀ F₁ 4 ξ
  obtain ⟨η, hη, hηc, heq⟩ := exists_compact_test_representative ξ
  have hη₀ (s : ℝ) : η (s, 0) ∈ F₀ := by
    rw [heq (show (s, (0 : ℝ)) ∈ Floer.closedStrip from ⟨le_rfl, zero_le_one⟩)]
    exact (mem_testSection_iff.1 ξ.property).2.1 s
  have hη₁ (s : ℝ) : η (s, 1) ∈ F₁ := by
    rw [heq (show (s, (1 : ℝ)) ∈ Floer.closedStrip from ⟨zero_le_one, le_rfl⟩)]
    exact (mem_testSection_iff.1 ξ.property).2.2.1 s
  have hΩ : ∀ᵐ z ∂stripMeasure, z ∈ Floer.openStrip :=
    stripOpen_ae.filter_mono (ae_mono measure_eq_native_open.le)
  have hwjet : w.val =ᵐ[stripMeasure] jet η := by
    filter_upwards [testJet_ae F₀ F₁ 4 ξ, hΩ] with z hz ho
    have he : η =ᶠ[𝓝 z] ξ.val := mem_of_superset (stripClosed_mem_nhds ho) (fun _ h ↦ heq h)
    change testJet F₀ F₁ 4 ξ z = _
    rw [hz]
    simp only [jet_apply, he.self_of_nhds, he.fderiv_eq]
  have hA : A w =ᵐ[stripMeasure] η := by
    filter_upwards [(ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL w.val, hwjet]
      with z hz hj
    change ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL 4 stripMeasure w.val) z = _
    rw [hz, hj]
    rfl
  have hD : D w =ᵐ[stripMeasure] constantStripCRDefect J η := by
    let L := shiftedJetRead 0 J.toLinearMap.toContinuousLinearMap
    filter_upwards [L.coeFn_compLpL w.val, hwjet] with z hz hj
    change (L.compLpL 4 stripMeasure w.val) z = _
    rw [hz, hj]
    simp [L, shiftedJetRead, constantStripCRDefect, stdComplexLineReal_eq, stdComplexLineImag_eq, jet_apply]
  have h := hcore η hη hηc hη₀ hη₁
  have hAint : (∫ z, ‖A w z‖ ^ 4 ∂stripMeasure) = ∫ z, ‖η z‖ ^ 4 ∂stripMeasure :=
    integral_congr_ae (hA.mono fun _ he ↦ congrArg (fun v : V ↦ ‖v‖ ^ 4) he)
  have hDint : (∫ z, ‖D w z‖ ^ 4 ∂stripMeasure) =
      ∫ z, ‖constantStripCRDefect J η z‖ ^ 4 ∂stripMeasure :=
    integral_congr_ae (hD.mono fun _ he ↦ congrArg (fun v : V ↦ ‖v‖ ^ 4) he)
  have hpow : ‖A w‖ ^ 4 ≤ B * ‖D w‖ ^ 4 := by
    rw [← integral_norm_four_eq (A w), ← integral_norm_four_eq (D w), hAint, hDint]
    exact h
  change ‖A w‖ ≤ C * ‖D w‖
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 4 ≠ 0)).mp
  simpa only [mul_pow, hCB] using hpow

variable (F₀ F₁ : Submodule ℝ V)

local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) F₁ F₀)

/-- The literal raw value reading on a completed unweighted transverse strip. -/
def nativeConstantStripValueFour : StripW1p 0 planes 4 →L[ℝ] StripLp (E := V) 4 :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL 4 μ).comp (StripW1p 0 planes 4).subtypeL

/-- The constant CR derivative-slot reading on the literal completed unweighted strip. -/
def nativeConstantStripDbarFour (J : AlmostComplexStructure V) :
    StripW1p 0 planes 4 →L[ℝ] StripLp (E := V) 4 :=
  ((shiftedJetRead 0 J.toLinearMap.toContinuousLinearMap).compLpL 4 μ).comp
    (StripW1p 0 planes 4).subtypeL

private def nativeStripTargetReading : Lp V 4 μ →ₗᵢ[ℝ] Lp V 4 stripMeasure :=
  Lp.compMeasurePreservingₗᵢ ℝ id nativeStrip_id_measurePreserving

omit [FiniteDimensional ℝ V] in
private theorem nativeStripTargetReading_compLpL (L : (V × V × V) →L[ℝ] V)
    (x : StripW1p 0 planes 4) :
    nativeStripTargetReading (L.compLpL 4 μ x.val) =
      L.compLpL 4 stripMeasure (nativeStripFixedReading F₀ F₁ 4 x).val := by
  apply Lp.ext
  have hm : stripMeasure ≤ μ := measure_eq_native_open.le
  filter_upwards [Lp.coeFn_compMeasurePreserving (L.compLpL 4 μ x.val) nativeStrip_id_measurePreserving,
    (L.coeFn_compLpL x.val).filter_mono (ae_mono hm),
    L.coeFn_compLpL (nativeStripFixedReading F₀ F₁ 4 x).val,
    nativeStripFixedReading_ae F₀ F₁ 4 x] with z ha hb hc hd
  change nativeStripTargetReading (L.compLpL 4 μ x.val) z = _ at ha
  rw [ha, hc, hd]
  exact hb

/-- The value bound holds on the actual V2 raw jet carrier with the given transverse
constant isotropic planes and compatible Hilbert norm. -/
theorem exists_norm_nativeConstantStripValueFour_le_mul_dbar
    {form : SymplecticForm V} {J : AlmostComplexStructure V}
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (h₀ : form.IsIsotropic F₀) (h₁ : form.IsIsotropic F₁) (htrans : Disjoint F₀ F₁) :
    ∃ C > (0 : ℝ), ∀ x : StripW1p 0 planes 4,
      ‖nativeConstantStripValueFour F₀ F₁ x‖ ≤ C * ‖nativeConstantStripDbarFour F₀ F₁ J x‖ := by
  obtain ⟨C, hC, h⟩ := norm_valueL_le_shiftedStripDbar_four hg h₀ h₁ htrans
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hv := congrArg norm (nativeStripTargetReading_compLpL F₀ F₁
    (ContinuousLinearMap.fst ℝ V (V × V)) x)
  have hd := congrArg norm (nativeStripTargetReading_compLpL F₀ F₁
    (shiftedJetRead 0 J.toLinearMap.toContinuousLinearMap) x)
  rw [LinearIsometry.norm_map] at hv hd
  change ‖nativeConstantStripValueFour F₀ F₁ x‖ =
    ‖valueL F₀ F₁ 4 (nativeStripFixedReading F₀ F₁ 4 x)‖ at hv
  change ‖nativeConstantStripDbarFour F₀ F₁ J x‖ =
    ‖shiftedStripDbar 0 F₀ F₁ 4 J.toLinearMap.toContinuousLinearMap
      (nativeStripFixedReading F₀ F₁ 4 x)‖ at hd
  rw [hv, hd]
  exact h _

private theorem testCompletion_eq_zero_of_value_zero (x : W1p F₀ F₁ 4)
    (hx : valueL F₀ F₁ 4 x = 0) : x = 0 := by
  let Ω := StripGluing.Sobolev.stripInterior
  have hΩ : volume.restrict (Ω : Set Point) = stripMeasure :=
    StripGluing.Sobolev.stripInterior_measure
  have hv : (fun z ↦ (x.val z).1) =ᵐ[stripMeasure] (0 : Point → V) := by
    have h := ((ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL x.val).symm
    change (fun z ↦ (x.val z).1) =ᵐ[stripMeasure] valueL F₀ F₁ 4 x at h
    rw [hx] at h
    exact h.trans (Lp.coeFn_zero V 4 stripMeasure)
  have hv' : (fun z ↦ (x.val z).1) =ᵐ[volume.restrict (Ω : Set Point)] (0 : Point → V) := by
    rwa [hΩ]
  have hw := (hasWeakFDerivOn_value F₀ F₁ x).congr_ae hv'
  have hd : (fun z ↦ jetDerivativeL (x.val z)) =ᵐ[stripMeasure] (0 : Point → Point →L[ℝ] V) := by
    have hzero : HasWeakFDerivOn volume Ω (0 : Point → V) 0 := hasWeakFDerivOn_zero
    have h := hw.ae_eq hzero
    change (fun z ↦ jetDerivativeL (x.val z)) =ᵐ[volume.restrict (Ω : Set Point)]
      (0 : Point → Point →L[ℝ] V) at h
    exact h.filter_mono (ae_mono hΩ.ge)
  apply Subtype.ext
  change x.val = 0
  apply Lp.ext
  filter_upwards [hv, hd, Lp.coeFn_zero (V × V × V) 4 stripMeasure] with z hz hd hz₀
  have hs : (x.val z).2.1 = 0 := by
    simpa only [jetDerivativeL_apply, one_smul, zero_smul, add_zero, Pi.zero_apply, zero_apply] using
      DFunLike.congr_fun hd (1, 0)
  have ht : (x.val z).2.2 = 0 := by
    simpa only [jetDerivativeL_apply, one_smul, zero_smul, zero_add, Pi.zero_apply, zero_apply] using
      DFunLike.congr_fun hd (0, 1)
  exact (Prod.ext hz (Prod.ext hs ht)).trans hz₀.symm

private theorem nativeConstantStrip_eq_zero_of_value_zero (x : StripW1p 0 planes 4)
    (hx : nativeConstantStripValueFour F₀ F₁ x = 0) : x = 0 := by
  let y := nativeStripFixedReading F₀ F₁ 4 x
  have hy := nativeStripTargetReading_compLpL F₀ F₁ (ContinuousLinearMap.fst ℝ V (V × V)) x
  change nativeStripTargetReading (nativeConstantStripValueFour F₀ F₁ x) = valueL F₀ F₁ 4 y at hy
  rw [hx, map_zero] at hy
  have hy₀ : y = 0 := testCompletion_eq_zero_of_value_zero F₀ F₁ y hy.symm
  have he : y.val =ᵐ[stripMeasure] x.val := nativeStripFixedReading_ae F₀ F₁ 4 x
  rw [hy₀] at he
  have hz := he.symm.trans (Lp.coeFn_zero (V × V × V) 4 stripMeasure)
  apply Subtype.ext
  change x.val = 0
  apply Lp.ext
  exact (hz.filter_mono (ae_mono measure_eq_native_open.ge)).trans
    (Lp.coeFn_zero (V × V × V) 4 μ).symm

/-- The constant transverse CR operator is injective on the actual V2 unweighted
`W¹,⁴` jet completion. Its value determines the weak derivative slots. -/
theorem nativeConstantStripDbarFour_injective
    {form : SymplecticForm V} {J : AlmostComplexStructure V}
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (h₀ : form.IsIsotropic F₀) (h₁ : form.IsIsotropic F₁) (htrans : Disjoint F₀ F₁) :
    Injective (nativeConstantStripDbarFour F₀ F₁ J) := by
  obtain ⟨C, -, h⟩ := exists_norm_nativeConstantStripValueFour_le_mul_dbar F₀ F₁ hg h₀ h₁ htrans
  intro x y hxy
  apply sub_eq_zero.mp
  apply nativeConstantStrip_eq_zero_of_value_zero F₀ F₁
  have hD : nativeConstantStripDbarFour F₀ F₁ J (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hb := h (x - y)
  rw [hD, norm_zero, mul_zero] at hb
  exact norm_le_zero_iff.mp hb

end JainFirst.Native.Slice.Block
