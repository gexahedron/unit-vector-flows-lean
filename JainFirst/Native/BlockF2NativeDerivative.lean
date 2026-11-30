module

public import JainFirst.Native.BlockF2NativeL4Estimate
public import JainFirst.Native.BlockF2StripDerivative
public import JainFirst.Native.BlockF2LagrangianReflection
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2L4ValueEstimate
import all JainFirst.Native.BlockF2NativeL4Estimate
import all JainFirst.Floer.V5.Native.Fredholm2Shift
import all JainFirst.StripGluingSobolev
import all TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Coercivity for the constant native strip operator

The closed-strip derivative bound controls both derivative slots. Fixed-plane
test density transfers the estimate to the literal V2 raw jet completion,
where the exponent-four value bound absorbs the remaining value term.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open TauCeti TauCeti.StripSobolev
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2 JainFirst.Floer.V5.Native StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

private abbrev Point := ℝ × ℝ
private abbrev complexStripVolume : Measure ℂ :=
  volume.restrict {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private def complexStripDerivativeBound (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (realNorm : NormedSpace ℝ F) : Prop :=
  let : NormedSpace ℝ F := realNorm
  ∃ C : ℝ≥0, ∀ (κ₀ κ₁ : F →L[ℝ] F) (u : ℂ → F),
    (∀ v, ‖κ₀ v‖ = ‖v‖) → (∀ v, κ₀ (I • v) = -(I • κ₀ v)) →
    (∀ v, ‖κ₁ v‖ = ‖v‖) → (∀ v, κ₁ (I • v) = -(I • κ₁ v)) →
    ContDiff ℝ 1 u → HasCompactSupport u →
    (∀ r : ℝ, κ₀ (u r) = u r) → (∀ r : ℝ, κ₁ (u ((r : ℂ) + I)) = u ((r : ℂ) + I)) →
    eLpNorm (fderiv ℝ u) 4 complexStripVolume ≤ (C : ℝ≥0∞) *
      (eLpNorm (fun z ↦ (2 : ℝ)⁻¹ • (fderiv ℝ u z 1 + I • fderiv ℝ u z I))
          4 complexStripVolume + eLpNorm u 4 complexStripVolume)

private theorem complexStripDerivativeBound_restrictScalars (F : Type)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F] :
    complexStripDerivativeBound F (NormedSpace.restrictScalars ℝ ℂ F) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_le_mul_stripDbar_add_value
    (F := F) (p := 4) (by norm_num) (by norm_num)
  refine ⟨C, fun κ₀ κ₁ u hκ₀ hκ₀anti hκ₁ hκ₁anti hu huK hu₀ hu₁ ↦ ?_⟩
  simpa only [planeDbarRead_apply] using hC κ₀ κ₁ u hκ₀ hκ₀anti hκ₁ hκ₁anti hu huK hu₀ hu₁

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {form : SymplecticForm V} {J : AlmostComplexStructure V} {F₀ F₁ : Submodule ℝ V}

private theorem exists_eLpNorm_stripJet_le_mul_dbar_add_value
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (h₀ : form.IsLagrangian F₀) (h₁ : form.IsLagrangian F₁) :
    ∃ C : ℝ≥0, ∀ η : Point → V, ContDiff ℝ 2 η → HasCompactSupport η →
      (∀ s, η (s, 0) ∈ F₀) → (∀ s, η (s, 1) ∈ F₁) →
      eLpNorm (jet η) 4 stripMeasure ≤ (C : ℝ≥0∞) *
        (eLpNorm (constantStripCRDefect J η) 4 stripMeasure + eLpNorm η 4 stripMeasure) := by
  have hJ := form.norm_apply_eq_norm_of_apply_apply_self_eq_inner (fun v ↦ hg v v)
  let realNorm : NormedSpace ℝ V := inferInstance
  let complexInner : InnerProductSpace ℂ V := J.complexInnerProductSpace hJ
  let : IsScalarTower ℝ ℂ V := J.complexInnerProductSpace_isScalarTower hJ
  have hrealNorm : NormedSpace.restrictScalars ℝ ℂ V = realNorm :=
    NormedSpace.restrictScalars_eq ℝ ℂ
  have hfinite : @FiniteDimensional ℝ V _ _ (NormedSpace.restrictScalars ℝ ℂ V).toModule := by
    rw [hrealNorm]
    infer_instance
  have hI (v : V) : Complex.I • v = J v := by
    rw [J.complexInnerProductSpace_smul_def hJ]
    simp
  obtain ⟨κ₀, hκ₀norm, hκ₀anti, hκ₀fix⟩ := exists_lagrangianReflection hg F₀ h₀
  obtain ⟨κ₁, hκ₁norm, hκ₁anti, hκ₁fix⟩ := exists_lagrangianReflection hg F₁ h₁
  have hbound := @complexStripDerivativeBound_restrictScalars V _ complexInner hfinite
  rw [hrealNorm] at hbound
  obtain ⟨C, hC⟩ := hbound
  refine ⟨C + 1, fun η hη hηK hη₀ hη₁ ↦ ?_⟩
  let e := Complex.equivRealProdCLM
  let u : ℂ → V := η ∘ e
  let D : ℂ → ℂ →L[ℝ] V := fderiv ℝ u
  have hη' : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hu : ContDiff ℝ 1 u := hη'.comp e.contDiff
  have huK : HasCompactSupport u := hηK.comp_homeomorph e.toHomeomorph
  have he₀ (r : ℝ) : e (r : ℂ) = (r, 0) := by
    change ((r : ℂ).re, (r : ℂ).im) = _
    simp
  have he₁ (r : ℝ) : e ((r : ℂ) + I) = (r, 1) := by
    change (((r : ℂ) + I).re, ((r : ℂ) + I).im) = _
    simp
  have hu₀ (r : ℝ) : κ₀ (u r) = u r := by
    apply hκ₀fix
    change η (e (r : ℂ)) ∈ F₀
    rw [he₀]
    exact hη₀ r
  have hu₁ (r : ℝ) : κ₁ (u ((r : ℂ) + I)) = u ((r : ℂ) + I) := by
    apply hκ₁fix
    change η (e ((r : ℂ) + I)) ∈ F₁
    rw [he₁]
    exact hη₁ r
  have hDraw (z : ℂ) : D z = (fderiv ℝ η (e z)).comp e.toContinuousLinearMap :=
    ((hη'.differentiable one_ne_zero (e z)).hasFDerivAt.comp z e.hasFDerivAt).fderiv
  have hs (z : ℂ) : fderiv ℝ η (e z) (1, 0) = D z 1 := by
    rw [hDraw, ContinuousLinearMap.comp_apply]
    rfl
  have ht (z : ℂ) : fderiv ℝ η (e z) (0, 1) = D z I := by
    rw [hDraw, ContinuousLinearMap.comp_apply]
    rfl
  let g : Point → V := constantStripCRDefect J η
  let gComplex : ℂ → V := fun z ↦ (2 : ℝ)⁻¹ • (D z 1 + I • D z I)
  have hgℂ (z : ℂ) : gComplex z = (2 : ℝ)⁻¹ • g (e z) := by
    change (2 : ℝ)⁻¹ • (D z 1 + I • D z I) = _
    rw [hI, ← hs, ← ht]
    simp [g, constantStripCRDefect, stdComplexLineReal_eq, stdComplexLineImag_eq]
  have hnorm (z : ℂ) : ‖jet η (e z)‖ ≤ ‖u z‖ + ‖D z‖ := by
    have hₛ : ‖D z 1‖ ≤ ‖D z‖ := by simpa using (D z).le_opNorm (1 : ℂ)
    have hₜ : ‖D z I‖ ≤ ‖D z‖ := by simpa using (D z).le_opNorm I
    rw [jet_apply, hs, ht, Prod.norm_def, Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      ((max_le hₛ hₜ).trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hdη := hη'.continuous_fderiv one_ne_zero
  have hsC : Continuous (fun z : Point ↦ fderiv ℝ η z (1, 0)) :=
    (ContinuousLinearMap.apply ℝ V (1, 0)).continuous.comp hdη
  have htC : Continuous (fun z : Point ↦ fderiv ℝ η z (0, 1)) :=
    (ContinuousLinearMap.apply ℝ V (0, 1)).continuous.comp hdη
  have hjetC : Continuous (jet η) := hη'.continuous.prodMk (hsC.prodMk htC)
  have hgC : Continuous g := by
    have hread : g = fun z : Point ↦ fderiv ℝ η z (1, 0) + J (fderiv ℝ η z (0, 1)) := by
      funext z
      simp [g, constantStripCRDefect, stdComplexLineReal_eq, stdComplexLineImag_eq]
    rw [hread]
    exact hsC.add (J.toLinearMap.toContinuousLinearMap.continuous.comp htC)
  have hval : eLpNorm u 4 complexStripVolume = eLpNorm η 4 stripMeasure :=
    eLpNorm_comp_measurePreserving hη'.continuous.aestronglyMeasurable
      measurePreserving_complexStrip_realProd
  have hdef : eLpNorm gComplex 4 complexStripVolume ≤
      eLpNorm g 4 stripMeasure := by
    rw [show gComplex = (2 : ℝ)⁻¹ • (g ∘ e) from funext hgℂ,
      eLpNorm_const_smul, eLpNorm_comp_measurePreserving hgC.aestronglyMeasurable
        measurePreserving_complexStrip_realProd]
    have hhalf : ‖(2 : ℝ)⁻¹‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact mul_le_of_le_one_left' hhalf
  have hD : eLpNorm D 4 complexStripVolume ≤ (C : ℝ≥0∞) *
      (eLpNorm g 4 stripMeasure + eLpNorm η 4 stripMeasure) := by
    refine (hC κ₀ κ₁ u hκ₀norm (fun v ↦ by simpa only [hI] using hκ₀anti v)
      hκ₁norm (fun v ↦ by simpa only [hI] using hκ₁anti v) hu huK hu₀ hu₁).trans ?_
    rw [hval]
    gcongr
  have huMeas : AEStronglyMeasurable u complexStripVolume := hu.continuous.aestronglyMeasurable
  have hDMeas : AEStronglyMeasurable D complexStripVolume :=
    (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
  let a := eLpNorm g 4 stripMeasure
  let b := eLpNorm η 4 stripMeasure
  calc eLpNorm (jet η) 4 stripMeasure
      = eLpNorm (jet η ∘ e) 4 complexStripVolume :=
        (eLpNorm_comp_measurePreserving hjetC.aestronglyMeasurable
          measurePreserving_complexStrip_realProd).symm
    _ ≤ eLpNorm (fun z ↦ ‖u z‖ + ‖D z‖) 4 complexStripVolume :=
      eLpNorm_mono_real (hjetC.comp e.continuous).aestronglyMeasurable hnorm
    _ ≤ b + eLpNorm D 4 complexStripVolume := by
      have h := eLpNorm_add_le (f := fun z ↦ ‖u z‖) (g := fun z ↦ ‖D z‖)
        (μ := complexStripVolume) (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      rw [eLpNorm_norm _ huMeas, eLpNorm_norm _ hDMeas, hval] at h
      exact h
    _ ≤ b + (C : ℝ≥0∞) * (a + b) := by gcongr
    _ ≤ ((C + 1 : ℝ≥0) : ℝ≥0∞) * (a + b) := by
      push_cast
      rw [add_mul, one_mul, add_comm ((C : ℝ≥0∞) * (a + b))]
      gcongr
      exact le_add_of_nonneg_left bot_le

private theorem exists_norm_testStrip_le_mul_dbar_add_value
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (h₀ : form.IsLagrangian F₀) (h₁ : form.IsLagrangian F₁) :
    ∃ C : ℝ≥0, ∀ x : W1p F₀ F₁ 4,
      ‖x‖ ≤ (C : ℝ) * (‖shiftedStripDbar 0 F₀ F₁ 4 J.toLinearMap.toContinuousLinearMap x‖ +
        ‖valueL F₀ F₁ 4 x‖) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_stripJet_le_mul_dbar_add_value hg h₀ h₁
  let A := valueL F₀ F₁ 4
  let D := shiftedStripDbar 0 F₀ F₁ 4 J.toLinearMap.toContinuousLinearMap
  have hclosed : IsClosed {x | ‖x‖ ≤ (C : ℝ) * (‖D x‖ + ‖A x‖)} :=
    isClosed_le continuous_norm
      (continuous_const.mul (D.continuous.norm.add A.continuous.norm))
  refine ⟨C, fun x ↦ (denseRange_toW1p F₀ F₁ 4).induction_on x hclosed ?_⟩
  intro ξ
  let w := toW1p F₀ F₁ 4 ξ
  obtain ⟨η, hη, hηK, heq⟩ := exists_compact_test_representative ξ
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
  have h := hC η hη hηK hη₀ hη₁
  rw [← eLpNorm_congr_ae hwjet, ← eLpNorm_congr_ae hD, ← eLpNorm_congr_ae hA,
    ← Lp.eNorm_def, ← Lp.eNorm_def, ← Lp.eNorm_def] at h
  change ‖w.val‖ ≤ (C : ℝ) * (‖D w‖ + ‖A w‖)
  have hsum : ‖D w‖ₑ + ‖A w‖ₑ ≠ ⊤ := by finiteness
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hsum) h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness : ‖D w‖ₑ ≠ ⊤)
    (by finiteness : ‖A w‖ₑ ≠ ⊤)] using hreal

local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) F₁ F₀)

/-- The constant transverse strip operator controls the full native `W¹,⁴` norm
on the literal zero-weight completion for a compatible Hilbert fibre. -/
theorem exists_norm_nativeConstantStripFour_le_mul_dbar
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (h₀ : form.IsLagrangian F₀) (h₁ : form.IsLagrangian F₁) (htrans : Disjoint F₀ F₁) :
    ∃ C > (0 : ℝ), ∀ x : StripW1p 0 planes 4,
      ‖x‖ ≤ C * ‖nativeConstantStripDbarFour F₀ F₁ J x‖ := by
  obtain ⟨C, hC⟩ := exists_norm_testStrip_le_mul_dbar_add_value hg h₀ h₁
  obtain ⟨B, hB, hval⟩ := exists_norm_nativeConstantStripValueFour_le_mul_dbar
    F₀ F₁ hg h₀.isIsotropic h₁.isIsotropic htrans
  refine ⟨((C : ℝ) + 1) * (1 + B), by positivity, fun x ↦ ?_⟩
  let y := nativeStripFixedReading F₀ F₁ 4 x
  let A := nativeConstantStripValueFour F₀ F₁
  let D := nativeConstantStripDbarFour F₀ F₁ J
  have hXY : ‖y‖ = ‖x‖ := by
    change ‖y.val‖ = ‖x.val‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (nativeStripFixedReading_ae F₀ F₁ 4 x),
      measure_eq_native_open]
  have hA := congrArg norm (nativeStripTargetReading_compLpL F₀ F₁
    (ContinuousLinearMap.fst ℝ V (V × V)) x)
  have hD := congrArg norm (nativeStripTargetReading_compLpL F₀ F₁
    (shiftedJetRead 0 J.toLinearMap.toContinuousLinearMap) x)
  rw [LinearIsometry.norm_map] at hA hD
  change ‖A x‖ = ‖valueL F₀ F₁ 4 y‖ at hA
  change ‖D x‖ = ‖shiftedStripDbar 0 F₀ F₁ 4 J.toLinearMap.toContinuousLinearMap y‖ at hD
  have hy := hC y
  rw [hXY, ← hA, ← hD] at hy
  change ‖x‖ ≤ ((C : ℝ) + 1) * (1 + B) * ‖D x‖
  have hV : ‖A x‖ ≤ B * ‖D x‖ := hval x
  calc ‖x‖ ≤ (C : ℝ) * (‖D x‖ + ‖A x‖) := hy
    _ ≤ (C : ℝ) * (‖D x‖ + B * ‖D x‖) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hV _) C.2
    _ ≤ ((C : ℝ) + 1) * (1 + B) * ‖D x‖ := by
      nlinarith [mul_nonneg (add_nonneg zero_le_one hB.le) (norm_nonneg (D x))]

/-- The constant transverse Cauchy–Riemann operator has closed range on the
same native `W¹,⁴` carrier. -/
theorem isClosed_range_nativeConstantStripDbarFour
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (h₀ : form.IsLagrangian F₀) (h₁ : form.IsLagrangian F₁) (htrans : Disjoint F₀ F₁) :
    IsClosed (Set.range (nativeConstantStripDbarFour F₀ F₁ J)) := by
  let : CompleteSpace (StripW1p 0 planes 4) := Submodule.topologicalClosure.completeSpace _
  have hinj := nativeConstantStripDbarFour_injective F₀ F₁ hg h₀.isIsotropic h₁.isIsotropic htrans
  apply (ContinuousLinearMap.isClosed_range_iff_antilipschitz_of_injective _ hinj).2
  obtain ⟨C, hC, h⟩ := exists_norm_nativeConstantStripFour_le_mul_dbar hg h₀ h₁ htrans
  let K : ℝ≥0 := ⟨C, hC.le⟩
  have hK : (K : ℝ) = C := rfl
  refine ⟨K, antilipschitzWith_iff_le_mul_dist.2 fun x y ↦ ?_⟩
  rw [hK, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact h (x - y)

end JainFirst.Native.Slice.Block
