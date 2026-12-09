module

public import JainFirst.Native.BlockF2AdjointCore
public import JainFirst.Native.BlockF2LagrangianReflection
public import TauCeti.Analysis.Complex.Wirtinger.RealBoundaryReflection
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2L4ValueEstimate
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Prod

/-!
# The lower-edge weak equation for a native strip annihilator

Testing the actual completed operator with complex scalar tests along one
Lagrangian vector gives the weak real-boundary Cauchy–Riemann equation for
the conjugate scalar coordinate of the annihilator.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexConjugate ContDiff Distributions ENNReal RealInnerProductSpace

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev Point := ℝ × ℝ
private abbrev nativeStripMeasure : Measure Point := volume.restrict Floer.openStrip
private abbrev stripBand : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ 1}
private abbrev upperHalf : Set ℂ := {z | 0 ≤ z.im}
private abbrev complexStripMeasure : Measure ℂ := volume.restrict stripBand

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A reflection-invariant neighborhood of the bottom line which omits the other edge. -/
def stripLowerBoundaryOpen : Opens ℂ :=
  ⟨{z | -1 < z.im ∧ z.im < 1},
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)⟩

private theorem stripLowerBoundaryOpen_conj :
    MapsTo (starRingEnd ℂ) stripLowerBoundaryOpen stripLowerBoundaryOpen := by
  intro z hz
  change -1 < z.im ∧ z.im < 1 at hz
  change -1 < (conj z).im ∧ (conj z).im < 1
  rw [Complex.conj_im]
  constructor <;> linarith [hz.1, hz.2]

private theorem measurePreserving_complexStrip_native :
    MeasurePreserving Complex.equivRealProdCLM complexStripMeasure nativeStripMeasure := by
  change MeasurePreserving Complex.equivRealProdCLM complexStripMeasure
    (volume.restrict Floer.openStrip)
  rw [← measure_eq_native_open]
  exact measurePreserving_complexStrip_realProd

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {F₀ F₁ : Submodule ℝ V} {J : AlmostComplexStructure V}

local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) F₁ F₀)

private def complexTestLine (J : AlmostComplexStructure V) (v : V) : ℂ →L[ℝ] V :=
  Complex.reCLM.smulRight v + Complex.imCLM.smulRight (J v)

private theorem complexTestLine_apply (J : AlmostComplexStructure V) (v : V) (a : ℂ) :
    complexTestLine J v a = a.re • v + a.im • J v := by
  simp [complexTestLine]

private theorem complexTestLine_mul_I (J : AlmostComplexStructure V) (v : V) (a : ℂ) :
    complexTestLine J v (I * a) = J (complexTestLine J v a) := by
  simp only [complexTestLine_apply, Complex.mul_re, Complex.mul_im, I_re, I_im,
    zero_mul, one_mul, zero_sub, zero_add, J.apply_add, J.apply_smul, J.apply_apply]
  module

private def adjointCoordinateL (J : AlmostComplexStructure V) (v : V) : V →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ v) -
    (((I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp (innerSL ℝ (J v))))

/-- The conjugate complex scalar coordinate of a real strip annihilator. -/
def stripAdjointCoordinate (J : AlmostComplexStructure V) (v : V) (η : (ℝ × ℝ) → V) :
    ℂ → ℂ :=
  fun z ↦ adjointCoordinateL J v (η (Complex.equivRealProdCLM z))

private theorem adjointCoordinate_re (J : AlmostComplexStructure V) (v w : V) :
    (adjointCoordinateL J v w).re = ⟪v, w⟫ := by
  simp [adjointCoordinateL, Complex.mul_re, smul_eq_mul]

private theorem adjointCoordinate_im (J : AlmostComplexStructure V) (v w : V) :
    (adjointCoordinateL J v w).im = -⟪J v, w⟫ := by
  simp [adjointCoordinateL, Complex.mul_im, smul_eq_mul]

private theorem re_mul_adjointCoordinate (J : AlmostComplexStructure V) (v w : V) (a : ℂ) :
    (a * adjointCoordinateL J v w).re = ⟪w, complexTestLine J v a⟫ := by
  rw [Complex.mul_re, adjointCoordinate_re, adjointCoordinate_im, complexTestLine_apply,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm w v,
    real_inner_comm w (J v)]
  ring

private def complexTestCR (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ ψ z 1 + I * fderiv ℝ ψ z I

private theorem complexTestCR_zero_of_notMem_tsupport {ψ : ℂ → ℂ} {z : ℂ}
    (hz : z ∉ tsupport ψ) : complexTestCR ψ z = 0 := by
  simp [complexTestCR, fderiv_of_notMem_tsupport ℝ hz]

private theorem complexTestCR_continuous {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    Continuous (complexTestCR ψ) :=
  ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
    (continuous_const.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const))

private theorem complexTestCR_compact {ψ : ℂ → ℂ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (complexTestCR ψ) := by
  refine hψ.mono' fun z hz ↦ ?_
  by_contra h
  exact hz (complexTestCR_zero_of_notMem_tsupport h)

variable [FiniteDimensional ℝ V]

private theorem nativeConstantStrip_annihilator_pairing_smooth
    {q : ℝ≥0∞} (η : StripLp (E := V) q)
    (hann : ∀ x : StripW1p 0 planes 4,
      (∫ z, ⟪η z, nativeConstantStripDbarFour F₀ F₁ J x z⟫ ∂(volume.restrict Floer.openStrip)) = 0)
    (ξ : Point → V) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hξc : HasCompactSupport ξ)
    (hb₀ : ∀ s, ξ (s, 0) ∈ F₀) (hb₁ : ∀ s, ξ (s, 1) ∈ F₁) :
    (∫ z, ⟪η z, constantStripCRDefect J ξ z⟫ ∂nativeStripMeasure) = 0 := by
  obtain ⟨x, -, hx⟩ := exists_nativeConstantStripFour_of_compactSmooth
    (J := J) hξ hξc hb₀ hb₁
  exact (integral_congr_ae (hx.symm.mono fun z hz ↦ congrArg (inner ℝ (η z)) hz)).trans
    (hann x)

omit [FiniteDimensional ℝ V] in
private theorem weak_lowerBoundary_of_pairing_smooth
    {q : ℝ≥0∞} (hq : 1 ≤ q) (η : Point → V) (hη : MemLp η q nativeStripMeasure)
    (hann : ∀ ξ : Point → V, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ →
      (∀ s, ξ (s, 0) ∈ F₀) → (∀ s, ξ (s, 1) ∈ F₁) →
      (∫ z, ⟪η z, constantStripCRDefect J ξ z⟫ ∂nativeStripMeasure) = 0)
    (v : V) (hv : v ∈ F₀) :
    HasWeakConjWirtingerDerivRealBoundaryOn stripLowerBoundaryOpen
      (stripAdjointCoordinate J v η) 0 := by
  let e := Complex.equivRealProdCLM
  let ζ := stripAdjointCoordinate J v η
  have hζLp : MemLp ζ q complexStripMeasure :=
    (adjointCoordinateL J v).comp_memLp'
      (hη.comp_measurePreserving measurePreserving_complexStrip_native)
  have hζLocal := hζLp.locallyIntegrable hq
  have hSub : (stripLowerBoundaryOpen : Set ℂ) ∩ upperHalf ⊆ stripBand :=
    fun _ hz ↦ ⟨hz.2, hz.1.2.le⟩
  have hζUpper : LocallyIntegrableOn ζ ((stripLowerBoundaryOpen : Set ℂ) ∩ upperHalf) :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict hζLocal).mono_set hSub
  apply hasWeakConjWirtingerDerivRealBoundaryOn_iff.2
  refine ⟨inferInstance, hζUpper, locallyIntegrableOn_zero, fun ψ hreal ↦ ?_⟩
  let L := complexTestLine J v
  let ξ : Point → V := L ∘ ψ ∘ e.symm
  have hξ : ContDiff ℝ (⊤ : ℕ∞) ξ := L.contDiff.comp (ψ.contDiff.comp e.symm.contDiff)
  have hξc : HasCompactSupport ξ :=
    (ψ.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph).comp_left (g := L) L.map_zero
  have hξ₀ (r : ℝ) : ξ (r, 0) ∈ F₀ := by
    have he : e.symm (r, 0) = (r : ℂ) := by simp [e, Complex.equivRealProdCLM_symm_apply]
    change L (ψ (e.symm (r, 0))) ∈ F₀
    rw [he, show L (ψ (r : ℂ)) = _ from complexTestLine_apply J v _, hreal, zero_smul, add_zero]
    exact F₀.smul_mem ((ψ (r : ℂ)).re) hv
  have hξ₁ (r : ℝ) : ξ (r, 1) ∈ F₁ := by
    have he : e.symm (r, 1) = (r : ℂ) + I := by simp [e, Complex.equivRealProdCLM_symm_apply]
    have hn : (r : ℂ) + I ∉ stripLowerBoundaryOpen := by
      change ¬(-1 < ((r : ℂ) + I).im ∧ ((r : ℂ) + I).im < 1)
      simp
    have hzero : ψ ((r : ℂ) + I) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz ↦ hn (ψ.tsupport_subset hz))
    change L (ψ (e.symm (r, 1))) ∈ F₁
    rw [he, hzero, map_zero]
    exact F₁.zero_mem
  have hD (z : ℂ) : fderiv ℝ ξ (e z) =
      L.comp ((fderiv ℝ (ψ : ℂ → ℂ) z).comp e.symm.toContinuousLinearMap) := by
    have h := (ψ.contDiff.differentiable (by simp) (e.symm (e z))).hasFDerivAt.comp
      (e z) e.symm.hasFDerivAt
    simpa only [e.symm_apply_apply] using (L.hasFDerivAt.comp (e z) h).fderiv
  have hDefect (z : ℂ) : constantStripCRDefect J ξ (e z) = L (complexTestCR ψ z) := by
    simp only [constantStripCRDefect, stdComplexLineReal_eq, stdComplexLineImag_eq,
      hD, ContinuousLinearMap.comp_apply]
    have hₛ : e.symm (1, 0) = (1 : ℂ) := by simpa using Complex.equivRealProdCLM_symm_apply (1, 0)
    have hₜ : e.symm (0, 1) = I := by simpa using Complex.equivRealProdCLM_symm_apply (0, 1)
    rw [show e.symm.toContinuousLinearMap (1, 0) = 1 from hₛ,
      show e.symm.toContinuousLinearMap (0, 1) = I from hₜ]
    simp only [L, complexTestCR, map_add, complexTestLine_mul_I]
  let w := complexTestCR (ψ : ℂ → ℂ)
  let f : ℂ → ℂ := fun z ↦ w z * ζ z
  have hf : Integrable f complexStripMeasure :=
    hζLocal.integrable_smul_left_of_hasCompactSupport
      (complexTestCR_continuous (ψ.contDiff.of_le (by simp))) (complexTestCR_compact ψ.hasCompactSupport)
  have hpair (z : ℂ) : (f z).re = ⟪η (e z), constantStripCRDefect J ξ (e z)⟫ := by
    rw [hDefect]
    exact re_mul_adjointCoordinate J v (η (e z)) (w z)
  have hInt : (∫ z, f z ∂complexStripMeasure).re = 0 := by
    change Complex.reCLM (∫ z, f z ∂complexStripMeasure) = 0
    rw [← Complex.reCLM.integral_comp_comm hf]
    calc (∫ z, Complex.reCLM (f z) ∂complexStripMeasure)
        = ∫ z, ⟪η (e z), constantStripCRDefect J ξ (e z)⟫ ∂complexStripMeasure :=
          integral_congr_ae (Eventually.of_forall hpair)
      _ = ∫ z, ⟪η z, constantStripCRDefect J ξ z⟫ ∂nativeStripMeasure :=
          measurePreserving_complexStrip_native.integral_comp e.toHomeomorph.measurableEmbedding
            (fun z ↦ ⟪η z, constantStripCRDefect J ξ z⟫)
      _ = 0 := hann ξ hξ hξc hξ₀ hξ₁
  have hmeasH : MeasurableSet upperHalf :=
    measurableSet_le measurable_const Complex.measurable_im
  have hmeasStrip : MeasurableSet stripBand :=
    hmeasH.inter (measurableSet_le Complex.measurable_im measurable_const)
  have hIntUpper : (∫ z in upperHalf, f z) = ∫ z, f z ∂complexStripMeasure := by
    change (∫ z in upperHalf, f z) = ∫ z in stripBand, f z
    rw [← integral_indicator hmeasH, ← integral_indicator hmeasStrip]
    apply integral_congr_ae
    refine Eventually.of_forall fun z ↦ ?_
    by_cases hz : z ∈ upperHalf
    · by_cases hband : z ∈ stripBand
      · rw [indicator_of_mem hz, indicator_of_mem hband]
      · have hz' : z ∉ stripLowerBoundaryOpen := fun h ↦ hband ⟨hz, h.2.le⟩
        have hW : w z = 0 :=
          complexTestCR_zero_of_notMem_tsupport fun hs ↦ hz' (ψ.tsupport_subset hs)
        simp [f, indicator_of_mem hz, indicator_of_notMem hband, hW]
    · have hband : z ∉ stripBand := fun h ↦ hz h.1
      rw [indicator_of_notMem hz, indicator_of_notMem hband]
  have hLine (z a : ℂ) : lineDeriv ℝ (ψ : ℂ → ℂ) z a = fderiv ℝ (ψ : ℂ → ℂ) z a :=
    (ψ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv
  simp only [hLine, Pi.zero_apply, smul_eq_mul, mul_zero, integral_zero, map_zero, smul_zero]
  change realPart (∫ z in upperHalf, f z) = 0
  rw [hIntUpper]
  apply Subtype.ext
  rw [realPart_apply_coe, ZeroMemClass.coe_zero]
  have hsum : (∫ z, f z ∂complexStripMeasure) + star (∫ z, f z ∂complexStripMeasure) = 0 := by
    apply Complex.ext <;> simp [hInt]
  rw [hsum, smul_zero]

/-- A continuous annihilator of the actual native operator satisfies the weak real-boundary
equation in every scalar coordinate along the bottom plane. -/
theorem nativeConstantStrip_annihilator_weak_lowerBoundary
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (η : StripLp (E := V) q)
    (hann : ∀ x : StripW1p 0 planes 4,
      (∫ z, ⟪η z, nativeConstantStripDbarFour F₀ F₁ J x z⟫ ∂(volume.restrict Floer.openStrip)) = 0)
    (v : V) (hv : v ∈ F₀) :
    HasWeakConjWirtingerDerivRealBoundaryOn stripLowerBoundaryOpen
      (stripAdjointCoordinate J v η) 0 :=
  weak_lowerBoundary_of_pairing_smooth Fact.out η (Lp.memLp η)
    (nativeConstantStrip_annihilator_pairing_smooth η hann) v hv

/-- The bottom-plane scalar coordinate of an annihilator is holomorphic through the edge. -/
theorem exists_holomorphic_lowerCoordinate_nativeConstantStrip_annihilator
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (η : StripLp (E := V) q)
    (hann : ∀ x : StripW1p 0 planes 4,
      (∫ z, ⟪η z, nativeConstantStripDbarFour F₀ F₁ J x z⟫ ∂(volume.restrict Floer.openStrip)) = 0)
    (v : V) (hv : v ∈ F₀) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h stripLowerBoundaryOpen ∧
      (∀ z ∈ stripLowerBoundaryOpen, h (conj z) = conj (h z)) ∧
      (∀ r : ℝ, (r : ℂ) ∈ stripLowerBoundaryOpen → star (h r) = h r) ∧
      stripAdjointCoordinate J v η =ᵐ[volume.restrict
        ((stripLowerBoundaryOpen : Set ℂ) ∩ {z | 0 ≤ z.im})] h := by
  have hweak := nativeConstantStrip_annihilator_weak_lowerBoundary η hann v hv
  obtain ⟨h, hh, hsym, hre, hae⟩ := hweak.exists_differentiableOn_ae_eq stripLowerBoundaryOpen_conj
  exact ⟨h, hh, hsym, hre, hae⟩

private def stripHalfTurnProd : Point ≃ₜ Point :=
  (Homeomorph.neg Point).trans (Homeomorph.addLeft (0, 1))

private theorem coe_stripHalfTurnProd : (stripHalfTurnProd : Point → Point) =
    fun z ↦ ((0, 1) : Point) - z := by
  funext z
  simp [stripHalfTurnProd, sub_eq_add_neg]

private theorem stripHalfTurnProd_apply (z : Point) :
    stripHalfTurnProd z = (-z.1, 1 - z.2) := by
  rw [coe_stripHalfTurnProd]
  change (0 - z.1, 1 - z.2) = _
  rw [zero_sub]

private theorem stripHalfTurnProd_involutive : Involutive stripHalfTurnProd := by
  intro z
  rw [coe_stripHalfTurnProd]
  exact sub_sub_cancel _ _

private theorem measurePreserving_stripHalfTurnProd :
    MeasurePreserving stripHalfTurnProd nativeStripMeasure nativeStripMeasure := by
  let : (volume : Measure Point).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let : (volume : Measure Point).IsNegInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hVol : MeasurePreserving stripHalfTurnProd (volume : Measure Point) volume := by
    rw [coe_stripHalfTurnProd]
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure Point) (0, 1)).comp
        (Measure.measurePreserving_neg (volume : Measure Point))
  have hPre : stripHalfTurnProd ⁻¹' Floer.openStrip = Floer.openStrip := by
    ext z
    change (stripHalfTurnProd z).2 ∈ Ioo (0 : ℝ) 1 ↔ z.2 ∈ Ioo (0 : ℝ) 1
    rw [stripHalfTurnProd_apply]
    change (0 < 1 - z.2 ∧ 1 - z.2 < 1) ↔ (0 < z.2 ∧ z.2 < 1)
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have h := hVol.restrict_preimage_emb stripHalfTurnProd.measurableEmbedding Floer.openStrip
  rw [hPre] at h
  exact h

private theorem contDiff_stripHalfTurnProd : ContDiff ℝ (⊤ : ℕ∞) stripHalfTurnProd := by
  rw [coe_stripHalfTurnProd]
  exact contDiff_const.sub contDiff_id

omit [FiniteDimensional ℝ V] in
private theorem constantStripCRDefect_comp_halfTurn {ξ : Point → V}
    (hξ : Differentiable ℝ ξ) (z : Point) :
    constantStripCRDefect J (ξ ∘ stripHalfTurnProd) z =
      -constantStripCRDefect J ξ (stripHalfTurnProd z) := by
  have hFlip : HasFDerivAt stripHalfTurnProd (-ContinuousLinearMap.id ℝ Point) z := by
    rw [coe_stripHalfTurnProd]
    exact (hasFDerivAt_id z).const_sub (0, 1)
  have hd : fderiv ℝ (ξ ∘ stripHalfTurnProd) z = -fderiv ℝ ξ (stripHalfTurnProd z) := by
    rw [((hξ (stripHalfTurnProd z)).hasFDerivAt.comp z hFlip).fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp
  simp only [constantStripCRDefect, hd, neg_apply]
  change -fderiv ℝ ξ (stripHalfTurnProd z) _ +
    J.toLinearMap (-fderiv ℝ ξ (stripHalfTurnProd z) _) = _
  rw [map_neg, neg_add]

/-- The conjugate scalar coordinate in the complex half-turn chart at the top boundary. -/
def stripAdjointUpperCoordinate (J : AlmostComplexStructure V) (v : V) (η : (ℝ × ℝ) → V) :
    ℂ → ℂ :=
  stripAdjointCoordinate J v (fun z ↦ η (-z.1, 1 - z.2))

/-- The top-plane scalar coordinate obeys the same weak real-boundary equation
after the simultaneous reversal of the longitudinal and transverse coordinates. -/
theorem nativeConstantStrip_annihilator_weak_upperBoundary
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (η : StripLp (E := V) q)
    (hann : ∀ x : StripW1p 0 planes 4,
      (∫ z, ⟪η z, nativeConstantStripDbarFour F₀ F₁ J x z⟫ ∂(volume.restrict Floer.openStrip)) = 0)
    (v : V) (hv : v ∈ F₁) :
    HasWeakConjWirtingerDerivRealBoundaryOn stripLowerBoundaryOpen
      (stripAdjointUpperCoordinate J v η) 0 := by
  have hη : MemLp (η ∘ stripHalfTurnProd) q nativeStripMeasure :=
    (Lp.memLp η).comp_measurePreserving measurePreserving_stripHalfTurnProd
  have hflip (ξ : Point → V) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hξK : HasCompactSupport ξ)
      (hξ₀ : ∀ s, ξ (s, 0) ∈ F₁) (hξ₁ : ∀ s, ξ (s, 1) ∈ F₀) :
      (∫ z, ⟪(η ∘ stripHalfTurnProd) z, constantStripCRDefect J ξ z⟫ ∂nativeStripMeasure) = 0 := by
    let w := ξ ∘ stripHalfTurnProd
    have hw : ContDiff ℝ (⊤ : ℕ∞) w := hξ.comp contDiff_stripHalfTurnProd
    have hwK : HasCompactSupport w := hξK.comp_homeomorph stripHalfTurnProd
    have hw₀ (s : ℝ) : w (s, 0) ∈ F₀ := by
      simpa only [w, Function.comp_apply, stripHalfTurnProd_apply, sub_zero] using hξ₁ (-s)
    have hw₁ (s : ℝ) : w (s, 1) ∈ F₁ := by
      simpa only [w, Function.comp_apply, stripHalfTurnProd_apply, sub_self] using hξ₀ (-s)
    have hW := nativeConstantStrip_annihilator_pairing_smooth η hann w hw hwK hw₀ hw₁
    have hInt : (∫ z, ⟪η (stripHalfTurnProd z),
        constantStripCRDefect J w (stripHalfTurnProd z)⟫ ∂nativeStripMeasure) = 0 :=
      (measurePreserving_stripHalfTurnProd.integral_comp stripHalfTurnProd.measurableEmbedding
        (fun z ↦ ⟪η z, constantStripCRDefect J w z⟫)).trans hW
    have hd (z : Point) : constantStripCRDefect J w (stripHalfTurnProd z) =
        -constantStripCRDefect J ξ z := by
      rw [show w = ξ ∘ stripHalfTurnProd from rfl,
        constantStripCRDefect_comp_halfTurn (hξ.differentiable (by simp)),
        stripHalfTurnProd_involutive]
    simp_rw [hd, inner_neg_right, integral_neg, neg_eq_zero] at hInt
    exact hInt
  have heq : (η ∘ stripHalfTurnProd : Point → V) = fun z ↦ η (-z.1, 1 - z.2) := by
    funext z
    rw [Function.comp_apply, stripHalfTurnProd_apply]
  rw [stripAdjointUpperCoordinate, ← heq]
  exact weak_lowerBoundary_of_pairing_smooth Fact.out _ hη hflip v hv

/-- The top-plane scalar coordinate of an annihilator is holomorphic through the edge. -/
theorem exists_holomorphic_upperCoordinate_nativeConstantStrip_annihilator
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (η : StripLp (E := V) q)
    (hann : ∀ x : StripW1p 0 planes 4,
      (∫ z, ⟪η z, nativeConstantStripDbarFour F₀ F₁ J x z⟫ ∂(volume.restrict Floer.openStrip)) = 0)
    (v : V) (hv : v ∈ F₁) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h stripLowerBoundaryOpen ∧
      (∀ z ∈ stripLowerBoundaryOpen, h (conj z) = conj (h z)) ∧
      (∀ r : ℝ, (r : ℂ) ∈ stripLowerBoundaryOpen → star (h r) = h r) ∧
      stripAdjointUpperCoordinate J v η =ᵐ[volume.restrict
        ((stripLowerBoundaryOpen : Set ℂ) ∩ {z | 0 ≤ z.im})] h := by
  have hweak := nativeConstantStrip_annihilator_weak_upperBoundary η hann v hv
  obtain ⟨h, hh, hsym, hre, hae⟩ := hweak.exists_differentiableOn_ae_eq stripLowerBoundaryOpen_conj
  exact ⟨h, hh, hsym, hre, hae⟩

end JainFirst.Native.Slice.Block
