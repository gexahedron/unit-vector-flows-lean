module

public import JainFirst.Native.BlockF2NativeDerivative
public import JainFirst.Native.BlockF2StripDuality
public import JainFirst.Native.BlockF2AdjointReconstruction
public import JainFirst.Native.BlockF2AdjointGluing
public import JainFirst.Native.BlockF2AdjointExhaustion
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2L4ValueEstimate
import all JainFirst.Native.BlockF2StripDerivative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2AdjointBoundary
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Surjectivity of the unweighted native constant strip

Reconstruct the actual conjugate-exponent annihilator on both strip collars.
The glued field has finite `L⁴` value and solves the classical adjoint equation.
After reversing the longitudinal coordinate, the exhaustion lemma forces it
to vanish, giving surjectivity on the literal native carrier.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexConjugate ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2 TauCeti.StripSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private abbrev Point := ℝ × ℝ
private abbrev nativeMeasure : Measure Point := volume.restrict Floer.openStrip
private abbrev complexOpen : Set ℂ := {z | 0 < z.im ∧ z.im < 1}
private abbrev complexOpenMeasure : Measure ℂ := volume.restrict complexOpen

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem isOpen_complexOpen : IsOpen complexOpen :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

private theorem complexOpen_subset_lowerClosedPart :
    complexOpen ⊆ (stripLowerBoundaryOpen : Set ℂ) ∩ {z | 0 ≤ z.im} :=
  fun _ hz ↦ ⟨⟨by linarith [hz.1], hz.2⟩, hz.1.le⟩

private theorem measurePreserving_complexOpenStrip :
    MeasurePreserving Complex.measurableEquivRealProd complexOpenMeasure nativeMeasure := by
  have hp : Complex.measurableEquivRealProd ⁻¹' Floer.openStrip = complexOpen := by
    ext z
    change (Complex.measurableEquivRealProd z).2 ∈ Ioo (0 : ℝ) 1 ↔ z ∈ complexOpen
    rw [Complex.measurableEquivRealProd_apply]
    rfl
  have h := Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding Floer.openStrip
  rw [hp] at h
  exact h

private theorem measurePreserving_stripFlip_open :
    MeasurePreserving stripFlip complexOpenMeasure complexOpenMeasure := by
  have hVol : MeasurePreserving stripFlip (volume : Measure ℂ) volume := by
    rw [coe_stripFlip]
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℂ) I).comp
        (Measure.measurePreserving_neg (volume : Measure ℂ))
  have hpre : stripFlip ⁻¹' complexOpen = complexOpen := by
    ext z
    change (0 < (stripFlip z).im ∧ (stripFlip z).im < 1) ↔ (0 < z.im ∧ z.im < 1)
    rw [stripFlip_apply, Complex.sub_im, I_im]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have h := hVol.restrict_preimage_emb stripFlip.measurableEmbedding complexOpen
  rw [hpre] at h
  exact h

private def stripReflectS : Point ≃L[ℝ] Point :=
  (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)

private theorem stripReflectS_apply (z : Point) : stripReflectS z = (-z.1, z.2) := rfl

private theorem stripReflectS_involutive : Involutive stripReflectS := by
  intro z
  rw [stripReflectS_apply, stripReflectS_apply, neg_neg]

private theorem measurePreserving_stripReflectS :
    MeasurePreserving stripReflectS nativeMeasure nativeMeasure := by
  have hVol : MeasurePreserving stripReflectS (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have hp : stripReflectS ⁻¹' Floer.openStrip = Floer.openStrip := by
    ext z
    change (stripReflectS z).2 ∈ Ioo (0 : ℝ) 1 ↔ z.2 ∈ Ioo (0 : ℝ) 1
    rw [stripReflectS_apply]
  have h := hVol.restrict_preimage_emb stripReflectS.toHomeomorph.measurableEmbedding Floer.openStrip
  rw [hp] at h
  exact h

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {F₀ F₁ : Submodule ℝ V} {J : AlmostComplexStructure V} {form : SymplecticForm V}

local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) F₁ F₀)

private theorem exists_smooth_nativeStrip_adjointRepresentative
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (hL₀ : form.IsLagrangian F₀) (hL₁ : form.IsLagrangian F₁)
    (η : StripLp (E := V) q)
    (hann : ∀ x : StripW1p 0 planes 4,
      (∫ z, ⟪η z, nativeConstantStripDbarFour F₀ F₁ J x z⟫ ∂nativeMeasure) = 0) :
    ∃ (w : ℂ → V) (K : ℝ), ContDiff ℝ 2 w ∧
      (∀ r : ℝ, w r ∈ F₀) ∧ (∀ r : ℝ, w ((r : ℂ) + I) ∈ F₁) ∧
      (∀ z ∈ complexOpen, fderiv ℝ w z 1 = J (fderiv ℝ w z I)) ∧
      (∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 → ‖w z‖ ≤ K) ∧
      w =ᵐ[complexOpenMeasure] fun z ↦ η (Complex.equivRealProdCLM z) := by
  obtain ⟨lo, K₀, hlo, hloTrace, hloPDE, hloBound, hloAE⟩ :=
    exists_adjointRepresentative_of_scalarSchwarz Fact.out hq_top hg hL₀ η (Lp.memLp η)
      (exists_holomorphic_lowerCoordinate_nativeConstantStrip_annihilator η hann)
  let ηflip : Point → V := fun z ↦ η (-z.1, 1 - z.2)
  have hηflip : MemLp ηflip q nativeMeasure := by
    have h := (Lp.memLp η).comp_measurePreserving measurePreserving_stripHalfTurnProd
    simpa only [ηflip, Function.comp_def, stripHalfTurnProd_apply] using h
  obtain ⟨top, K₁, htop, htopTrace, -, htopBound, htopAE⟩ :=
    exists_adjointRepresentative_of_scalarSchwarz Fact.out hq_top hg hL₁ ηflip hηflip
      (exists_holomorphic_upperCoordinate_nativeConstantStrip_annihilator η hann)
  let up := top ∘ stripFlip
  have hup : ContDiffOn ℝ 2 up {z : ℂ | 0 < z.im ∧ z.im < 2} := by
    have hσ : ContDiff ℝ 2 stripFlip := by
      rw [coe_stripFlip]
      exact contDiff_const.sub contDiff_id
    refine (htop.of_le (by simp)).comp hσ.contDiffOn ?_
    intro z hz
    change 0 < z.im ∧ z.im < 2 at hz
    change -1 < (stripFlip z).im ∧ (stripFlip z).im < 1
    rw [stripFlip_apply, Complex.sub_im, I_im]
    constructor <;> linarith [hz.1, hz.2]
  have hLoOpen := hloAE.filter_mono
    (ae_mono (Measure.restrict_mono_set volume complexOpen_subset_lowerClosedPart))
  have hTopOpen := htopAE.filter_mono
    (ae_mono (Measure.restrict_mono_set volume complexOpen_subset_lowerClosedPart))
  have hupAE : up =ᵐ[complexOpenMeasure] fun z ↦ η (Complex.equivRealProdCLM z) := by
    filter_upwards [measurePreserving_stripFlip_open.quasiMeasurePreserving.ae hTopOpen] with z hz
    change up z = ηflip (Complex.equivRealProdCLM (stripFlip z)) at hz
    rw [hz]
    simp [ηflip, stripFlip_apply, Complex.equivRealProdCLM_apply, Complex.sub_re, Complex.sub_im]
  have hEq : EqOn lo up complexOpen :=
    Measure.eqOn_open_of_ae_eq (hLoOpen.trans hupAE.symm) isOpen_complexOpen
      (hlo.continuousOn.mono fun _ hz ↦ (complexOpen_subset_lowerClosedPart hz).1)
      (hup.continuousOn.mono fun _ hz ↦ ⟨hz.1, hz.2.trans (by norm_num)⟩)
  obtain ⟨w, hw, hwlo, hwup, hwOpen⟩ :=
    exists_globalStripField_of_matching_edgeFields (hlo.of_le (by simp)) hup hEq
  refine ⟨w, max K₀ K₁, hw, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [hwlo (show (r : ℂ) ∈ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1 / 2} from by
      simp)]
    exact hloTrace r
  · intro r
    rw [hwup (show (r : ℂ) + I ∈ {z : ℂ | 1 / 2 ≤ z.im ∧ z.im ≤ 1} from by
      simp; norm_num)]
    change top (stripFlip ((r : ℂ) + I)) ∈ F₁
    rw [stripFlip_apply, show I - ((r : ℂ) + I) = ((-r : ℝ) : ℂ) by push_cast; ring]
    exact htopTrace (-r)
  · intro z hz
    have he : w =ᶠ[𝓝 z] lo :=
      (show ∀ᶠ y in 𝓝 z, y ∈ complexOpen from isOpen_complexOpen.mem_nhds hz).mono fun _ hy ↦ hwOpen hy
    rw [he.fderiv_eq]
    exact hloPDE z (complexOpen_subset_lowerClosedPart hz).1
  · intro z hz₀ hz₁
    by_cases hz : z.im ≤ 1 / 2
    · rw [hwlo (show z ∈ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1 / 2} from ⟨hz₀, hz⟩)]
      exact (hloBound z hz₀ hz).trans (le_max_left _ _)
    · rw [hwup (show z ∈ {z : ℂ | 1 / 2 ≤ z.im ∧ z.im ≤ 1} from
        ⟨(lt_of_not_ge hz).le, hz₁⟩)]
      change ‖top (stripFlip z)‖ ≤ max K₀ K₁
      refine (htopBound (stripFlip z) ?_ ?_).trans (le_max_right _ _)
      · rw [stripFlip_apply, Complex.sub_im, I_im]
        linarith
      · rw [stripFlip_apply, Complex.sub_im, I_im]
        linarith [lt_of_not_ge hz]
  · filter_upwards [hLoOpen, ae_restrict_mem isOpen_complexOpen.measurableSet] with z hz hmem
    exact (hwOpen hmem).trans hz

/-- Every finite (L^q) annihilator with (1le qle 4) vanishes on the actual
constant native strip carrier for disjoint compatible Lagrangian planes. -/
theorem nativeConstantStrip_annihilator_eq_zero
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≤ 4)
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (hL₀ : form.IsLagrangian F₀) (hL₁ : form.IsLagrangian F₁) (htrans : Disjoint F₀ F₁)
    (η : StripLp (E := V) q)
    (hann : ∀ x : StripW1p 0 planes 4,
      (∫ z, ⟪η z, nativeConstantStripDbarFour F₀ F₁ J x z⟫ ∂(volume.restrict Floer.openStrip)) = 0) :
    η = 0 := by
  have hq_top : q ≠ ⊤ := (hq.trans_lt (by norm_num)).ne
  obtain ⟨w, K, hw, hw₀, hw₁, hwPDE, hwBound, hwAE⟩ :=
    exists_smooth_nativeStrip_adjointRepresentative hq_top hg hL₀ hL₁ η hann
  let e := Complex.equivRealProdCLM
  let ψ : Point ≃L[ℝ] ℂ := stripReflectS.trans e.symm
  let u : Point → V := w ∘ ψ
  have hu : ContDiff ℝ 2 u := hw.comp ψ.contDiff
  have hψ (z : Point) : ψ z = e.symm (-z.1, z.2) := by
    change e.symm (stripReflectS z) = _
    rw [stripReflectS_apply]
  have hψIm (z : Point) : (ψ z).im = z.2 := by
    simp [hψ, e, Complex.equivRealProdCLM_symm_apply, Complex.mul_im]
  have hu₀ (r : ℝ) : u (r, 0) ∈ F₀ := by
    change w (ψ (r, 0)) ∈ F₀
    simpa [hψ, e, Complex.equivRealProdCLM_symm_apply] using hw₀ (-r)
  have hu₁ (r : ℝ) : u (r, 1) ∈ F₁ := by
    change w (ψ (r, 1)) ∈ F₁
    simpa [hψ, e, Complex.equivRealProdCLM_symm_apply] using hw₁ (-r)
  have hMPψ : MeasurePreserving ψ nativeMeasure complexOpenMeasure :=
    measurePreserving_complexOpenStrip.symm.comp measurePreserving_stripReflectS
  have huAE : u =ᵐ[nativeMeasure] fun z ↦ η (stripReflectS z) := by
    filter_upwards [hMPψ.quasiMeasurePreserving.ae hwAE] with z hz
    have heq : e (ψ z) = stripReflectS z := e.apply_symm_apply _
    exact hz.trans (congrArg (fun y : Point ↦ η y) heq)
  have hLp : MemLp u q nativeMeasure :=
    MemLp.ae_eq huAE.symm ((Lp.memLp η).comp_measurePreserving measurePreserving_stripReflectS)
  have huBound : ∀ᵐ z ∂nativeMeasure, ‖u z‖ ≤ max K 0 := by
    filter_upwards [stripOpen_ae] with z hz
    have hz' : z.2 ∈ Ioo (0 : ℝ) 1 := hz
    change ‖w (ψ z)‖ ≤ max K 0
    exact (hwBound (ψ z) (hψIm z ▸ hz'.1.le) (hψIm z ▸ hz'.2.le)).trans (le_max_left _ _)
  have hLpFour : MemLp u 4 nativeMeasure :=
    memLp_of_memLp_of_ae_norm_bound_of_le (ne_of_gt (zero_lt_one.trans_le Fact.out))
      (by norm_num) hq hLp (le_max_right _ _) huBound
  have huPDE : constantStripCRDefect J u =ᵐ[nativeMeasure] 0 := by
    filter_upwards [stripOpen_ae] with z hz
    have hmem : ψ z ∈ complexOpen := by
      change 0 < (ψ z).im ∧ (ψ z).im < 1
      rwa [hψIm]
    have hD : fderiv ℝ u z = (fderiv ℝ w (ψ z)).comp ψ.toContinuousLinearMap :=
      ((hw.differentiable (by norm_num) (ψ z)).hasFDerivAt.comp z ψ.hasFDerivAt).fderiv
    have hₛ : ψ.toContinuousLinearMap (1, 0) = (-1 : ℂ) := by
      change ψ (1, 0) = _
      simp [hψ, e, Complex.equivRealProdCLM_symm_apply]
    have hₜ : ψ.toContinuousLinearMap (0, 1) = I := by
      change ψ (0, 1) = _
      simp [hψ, e, Complex.equivRealProdCLM_symm_apply]
    change constantStripCRDefect J u z = 0
    rw [constantStripCRDefect, stdComplexLineReal_eq, stdComplexLineImag_eq, hD,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hₛ, hₜ, map_neg,
      hwPDE (ψ z) hmem, neg_add_cancel]
  have huZero : u =ᵐ[nativeMeasure] (0 : Point → V) := by
    have hm : stripMeasure = nativeMeasure := measure_eq_native_open
    have hLpFour' : MemLp u 4 stripMeasure := hm ▸ hLpFour
    have hPDE' : constantStripCRDefect J u =ᵐ[stripMeasure] 0 := hm ▸ huPDE
    rw [← hm]
    exact ae_eq_zero_of_memLp_homogeneousConstantStripFour hg hL₀.isIsotropic hL₁.isIsotropic
      htrans hu hu₀ hu₁ hLpFour' hPDE'
  have hflipZero := huAE.symm.trans huZero
  apply Lp.ext
  filter_upwards [measurePreserving_stripReflectS.quasiMeasurePreserving.ae hflipZero,
    Lp.coeFn_zero V q nativeMeasure] with z hz hZero
  change η (stripReflectS (stripReflectS z)) = 0 at hz
  rw [stripReflectS_involutive] at hz
  exact hz.trans hZero.symm

private theorem four_eq_ofReal : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num

local instance fourThirds_atLeastOne : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 / 3)) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

local instance fourThirds_conjugate_four : (ENNReal.ofReal (4 / 3)).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff]
  rw [four_eq_ofReal, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
  norm_num

/-- The unweighted constant strip is onto its actual (L^4) target. -/
theorem nativeConstantStripDbarFour_surjective
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (hL₀ : form.IsLagrangian F₀) (hL₁ : form.IsLagrangian F₁) (htrans : Disjoint F₀ F₁) :
    Surjective (nativeConstantStripDbarFour F₀ F₁ J) := by
  let D := nativeConstantStripDbarFour F₀ F₁ J
  have hqLe : ENNReal.ofReal (4 / 3) ≤ (4 : ℝ≥0∞) := by
    calc ENNReal.ofReal (4 / 3) ≤ ENNReal.ofReal 4 := ENNReal.ofReal_le_ofReal (by norm_num)
      _ = 4 := four_eq_ofReal.symm
  have hDense : DenseRange D := denseRange_of_zero_realInner_annihilator
    (q := ENNReal.ofReal (4 / 3)) (by norm_num) (by norm_num) D
    (nativeConstantStrip_annihilator_eq_zero hqLe hg hL₀ hL₁ htrans)
  have hClosed : IsClosed (Set.range D) := isClosed_range_nativeConstantStripDbarFour hg hL₀ hL₁ htrans
  intro y
  have hy : y ∈ closure (Set.range D) := hDense y
  change y ∈ Set.range D
  rwa [hClosed.closure_eq] at hy

/-- The actual unweighted constant strip differential as a continuous real-linear equivalence. -/
def nativeConstantStripDbarFourEquiv
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (hL₀ : form.IsLagrangian F₀) (hL₁ : form.IsLagrangian F₁) (htrans : Disjoint F₀ F₁) :
    StripW1p 0 planes 4 ≃L[ℝ] StripLp (E := V) 4 := by
  let : CompleteSpace (StripW1p 0 planes 4) := Submodule.topologicalClosure.completeSpace _
  let D := nativeConstantStripDbarFour F₀ F₁ J
  exact ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr (nativeConstantStripDbarFour_injective F₀ F₁ hg
      hL₀.isIsotropic hL₁.isIsotropic htrans))
    (LinearMap.range_eq_top.mpr (nativeConstantStripDbarFour_surjective hg hL₀ hL₁ htrans))

theorem nativeConstantStripDbarFourEquiv_toContinuousLinearMap
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (hL₀ : form.IsLagrangian F₀) (hL₁ : form.IsLagrangian F₁) (htrans : Disjoint F₀ F₁) :
    (nativeConstantStripDbarFourEquiv hg hL₀ hL₁ htrans).toContinuousLinearMap =
      nativeConstantStripDbarFour F₀ F₁ J := by
  let : CompleteSpace (StripW1p 0 planes 4) := Submodule.topologicalClosure.completeSpace _
  unfold nativeConstantStripDbarFourEquiv
  exact ContinuousLinearEquiv.coe_ofBijective _ _ _

end JainFirst.Native.Slice.Block
