module

public import JainFirst.Native.BlockF2HalfPlaneDerivative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Derivative control on a constant-plane strip core

Two transverse cutoffs reduce the closed strip estimate to the upper half-plane
estimate. The top edge is read using the complex affine map `z ↦ I - z`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev upperHalf : Set ℂ := {z | 0 ≤ z.im}
private abbrev stripBand : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ 1}
private abbrev stripVolume : Measure ℂ := volume.restrict stripBand

private theorem measurableSet_stripBand : MeasurableSet stripBand :=
  (measurableSet_le measurable_const Complex.measurable_im).inter
    (measurableSet_le Complex.measurable_im measurable_const)

private theorem stripBand_subset_upperHalf : stripBand ⊆ upperHalf :=
  fun _ hz ↦ hz.1

private theorem exists_stripTransition :
    ∃ (χ : ℝ → ℝ) (M : ℝ≥0),
      ContDiff ℝ 1 χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∀ t ≤ 1 / 3, χ t = 1) ∧ (∀ t ≥ 2 / 3, χ t = 0) ∧
      (∀ t, χ t + χ (1 - t) = 1) ∧ (∀ t, ‖fderiv ℝ χ t‖ ≤ M) := by
  let e (t : ℝ) := Real.smoothTransition (3 * t - 1)
  let χ (t : ℝ) := (1 + e (1 - t) - e t) / 2
  have he : ContDiff ℝ 1 e := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχ : ContDiff ℝ 1 χ :=
    ((contDiff_const.add (he.comp (contDiff_const.sub contDiff_id))).sub he).div_const 2
  have he₀ (t : ℝ) (ht : t ≤ 1 / 3) : e t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have he₁ (t : ℝ) (ht : 2 / 3 ≤ t) : e t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hχ₁ (t : ℝ) (ht : t ≤ 1 / 3) : χ t = 1 := by
    dsimp [χ]
    rw [he₀ t ht, he₁ (1 - t) (by linarith)]
    norm_num
  have hχ₀ (t : ℝ) (ht : 2 / 3 ≤ t) : χ t = 0 := by
    dsimp [χ]
    rw [he₁ t ht, he₀ (1 - t) (by linarith)]
    norm_num
  have hD : HasCompactSupport (fderiv ℝ χ) := by
    apply (isCompact_Icc (a := (1 / 3 : ℝ)) (b := 2 / 3)).of_isClosed_subset
      (isClosed_tsupport _)
    refine closure_minimal ?_ isClosed_Icc
    intro t ht
    constructor
    · by_contra h
      have heq : χ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        (gt_mem_nhds (lt_of_not_ge h)).mono fun s hs ↦ hχ₁ s hs.le
      exact ht (by simpa using heq.fderiv_eq (𝕜 := ℝ))
    · by_contra h
      have heq : χ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        (lt_mem_nhds (lt_of_not_ge h)).mono fun s hs ↦ hχ₀ s hs.le
      exact ht (by simpa using heq.fderiv_eq (𝕜 := ℝ))
  obtain ⟨M, hM⟩ := (hχ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support hD
  refine ⟨χ, ⟨M, (norm_nonneg _).trans (hM 0)⟩, hχ, ?_, hχ₁, hχ₀, ?_, hM⟩
  · intro t
    dsimp [χ, e]
    constructor <;> linarith [Real.smoothTransition.nonneg (3 * (1 - t) - 1),
      Real.smoothTransition.le_one (3 * (1 - t) - 1),
      Real.smoothTransition.nonneg (3 * t - 1), Real.smoothTransition.le_one (3 * t - 1)]
  · intro t
    dsimp [χ]
    rw [show 1 - (1 - t) = t by ring]
    ring

private theorem eLpNorm_stripIndicator_in_upper {F : Type*} [NormedAddCommGroup F]
    (f : ℂ → F) (p : ℝ≥0∞) :
    eLpNorm (stripBand.indicator f) p (volume.restrict upperHalf) =
      eLpNorm f p stripVolume := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_stripBand.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_stripBand,
    Set.inter_eq_self_of_subset_left stripBand_subset_upperHalf]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]

private abbrev cutoffField (χ : ℝ → ℝ) (u : ℂ → F) : ℂ → F := fun z ↦ χ z.im • u z

private theorem exists_lowerCutoff_derivativeBound {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {χ : ℝ → ℝ} {M : ℝ≥0} (hχ : ContDiff ℝ 1 χ)
    (hχrange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) (hχzero : ∀ t ≥ 2 / 3, χ t = 0)
    (hM : ∀ t, ‖fderiv ℝ χ t‖ ≤ M) :
    ∃ C : ℝ≥0, ∀ (κ : F →L[ℝ] F) (u : ℂ → F),
      (∀ x, ‖κ x‖ = ‖x‖) → (∀ x, κ (I • x) = -(I • κ x)) →
      ContDiff ℝ 1 u → HasCompactSupport u → (∀ r : ℝ, κ (u r) = u r) →
      eLpNorm (fderiv ℝ (cutoffField χ u)) p stripVolume ≤ (C : ℝ≥0∞) *
        (eLpNorm (fun z ↦ planeDbarRead F (fderiv ℝ u z)) p stripVolume +
          eLpNorm u p stripVolume) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_le_mul_upperHalfPlaneDbar (H := F) hp hp_top
  let N : ℝ≥0 := ‖planeDbarRead F‖₊ * M
  refine ⟨C * (1 + N), fun κ u hκnorm hκanti hu huc hboundary ↦ ?_⟩
  let q : ℂ → ℝ := χ ∘ Complex.im
  let v : ℂ → F := cutoffField χ u
  have hq : ContDiff ℝ 1 q := hχ.comp Complex.imCLM.contDiff
  have hv : ContDiff ℝ 1 v := hq.smul hu
  have hvK : HasCompactSupport v := huc.smul_left (f := q)
  have hκv (r : ℝ) : κ (v r) = v r := by
    change κ (χ (r : ℂ).im • u (r : ℂ)) = χ (r : ℂ).im • u (r : ℂ)
    rw [map_smul, hboundary]
  have hIm : ‖Complex.imCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  have hDq (z : ℂ) : ‖fderiv ℝ q z‖ ≤ M := by
    rw [((hχ.differentiable one_ne_zero z.im).hasFDerivAt.comp z
        (Complex.imCLM.hasFDerivAt (x := z))).fderiv]
    exact ((fderiv ℝ χ z.im).opNorm_comp_le _).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) hIm).trans (hM z.im)
  let g : ℂ → F := fun z ↦ planeDbarRead F (fderiv ℝ u z)
  let gv : ℂ → F := fun z ↦ planeDbarRead F (fderiv ℝ v z)
  let A : ℂ → ℝ := stripBand.indicator (fun z ↦ ‖g z‖)
  let B : ℂ → ℝ := stripBand.indicator (fun z ↦ ‖u z‖)
  have hpt (z : ℂ) : ‖gv z‖ ≤ ‖g z‖ + (N : ℝ) * ‖u z‖ := by
    have hread : gv z = q z • g z +
        planeDbarRead F ((fderiv ℝ q z).smulRight (u z)) := by
      change planeDbarRead F (fderiv ℝ (q • u) z) = _
      rw [fderiv_smul (hq.differentiable one_ne_zero z) (hu.differentiable one_ne_zero z),
        map_add, map_smul]
    rw [hread]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      change ‖χ z.im‖ * ‖g z‖ ≤ ‖g z‖
      rw [Real.norm_of_nonneg (hχrange z.im).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχrange z.im).2
    · refine ((planeDbarRead F).le_opNorm _).trans ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]
      calc ‖planeDbarRead F‖ * (‖fderiv ℝ q z‖ * ‖u z‖)
          ≤ ‖planeDbarRead F‖ * ((M : ℝ) * ‖u z‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hDq z) (norm_nonneg _))
              (norm_nonneg (planeDbarRead F))
        _ = (N : ℝ) * ‖u z‖ := by simp [N, mul_assoc]
  have hptUpper : ∀ᵐ z ∂volume.restrict upperHalf, ‖gv z‖ ≤ (A + (N : ℝ) • B) z := by
    have huMeas : MeasurableSet upperHalf :=
      measurableSet_le measurable_const Complex.measurable_im
    filter_upwards [ae_restrict_mem huMeas] with z hz
    by_cases hz₁ : z.im ≤ 1
    · have hz' : z ∈ stripBand := ⟨hz, hz₁⟩
      simpa [A, B, indicator_of_mem hz', Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpt z
    · have hz' : z ∉ stripBand := fun hz' ↦ hz₁ hz'.2
      have hzero : v =ᶠ[𝓝 z] (0 : ℂ → F) := by
        have hzn : z ∈ {w : ℂ | 1 < w.im} := lt_of_not_ge hz₁
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzn] with w hw
        have hχw : χ w.im = 0 := hχzero w.im (by change 1 < w.im at hw; linarith)
        simp [v, cutoffField, hχw]
      have hd : fderiv ℝ v z = 0 := by simpa using hzero.fderiv_eq (𝕜 := ℝ)
      simp [A, B, gv, hd, indicator_of_notMem hz']
  have hLpBound : eLpNorm gv p (volume.restrict upperHalf) ≤
      eLpNorm g p stripVolume + (N : ℝ≥0∞) * eLpNorm u p stripVolume := by
    have hvmeas : AEStronglyMeasurable gv (volume.restrict upperHalf) :=
      ((planeDbarRead F).continuous.comp
      (hv.continuous_fderiv one_ne_zero)).aestronglyMeasurable
    refine (eLpNorm_mono_ae_real hvmeas hptUpper).trans ?_
    have hsum := eLpNorm_add_le (f := A) (g := (N : ℝ) • B)
      (μ := volume.restrict upperHalf) hp.le
    rw [eLpNorm_const_smul, show ‖(N : ℝ)‖ₑ = (N : ℝ≥0∞) by simp] at hsum
    rw [show eLpNorm A p (volume.restrict upperHalf) = eLpNorm g p stripVolume by
          rw [eLpNorm_stripIndicator_in_upper]
          exact eLpNorm_norm g ((planeDbarRead F).continuous.comp
            (hu.continuous_fderiv one_ne_zero)).aestronglyMeasurable,
        show eLpNorm B p (volume.restrict upperHalf) = eLpNorm u p stripVolume by
          rw [eLpNorm_stripIndicator_in_upper]
          exact eLpNorm_norm u hu.continuous.aestronglyMeasurable] at hsum
    exact hsum
  let x := eLpNorm g p stripVolume
  let y := eLpNorm u p stripVolume
  calc eLpNorm (fderiv ℝ v) p stripVolume
      ≤ eLpNorm (fderiv ℝ v) p (volume.restrict upperHalf) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono_set _ stripBand_subset_upperHalf)
    _ ≤ (C : ℝ≥0∞) * eLpNorm gv p (volume.restrict upperHalf) :=
      hC κ v hκnorm hκanti hv hvK hκv
    _ ≤ (C : ℝ≥0∞) * (x + (N : ℝ≥0∞) * y) := by gcongr
    _ ≤ (C : ℝ≥0∞) * ((x + y) + (N : ℝ≥0∞) * (x + y)) := by
      gcongr
      · exact le_add_of_nonneg_right bot_le
      · exact le_add_of_nonneg_left bot_le
    _ = ((C * (1 + N) : ℝ≥0) : ℝ≥0∞) * (x + y) := by
      push_cast
      rw [mul_assoc, add_mul, one_mul]

private def stripFlip : ℂ ≃ₜ ℂ :=
  (Homeomorph.neg ℂ).trans (Homeomorph.addLeft I)

@[simp]
private theorem stripFlip_apply (z : ℂ) : stripFlip z = I - z := by
  simp [stripFlip, sub_eq_add_neg]

private theorem coe_stripFlip : (stripFlip : ℂ → ℂ) = fun z ↦ I - z :=
  funext stripFlip_apply

private theorem stripFlip_measurePreserving : MeasurePreserving stripFlip stripVolume stripVolume := by
  have hVol : MeasurePreserving stripFlip (volume : Measure ℂ) volume := by
    rw [coe_stripFlip]
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℂ) I).comp
        (Measure.measurePreserving_neg (volume : Measure ℂ))
  have hPre : stripFlip ⁻¹' stripBand = stripBand := by
    ext z
    change (0 ≤ (stripFlip z).im ∧ (stripFlip z).im ≤ 1) ↔ (0 ≤ z.im ∧ z.im ≤ 1)
    rw [stripFlip_apply, Complex.sub_im, I_im]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have h := hVol.restrict_preimage_emb stripFlip.measurableEmbedding stripBand
  rw [hPre] at h
  exact h

private theorem contDiff_stripFlip : ContDiff ℝ 1 stripFlip := by
  rw [coe_stripFlip]
  exact contDiff_const.sub contDiff_id

omit [FiniteDimensional ℝ F] in
private theorem fderiv_comp_stripFlip {u : ℂ → F} (hu : ContDiff ℝ 1 u) (z : ℂ) :
    fderiv ℝ (u ∘ stripFlip) z = -fderiv ℝ u (stripFlip z) := by
  have hFlip : HasFDerivAt stripFlip (-ContinuousLinearMap.id ℝ ℂ) z := by
    rw [coe_stripFlip]
    exact (hasFDerivAt_id z).const_sub I
  rw [((hu.differentiable one_ne_zero (stripFlip z)).hasFDerivAt.comp z hFlip).fderiv]
  ext w
  simp

private theorem eLpNorm_fderiv_comp_stripFlip {u : ℂ → F}
    (hu : ContDiff ℝ 1 u) (p : ℝ≥0∞) :
    eLpNorm (fderiv ℝ (u ∘ stripFlip)) p stripVolume =
      eLpNorm (fderiv ℝ u) p stripVolume := by
  have heq : fderiv ℝ (u ∘ stripFlip) = -(fderiv ℝ u ∘ stripFlip) :=
    funext (fderiv_comp_stripFlip hu)
  rw [heq, eLpNorm_neg]
  exact eLpNorm_comp_measurePreserving (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
    stripFlip_measurePreserving

private theorem eLpNorm_dbar_comp_stripFlip {u : ℂ → F}
    (hu : ContDiff ℝ 1 u) (p : ℝ≥0∞) :
    eLpNorm (fun z ↦ planeDbarRead F (fderiv ℝ (u ∘ stripFlip) z)) p stripVolume =
      eLpNorm (fun z ↦ planeDbarRead F (fderiv ℝ u z)) p stripVolume := by
  let g : ℂ → F := fun z ↦ planeDbarRead F (fderiv ℝ u z)
  have heq : (fun z ↦ planeDbarRead F (fderiv ℝ (u ∘ stripFlip) z)) =
      -(g ∘ stripFlip) := funext fun z ↦ by
    rw [fderiv_comp_stripFlip hu, map_neg]
    rfl
  rw [heq, eLpNorm_neg]
  exact eLpNorm_comp_measurePreserving
    ((planeDbarRead F).continuous.comp (hu.continuous_fderiv one_ne_zero)).aestronglyMeasurable
    stripFlip_measurePreserving

/-- A two-ended strip estimate for all finite `1 < p < ∞). Each edge is fixed by
its own isometric complex-antilinear reflection. -/
theorem exists_eLpNorm_fderiv_le_mul_stripDbar_add_value {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (κ₀ κ₁ : F →L[ℝ] F) (u : ℂ → F),
      (∀ v, ‖κ₀ v‖ = ‖v‖) → (∀ v, κ₀ (I • v) = -(I • κ₀ v)) →
      (∀ v, ‖κ₁ v‖ = ‖v‖) → (∀ v, κ₁ (I • v) = -(I • κ₁ v)) →
      ContDiff ℝ 1 u → HasCompactSupport u →
      (∀ r : ℝ, κ₀ (u r) = u r) → (∀ r : ℝ, κ₁ (u ((r : ℂ) + I)) = u ((r : ℂ) + I)) →
      eLpNorm (fderiv ℝ u) p (volume.restrict {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}) ≤
        (C : ℝ≥0∞) *
          (eLpNorm (fun z ↦ planeDbarRead F (fderiv ℝ u z)) p
              (volume.restrict {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}) +
            eLpNorm u p (volume.restrict {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1})) := by
  obtain ⟨χ, M, hχ, hχrange, -, hχzero, hχpartition, hM⟩ := exists_stripTransition
  obtain ⟨C, hC⟩ := exists_lowerCutoff_derivativeBound (F := F) hp hp_top hχ hχrange hχzero hM
  refine ⟨C + C, fun κ₀ κ₁ u hκ₀norm hκ₀anti hκ₁norm hκ₁anti hu huc h₀ h₁ ↦ ?_⟩
  let uFlip := u ∘ stripFlip
  let v₀ := cutoffField χ u
  let v₁ := cutoffField χ uFlip
  have huFlip : ContDiff ℝ 1 uFlip := hu.comp contDiff_stripFlip
  have huFlipK : HasCompactSupport uFlip := huc.comp_homeomorph stripFlip
  have h₁Flip (r : ℝ) : κ₁ (uFlip r) = uFlip r := by
    simpa [uFlip, Function.comp_apply, sub_eq_add_neg, add_comm] using h₁ (-r)
  have hv₀ : ContDiff ℝ 1 v₀ := (hχ.comp Complex.imCLM.contDiff).smul hu
  have hv₁ : ContDiff ℝ 1 v₁ := (hχ.comp Complex.imCLM.contDiff).smul huFlip
  have huv : u = v₀ + v₁ ∘ stripFlip := by
    funext z
    change u z = χ z.im • u z + χ (stripFlip z).im • u (stripFlip (stripFlip z))
    rw [stripFlip_apply (stripFlip z), stripFlip_apply z, sub_sub_cancel, Complex.sub_im, I_im,
      ← add_smul, hχpartition, one_smul]
  have hderiv : fderiv ℝ u = fderiv ℝ v₀ + fderiv ℝ (v₁ ∘ stripFlip) := by
    funext z
    exact (congrArg (fun f : ℂ → F ↦ fderiv ℝ f z) huv).trans
      (fderiv_add (hv₀.differentiable one_ne_zero z)
        ((hv₁.comp contDiff_stripFlip).differentiable one_ne_zero z))
  have hv₀bound := hC κ₀ u hκ₀norm hκ₀anti hu huc h₀
  have hv₁bound := hC κ₁ uFlip hκ₁norm hκ₁anti huFlip huFlipK h₁Flip
  rw [show eLpNorm (fun z ↦ planeDbarRead F (fderiv ℝ uFlip z)) p stripVolume =
      eLpNorm (fun z ↦ planeDbarRead F (fderiv ℝ u z)) p stripVolume from
        eLpNorm_dbar_comp_stripFlip hu p,
    show eLpNorm uFlip p stripVolume = eLpNorm u p stripVolume from
      eLpNorm_comp_measurePreserving hu.continuous.aestronglyMeasurable stripFlip_measurePreserving]
    at hv₁bound
  change eLpNorm (fderiv ℝ u) p stripVolume ≤ _
  conv_lhs => rw [hderiv]
  refine (eLpNorm_add_le (f := fderiv ℝ v₀) (g := fderiv ℝ (v₁ ∘ stripFlip))
    (μ := stripVolume) hp.le).trans ?_
  rw [eLpNorm_fderiv_comp_stripFlip hv₁ p]
  simpa only [ENNReal.coe_add, add_mul] using add_le_add hv₀bound hv₁bound

end JainFirst.Native.Slice.Block
