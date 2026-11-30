module

public import JainFirst.Native.BlockG2NeckCompletion
public import JainFirst.Native.BlockG2SourceWeights
public import JainFirst.Native.BlockG2NativeError
public import JainFirst.StripGluingSplice
import all JainFirst.Native.BlockG2NeckCompletion
import all JainFirst.Native.BlockG2NeckWeights
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.StripGluingSplice
import all Mathlib.Basic.Real.Basic
import all TauCeti.Analysis.Sobolev.Strip.Jet
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Bounded weighted source patches on the native completions

The source patch translates an actual component section and multiplies it by
a smooth one-sided cutoff. Its raw coefficient includes the cutoff derivative
and the exact ratio of the moving and component weights. The completed map is
obtained by continuity from the actual smooth compactly supported boundary jets.

The boundary-plane premise below is algebraic: on the support of a cutoff, the
translated component plane lies in the proposed neck plane. It does not assert
any operator estimate. Constructing compatible geometric frames and proving the
CR splice commutator are separate steps.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open JainFirst.Floer TauCeti.Floer TauCeti.StripSobolev
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.BlockG3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Slice.Block NativeInterface.V2 BlockG2

private theorem measurePreserving_native_add (a : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ ↦ z + (a, 0))
      (volume.restrict openStrip) (volume.restrict openStrip) := by
  rw [← stripMeasure_eq_v2]
  exact measurePreserving_add_strip a

/-- Translation on the literal V2 measure, with its actual isometric inverse. -/
def nativeTranslateLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ℝ) :
    Lp V p (volume.restrict openStrip) ≃ₗᵢ[ℝ] Lp V p (volume.restrict openStrip) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_native_add a)
    (measurePreserving_native_add (-a))
    (EventuallyEq.of_eq (funext fun z ↦ by ext <;> simp))

/-- Translation of a raw representative is the actual translated field. -/
theorem nativeTranslateLp_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ℝ)
    (x : Lp V p (volume.restrict openStrip)) :
    nativeTranslateLp p a x =ᵐ[volume.restrict openStrip] fun z ↦ x (z + (a, 0)) := by
  unfold nativeTranslateLp
  rw [Lp.compMeasurePreservingₗᵢEquiv_apply]
  exact Lp.coeFn_compMeasurePreserving _ _

/-- Multiplication of a first jet by a scalar cutoff, including its derivative. -/
def cutoffJetCoefficient (c d : ℝ) : BlockJet →L[ℝ] BlockJet :=
  c • ContinuousLinearMap.id ℝ BlockJet + d •
    ((ContinuousLinearMap.inr ℝ CornerCoordinates (CornerCoordinates × CornerCoordinates)).comp
      ((ContinuousLinearMap.inl ℝ CornerCoordinates CornerCoordinates).comp
        (ContinuousLinearMap.fst ℝ CornerCoordinates (CornerCoordinates × CornerCoordinates))))

/-- The scalar product rule in the literal three raw slots. -/
theorem cutoffJetCoefficient_apply (c d : ℝ) (x : BlockJet) :
    cutoffJetCoefficient c d x = (c • x.1, c • x.2.1 + d • x.1, c • x.2.2) := by
  simp [cutoffJetCoefficient, Prod.add_def]

/-- Cutoff multiplication has the direct value-plus-derivative bound. -/
theorem norm_cutoffJetCoefficient_le (c d : ℝ) :
    ‖cutoffJetCoefficient c d‖ ≤ |c| + |d| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [cutoffJetCoefficient_apply, Prod.norm_def, Prod.norm_def]
  apply max_le
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg c)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg d)) (norm_nonneg x))
  · apply max_le
    · calc
        ‖c • x.2.1 + d • x.1‖ ≤ |c| * ‖x.2.1‖ + |d| * ‖x.1‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (c • x.2.1) (d • x.1)
        _ ≤ |c| * ‖x‖ + |d| * ‖x‖ := by
          gcongr
          · exact (norm_fst_le x.2).trans (norm_snd_le x)
          · exact norm_fst_le x
        _ = _ := by ring
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((norm_snd_le x.2).trans (norm_snd_le x))
        (abs_nonneg c)).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (abs_nonneg d)) (norm_nonneg x))

private theorem continuous_cutoffJetCoefficient :
    Continuous (fun q : ℝ × ℝ ↦ cutoffJetCoefficient q.1 q.2) := by
  unfold cutoffJetCoefficient
  fun_prop

/-- The rounded neck exponent never exceeds either translated component exponent
by more than two, independently of the neck length. -/
theorem movingNeckExponent_le_translated (R s : ℝ) (hR : 0 ≤ R) :
    movingNeckExponent R s ≤ |s + R| + 2 ∧
      movingNeckExponent R s ≤ |s - R| + 2 := by
  have hm := (abs_le.mp (movingNeckExponent_sub_source_le R s)).2
  have hp : sourceNeckExponent R s ≤ |s + R| := by
    unfold sourceNeckExponent
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs]
      exact abs_sub_le_abs_add hs hR
    · rw [abs_of_neg (lt_of_not_ge hs)]
      rw [show -s - R = -(s + R) by ring, abs_neg]
  have hn : sourceNeckExponent R s ≤ |s - R| := by
    unfold sourceNeckExponent
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs]
    · rw [abs_of_neg (lt_of_not_ge hs),
        show -s - R = -(s + R) by ring, abs_neg]
      have h := abs_sub_le_abs_add (show 0 ≤ -s by linarith) hR
      simpa only [show -s - R = -(s + R) by ring,
        show -s + R = -(s - R) by ring, abs_neg] using h
  constructor <;> linarith only [hm, hp, hn]

/-- The actual coefficient converting a translated growing jet to a cutoff
section in the rounded moving-neck norm. -/
def weightedPatchCoefficient (δ R a : ℝ) (χ : ℝ → ℝ) (z : ℝ × ℝ) :
    BlockJet →L[ℝ] BlockJet :=
  Real.exp (δ * (movingNeckExponent R z.1 - |z.1 + a|)) •
    cutoffJetCoefficient (χ z.1) (deriv χ z.1)

private theorem continuous_weightedPatchCoefficient (δ R a : ℝ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) : Continuous (weightedPatchCoefficient δ R a χ) := by
  apply Continuous.smul
  · unfold movingNeckExponent neckRadius
    fun_prop
  · exact continuous_cutoffJetCoefficient.comp
      ((hχ.continuous.comp continuous_fst).prodMk
        ((hχ.continuous_deriv (by simp)).comp continuous_fst))

/-- The exact coefficient bound before specializing the cutoff or translation. -/
theorem norm_weightedPatchCoefficient_le {δ R a K : ℝ} {χ : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hweight : ∀ s, movingNeckExponent R s ≤ |s + a| + 2)
    (hχ : ∀ s, |χ s| + |deriv χ s| ≤ K) (z : ℝ × ℝ) :
    ‖weightedPatchCoefficient δ R a χ z‖ ≤ Real.exp (2 * δ) * K := by
  rw [weightedPatchCoefficient, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hscale : Real.exp (δ * (movingNeckExponent R z.1 - |z.1 + a|)) ≤
      Real.exp (2 * δ) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (hweight z.1) hδ]
  exact mul_le_mul hscale ((norm_cutoffJetCoefficient_le _ _).trans (hχ z.1))
    (norm_nonneg _) (Real.exp_nonneg _)

private theorem memLp_weightedPatchCoefficient {δ R a K : ℝ} {χ : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hweight : ∀ s, movingNeckExponent R s ≤ |s + a| + 2)
    (hχ : ContDiff ℝ ∞ χ) (hK : ∀ s, |χ s| + |deriv χ s| ≤ K) :
    MemLp (weightedPatchCoefficient δ R a χ) ∞ (volume.restrict openStrip) :=
  memLp_top_of_bound (continuous_weightedPatchCoefficient δ R a hχ).aestronglyMeasurable
    (Real.exp (2 * δ) * K) (ae_of_all _ (norm_weightedPatchCoefficient_le hδ hweight hK))

variable {δ R a K : ℝ} {χ : ℝ → ℝ}

/-- The translated weighted patch on the entire actual ambient raw `Lp` space. -/
def weightedPatchLp (hδ : 0 ≤ δ)
    (hweight : ∀ s, movingNeckExponent R s ≤ |s + a| + 2)
    (hχ : ContDiff ℝ ∞ χ) (hK : ∀ s, |χ s| + |deriv χ s| ≤ K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp BlockJet p (volume.restrict openStrip) →L[ℝ]
      Lp BlockJet p (volume.restrict openStrip) :=
  (Lp.operatorMultiplication p ((memLp_weightedPatchCoefficient hδ hweight hχ hK).toLp
    (weightedPatchCoefficient δ R a χ))).comp
      (nativeTranslateLp p a).toLinearIsometry.toContinuousLinearMap

/-- The completed patch reads exactly the translated three-slot geometric formula. -/
theorem weightedPatchLp_ae (hδ : 0 ≤ δ)
    (hweight : ∀ s, movingNeckExponent R s ≤ |s + a| + 2)
    (hχ : ContDiff ℝ ∞ χ) (hK : ∀ s, |χ s| + |deriv χ s| ≤ K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Lp BlockJet p (volume.restrict openStrip)) :
    weightedPatchLp hδ hweight hχ hK p x =ᵐ[volume.restrict openStrip]
      fun z ↦ weightedPatchCoefficient δ R a χ z (x (z + (a, 0))) := by
  filter_upwards [Lp.operatorMultiplication_ae
    ((memLp_weightedPatchCoefficient hδ hweight hχ hK).toLp
      (weightedPatchCoefficient δ R a χ)) (nativeTranslateLp p a x),
    (memLp_weightedPatchCoefficient hδ hweight hχ hK).coeFn_toLp,
    nativeTranslateLp_ae p a x] with z hz hM ht
  exact hz.trans (by rw [hM, ht])

/-- Uniform source-patch bound in the exact actual raw norm. -/
theorem norm_weightedPatchLp_apply_le (hδ : 0 ≤ δ)
    (hweight : ∀ s, movingNeckExponent R s ≤ |s + a| + 2)
    (hχ : ContDiff ℝ ∞ χ) (hK : ∀ s, |χ s| + |deriv χ s| ≤ K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Lp BlockJet p (volume.restrict openStrip)) :
    ‖weightedPatchLp hδ hweight hχ hK p x‖ ≤ Real.exp (2 * δ) * K * ‖x‖ := by
  have h := Lp.norm_le_mul_norm_of_ae_le_mul (f := weightedPatchLp hδ hweight hχ hK p x)
    (g := nativeTranslateLp p a x) (c := Real.exp (2 * δ) * K) (by
      filter_upwards [weightedPatchLp_ae hδ hweight hχ hK p x,
        nativeTranslateLp_ae p a x] with z hz ht
      rw [hz, ht]
      exact ((weightedPatchCoefficient δ R a χ z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_weightedPatchCoefficient_le hδ hweight hK z)
          (norm_nonneg _)))
  simpa only [LinearIsometryEquiv.norm_map] using h

private theorem add_mem_closedStrip (a : ℝ) {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    z + (a, 0) ∈ closedStrip := by simpa only [closedStrip, Prod.snd_add, add_zero] using hz

/-- Exact smooth-core product rule for the translated weighted patch. -/
theorem weightedPatchCoefficient_stripJet {ξ : ℝ × ℝ → CornerCoordinates}
    (hχ : ContDiff ℝ ∞ χ) {z : ℝ × ℝ} (hz : z ∈ closedStrip)
    (hξ : DifferentiableWithinAt ℝ ξ closedStrip (z + (a, 0))) :
    movingNeckJet δ R (fun w ↦ χ w.1 • ξ (w + (a, 0))) z =
      weightedPatchCoefficient δ R a χ z (stripJet δ ξ (z + (a, 0))) := by
  have huniq : UniqueDiffWithinAt ℝ closedStrip z := by
    have heq : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext w; simp
    rw [heq]
    exact (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) z ⟨mem_univ _, hz⟩
  have hscalar := ((hχ.differentiable (by simp) z.1).hasDerivAt.hasFDerivAt).comp z
    (hasFDerivAt_fst (p := z))
  have htranslate := ((hasFDerivAt_id z).add_const (a, (0 : ℝ))).hasFDerivWithinAt
    (s := closedStrip)
  have hcomp := hξ.hasFDerivWithinAt.comp z htranslate (fun _ hw ↦ add_mem_closedStrip a hw)
  have hd := (hscalar.hasFDerivWithinAt.smul hcomp).fderivWithin huniq
  have hDs := congrArg (fun D : (ℝ × ℝ) →L[ℝ] CornerCoordinates ↦ D (1, 0)) hd
  have hDt := congrArg (fun D : (ℝ × ℝ) →L[ℝ] CornerCoordinates ↦ D (0, 1)) hd
  simp only [Function.comp_def, Pi.smul_def', add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.id_apply, one_smul, zero_smul, add_zero] at hDs hDt
  have hscale : Real.exp (δ * (movingNeckExponent R z.1 - |z.1 + a|)) *
      Real.exp (δ * |z.1 + a|) = Real.exp (δ * movingNeckExponent R z.1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [weightedPatchCoefficient, smul_apply, stripJet, map_smul, smul_smul,
    show (z + (a, 0)).1 = z.1 + a from rfl, hscale]
  simp only [movingNeckJet, cutoffJetCoefficient_apply, hDs, hDt]
  congr 2
  abel

private theorem weightedPatchLp_maps_core (hδ : 0 ≤ δ)
    (hweight : ∀ s, movingNeckExponent R s ≤ |s + a| + 2)
    (hχ : ContDiff ℝ ∞ χ) (hK : ∀ s, |χ s| + |deriv χ s| ≤ K)
    (planes glued : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (hplanes : ∀ side s, χ s ≠ 0 → planes side (s + a) ≤ glued side s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {x : Lp BlockJet p (volume.restrict openStrip)}
    (hx : x ∈ stripCore δ planes p) :
    weightedPatchLp hδ hweight hχ hK p x ∈ movingStripCore δ R glued p := by
  obtain ⟨ξ, hξ, hc, hb, hreal⟩ := hx
  let η : ℝ × ℝ → CornerCoordinates := fun z ↦ χ z.1 • ξ (z + (a, 0))
  have hsmooth : ContDiffOn ℝ ∞ η closedStrip :=
    (hχ.comp contDiff_fst).contDiffOn.smul (hξ.comp
      (contDiff_id.add contDiff_const).contDiffOn (fun _ hw ↦ add_mem_closedStrip a hw))
  have hcompact : HasCompactSupport η :=
    (hc.comp_homeomorph (Homeomorph.addRight (a, (0 : ℝ)))).smul_left
      (f := fun z : ℝ × ℝ ↦ χ z.1)
  have hboundary (s : ℝ) : η (s, 0) ∈ glued false s ∧ η (s, 1) ∈ glued true s := by
    by_cases hχs : χ s = 0
    · simp only [η, hχs, zero_smul]
      exact ⟨(glued false s).zero_mem, (glued true s).zero_mem⟩
    · exact ⟨(glued false s).smul_mem _ ((hplanes false s hχs) (hb (s + a)).1),
        (glued true s).smul_mem _ ((hplanes true s hχs) (hb (s + a)).2)⟩
  refine ⟨η, hsmooth, hcompact, hboundary, ?_⟩
  filter_upwards [weightedPatchLp_ae hδ hweight hχ hK p x,
    (measurePreserving_native_add a).quasiMeasurePreserving.ae_eq_comp hreal,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz hr hzin
  rw [hz, Function.comp_apply] at hr ⊢
  rw [hr]
  exact (weightedPatchCoefficient_stripJet hχ (Ioo_subset_Icc_self hzin)
    (hξ.differentiableOn (by simp) _ (add_mem_closedStrip a (Ioo_subset_Icc_self hzin)))).symm

private theorem weightedPatchLp_mem_completion (hδ : 0 ≤ δ)
    (hweight : ∀ s, movingNeckExponent R s ≤ |s + a| + 2)
    (hχ : ContDiff ℝ ∞ χ) (hK : ∀ s, |χ s| + |deriv χ s| ≤ K)
    (planes glued : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (hplanes : ∀ side s, χ s ≠ 0 → planes side (s + a) ≤ glued side s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {x : Lp BlockJet p (volume.restrict openStrip)}
    (hx : x ∈ StripW1p δ planes p) :
    weightedPatchLp hδ hweight hχ hK p x ∈ movingStripW1p δ R glued p := by
  have hle : StripW1p δ planes p ≤ (movingStripW1p δ R glued p).comap
      (weightedPatchLp hδ hweight hχ hK p).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      intro y hy
      exact (Submodule.span ℝ _).le_topologicalClosure (Submodule.subset_span
        (weightedPatchLp_maps_core hδ hweight hχ hK planes glued hplanes p hy))
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        (weightedPatchLp hδ hweight hχ hK p).continuous
  exact hle hx

/-- The weighted patch acts on the full literal native component completion and
lands in the full moving completion defined from its geometric core. -/
def weightedSourcePatch (hδ : 0 ≤ δ)
    (hweight : ∀ s, movingNeckExponent R s ≤ |s + a| + 2)
    (hχ : ContDiff ℝ ∞ χ) (hK : ∀ s, |χ s| + |deriv χ s| ≤ K)
    (planes glued : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (hplanes : ∀ side s, χ s ≠ 0 → planes side (s + a) ≤ glued side s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ planes p →L[ℝ] movingStripW1p δ R glued p :=
  ((weightedPatchLp hδ hweight hχ hK p).comp (StripW1p δ planes p).subtypeL).codRestrict
    (movingStripW1p δ R glued p)
      (fun x ↦ weightedPatchLp_mem_completion hδ hweight hχ hK planes glued hplanes p x.property)

/-- The bounded completed source patch keeps the explicit uniform coefficient bound. -/
theorem norm_weightedSourcePatch_le (hδ : 0 ≤ δ)
    (hweight : ∀ s, movingNeckExponent R s ≤ |s + a| + 2)
    (hχ : ContDiff ℝ ∞ χ) (hK : ∀ s, |χ s| + |deriv χ s| ≤ K)
    (planes glued : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (hplanes : ∀ side s, χ s ≠ 0 → planes side (s + a) ≤ glued side s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖weightedSourcePatch hδ hweight hχ hK planes glued hplanes p‖ ≤
      Real.exp (2 * δ) * K := by
  have hKnonneg : 0 ≤ K := (add_nonneg (abs_nonneg (χ 0)) (abs_nonneg (deriv χ 0))).trans
    (hK 0)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.exp_nonneg _) hKnonneg)
  intro x
  exact norm_weightedPatchLp_apply_le hδ hweight hχ hK p x.val

end JainFirst.Native.BlockG3
