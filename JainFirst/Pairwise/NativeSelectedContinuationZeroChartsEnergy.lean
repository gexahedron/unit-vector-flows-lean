module

public import JainFirst.Unconditional.CrossBlock.Compactness.DensityBound
public import JainFirst.Floer.StripDensityBeforeEnergy
public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedClock
public import JainFirst.Floer.ContinuationEnds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Finite energy of the literal completed continuation zero, before any
continuation-strip record is constructed. Exact end collars allow the
coefficient clock alone to be compressed; the physical map and its original
longitudinal derivative remain untouched. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.ConfinedContinuationEnergy

open JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} (A : ContinuationData form)
  (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
  (normalize : W → M) {O : Set W} (hO : IsOpen O)
  (hNormalize : ContMDiffOn 𝓘(ℝ, W) I ∞ normalize O)
  (hImage : range i ⊆ O) (hLeft : LeftInverse normalize i)

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

section Density

variable (D : ContinuationData form) (u : C(Square, M))

omit [I.Boundaryless] in
/-- The pointwise equation identifies the density with the tame quadratic form,
before any energy or endpoint hypotheses are imposed. -/
theorem continuationDensity_eq_tame_square_of_equation (z : ℝ × ℝ)
    (heq : mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0) +
      D.complexStructure.tangentEndomorphism (z, stripMap u z)
        (continuationTimeDerivative D u z) = 0) :
    continuationDensity D u z =
      form.eval₂ (stripMap u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0))
        (D.complexStructure.tangentEndomorphism (z, stripMap u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0))) := by
  have htime : continuationTimeDerivative D u z =
      D.complexStructure.tangentEndomorphism (z, stripMap u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0)) := by
    rw [eq_neg_of_add_eq_zero_left heq, map_neg,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, neg_neg]
  rw [continuationDensity, htime]

omit [I.Boundaryless] in
/-- Continuity of the tame-square density needs smoothness and the equation,
but does not presume integrability. -/
theorem continuationDensity_continuousOn_of_equation
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap u) Floer.closedStrip)
    (heq : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0) +
        D.complexStructure.tangentEndomorphism (z, stripMap u z)
          (continuationTimeDerivative D u z) = 0) :
    ContinuousOn (continuationDensity D u) Floer.openStrip := by
  have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  let f := stripMap u
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 f Floer.openStrip :=
    (hsm.mono fun _ hz ↦ Ioo_subset_Icc_self hz).of_le (by simp)
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent 0
      (fun z ↦ TotalSpace.mk' E (f z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0))) Floer.openStrip :=
    contMDiffOn_zero_iff.2 fun z hz ↦
      (((hf.contMDiffAt (hopen.mem_nhds hz)).continuousAt_tangentMap le_rfl).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.continuousAt.comp
          (continuous_id.prodMk continuous_const).continuousAt)).continuousWithinAt
  have htime : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 0 (id : ℝ × ℝ → ℝ × ℝ) Floer.openStrip :=
    contMDiff_id.contMDiffOn
  have hpair : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod I) 0
      (fun z : ℝ × ℝ ↦ (z, f z)) Floer.openStrip :=
    htime.prodMk (hf.of_le (by norm_num))
  have hA := (D.complexStructure.contMDiff_tangentEndomorphism.of_le
    (show (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).comp_contMDiffOn hpair
  have hAv := hA.clm_bundle_apply hv
  have hform := (form.isSmoothForm.of_le (show (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contMDiff
    |>.comp_contMDiffOn (hf.of_le (by norm_num))
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun i ↦ ![fun z ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0),
      fun z ↦ D.complexStructure.tangentEndomorphism (z, f z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0))] i)
    hform (fun i ↦ by fin_cases i <;> first | exact hv | exact hAv)
  refine (((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h))).congr fun z hz ↦ ?_
  rw [continuationDensity_eq_tame_square_of_equation D u z (heq z hz),
    SmoothBundleForm.eval₂_apply]
  refine congrArg (form.val (f z)) (funext fun i ↦ ?_)
  fin_cases i <;> rfl

end Density

variable {Pminus Pplus : StripData form}
  (hNeg : A.ExactOnStripData Pminus (Iic 0)) (hPos : A.ExactOnStripData Pplus (Ici 1))

include normalize hO hNormalize hImage hLeft hNeg hPos in
/-- Bound the actual geometric density on a specified compact image.
The input is a map satisfying the equation, with no energy assumption. -/
theorem exists_continuationDensity_bound_on_compact {K : Set M} (hK : IsCompact K) :
    ∃ B > (0 : ℝ), ∀ (q : C(Square, M)), range q ⊆ K →
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) Floer.closedStrip →
      (∀ z ∈ Floer.openStrip,
        mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0) +
          A.complexStructure.tangentEndomorphism (z, stripMap q z)
            (continuationTimeDerivative A q z) = 0) →
      ∀ z ∈ Floer.openStrip, |continuationDensity A q z| ≤
        B * ‖fderiv ℝ (i ∘ stripMap q) z (1, 0)‖ ^ 2 := by
  obtain ⟨C, hC, hForm⟩ :=
    JainFirst.Unconditional.CrossBlock.Confined.exists_abs_eval₂_le_ambient_tangent_product_confined
      form i.isSmoothEmbedding.isEmbedding i.isSmoothEmbedding.isImmersion hK
  let J := continuationSpatialAmbientStructure i normalize A.complexStructure
  obtain ⟨clock, hClock, _, _⟩ :=
    exists_continuationBoundedLength_compactification (R := 1) zero_le_one
  let KJ : Set (Point × W) := (range clock ×ˢ Icc (0 : ℝ) 1) ×ˢ (i '' K)
  have hKJ : IsCompact KJ :=
    ((isCompact_range clock.continuous).prod isCompact_Icc).prod (hK.image i.contMDiff.continuous)
  have hKJO : KJ ⊆ univ ×ˢ O := by
    rintro ⟨t, y⟩ ⟨_, x, _, rfl⟩
    exact ⟨mem_univ _, hImage (mem_range_self x)⟩
  obtain ⟨D, hD⟩ := hKJ.exists_bound_of_continuousOn
    ((contDiffOn_continuationSpatialAmbientStructure i normalize A.complexStructure hO
      i.contMDiff hNormalize).continuousOn.mono hKJO)
  let D' : ℝ := max 1 D
  have hD' : 0 < D' := one_pos.trans_le (le_max_left _ _)
  refine ⟨C * D', mul_pos hC hD', fun q hqK hq hEq z hz ↦ ?_⟩
  let x := stripMap q z
  let v : TangentSpace I x := mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0)
  let s := fderiv ℝ (i ∘ stripMap q) z (1, 0)
  have hx : x ∈ K := hqK (mem_range_self (stripParameter z.1, chordParameter z.2))
  have hd : MDifferentiableAt 𝓘(ℝ, Point) I (stripMap q) z :=
    ((hq.mono (fun _ hw ↦ Ioo_subset_Icc_self hw)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := i.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hchain := mfderiv_comp z hi hd
  rw [mfderiv_eq_fderiv] at hchain
  have hs : s = mfderiv I 𝓘(ℝ, W) i x v :=
    DFunLike.congr_fun hchain (1, 0)
  let w : Point := (continuationBoundedLength 1 z.1, z.2)
  have hSame : A.complexStructure.tangentEndomorphism (w, x) =
      A.complexStructure.tangentEndomorphism (z, x) := by
    rcases lt_or_ge z.1 (-1) with hL | hL
    · have hWL := continuationBoundedLength_le_left (R := 1) zero_le_one hL.le
      have hW0 : w.1 ∈ Iic (0 : ℝ) := by
        change continuationBoundedLength 1 z.1 ≤ 0
        exact hWL.trans (by norm_num)
      have hz0 : z.1 ∈ Iic (0 : ℝ) := by
        change z.1 ≤ 0
        linarith
      exact (hNeg.complexStructure w.1 hW0 z.2 x).trans
        ((hNeg.complexStructure z.1 hz0 z.2 x).symm)
    · rcases le_or_gt z.1 1 with hR | hR
      · have hw : w = z := Prod.ext (continuationBoundedLength_eq_of_mem ⟨hL,hR⟩) rfl
        rw [hw]
      · have hWR := le_continuationBoundedLength_right (R := 1) zero_le_one hR.le
        exact (hPos.complexStructure w.1 hWR z.2 x).trans
          ((hPos.complexStructure z.1 hR.le z.2 x).symm)
  have hJ : J (w, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (z, x) v) := by
    rw [← hSame]
    exact continuationSpatialAmbientStructure_apply_inclusion i normalize A.complexStructure hO
      i.contMDiff hNormalize (fun p _ ↦ hImage (mem_range_self p)) hLeft w x v
  have hwK : (w, i x) ∈ KJ := by
    refine ⟨⟨⟨stripParameter z.1, hClock z.1⟩, Ioo_subset_Icc_self hz⟩, mem_image_of_mem i hx⟩
  have hJBound : ‖J (w, i x)‖ ≤ D' :=
    (hD (w, i x) hwK).trans (le_max_right _ _)
  have hJs : ‖J (w, i x) s‖ ≤ D' * ‖s‖ :=
    ((J (w, i x)).le_opNorm s).trans
      (mul_le_mul_of_nonneg_right hJBound (norm_nonneg _))
  have hBound := hForm x hx v (A.complexStructure.tangentEndomorphism (z, x) v)
  simp only [mvfderiv_apply_eq_mfderiv_apply] at hBound
  rw [← hJ, ← hs] at hBound
  rw [continuationDensity_eq_tame_square_of_equation A q z (hEq z hz)]
  calc
    _ ≤ C * (‖s‖ * ‖J (w, i x) s‖) := hBound
    _ ≤ C * (‖s‖ * (D' * ‖s‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJs (norm_nonneg _)) hC.le
    _ = (C * D') * ‖s‖ ^ 2 := by ring

include normalize hO hNormalize hImage hLeft hNeg hPos in
/-- A compactified solution with square-integrable actual ambient
longitudinal derivative has finite original geometric energy. Neither
the target nor its entire ambient image is required to be compact. -/
theorem continuationFiniteEnergy_of_longitudinal_memLp
    (q : C(Square, M))
    (hq : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) Floer.closedStrip)
    (hEq : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0) +
        A.complexStructure.tangentEndomorphism (z, stripMap q z)
          (continuationTimeDerivative A q z) = 0)
    (hds : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap q) z (1, 0)) 2
      (volume.restrict Floer.openStrip)) :
    IntegrableOn (continuationDensity A q) Floer.openStrip := by
  obtain ⟨B, _, hB⟩ := exists_continuationDensity_bound_on_compact A i normalize hO hNormalize
    hImage hLeft hNeg hPos (isCompact_range q.continuous)
  have hm := (continuationDensity_continuousOn_of_equation A q hq hEq).aestronglyMeasurable
    (μ := volume) (isOpen_Ioo.preimage continuous_snd).measurableSet
  apply ((hds.integrable_norm_pow (by decide)).const_mul B).mono' hm
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  simpa only [Real.norm_eq_abs] using hB q Subset.rfl hq hEq z hz

end JainFirst.Floer.ConfinedContinuationEnergy
