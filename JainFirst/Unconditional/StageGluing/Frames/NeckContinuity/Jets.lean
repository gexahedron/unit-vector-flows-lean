module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.FixedJets
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.PreglueSmooth
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.PreglueContinuous
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Matrices
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-!
# N5: the jet clause of the spliced family

Package N5 of the neck-continuity campaign (`research/agents/stage_gluing/neck_continuity/PLAN.md`):
`splicedJetsContinuous : SplicedJetsContinuous G φ`. For a family with the spliced formula over
certified transports of the two fixed strips of a pair of the class, starting after the thresholds of
N3a (`literalPreglueJointlySmooth`) and N3 (`originalConstructionContinuous`), the true jets
`familyJet W R` converge to `familyJet W R₀` uniformly on the closed strip as `R → R₀`.

The closed strip is covered by `s < -1`, `|s| ≤ 3/2` and `s > 1`.

* Left of the window (`s < -1`) the straightened preglue is the translated straightened left strip
  (`Transport.preglue_column_left`) and the transport is the translated left transport times the left
  alignment (`PreglueFrameFamily.left_eq`); on this open set the jet is the translated fixed jet with
  its matrix slots multiplied by the alignment (`jetAt_eq_alignJet`). The fixed jet is uniformly
  continuous under translation and bounded (N5a, `FixedJets.lean`); the alignment is continuous in the
  neck (N4 `splicedMatricesContinuous`, from the map continuity of N3). Right of the window the same with
  the right strip, its transport, the right alignment and the translation by `-R`.
* On the band `|s| ≤ 2` the feature map of the literal preglue in the spliced transport is one jointly
  smooth function `jointFeature` of `(R, z)`: the raw position is the jointly smooth function of N3a,
  the matrix is `spliceFrame` of the splice input (jointly smooth on `spliceOpen`, which it does not
  leave by `Good`) times the alignment `spherePairRotationMatrix (U_R(½,½)) c` (smooth off the
  antipode, second clause of `Good`). The strip derivatives are the partial derivatives of the joint
  function (`jetAt_eq_jointJet`), which are jointly continuous; Heine–Cantor on the compact set
  `([R₀ - 1, R₀ + 1] ∩ ray) × [-3/2, 3/2] × [0, 1]` gives the uniform convergence on `|s| ≤ 3/2`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
/-- The middle band `|s| ≤ 2` of the closed strip (the domain of N3a). -/
abbrev neckBand : Set (ℝ × ℝ) := {z : ℝ × ℝ | z ∈ Floer.closedStrip ∧ |z.1| ≤ 2}

/-! ## Alignment of features and jets -/

/-- Right multiplication of the matrix slot of a feature by a constant alignment per dart. -/
def alignFeatureCLM {E : Type} [Fintype E] (ℓ : Dart E → M₃) :
    RoundGraphSpatialFeature E →L[ℝ] RoundGraphSpatialFeature E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ (y.1, y.2.1, fun d ↦ y.2.2 d * ℓ d)
      map_add' := fun y y' ↦ Prod.ext rfl (Prod.ext rfl
        (funext fun d ↦ Matrix.add_mul (y.2.2 d) (y'.2.2 d) (ℓ d)))
      map_smul' := fun c y ↦ Prod.ext rfl (Prod.ext rfl
        (funext fun d ↦ Matrix.smul_mul c (y.2.2 d) (ℓ d))) }

theorem alignFeatureCLM_apply {E : Type} [Fintype E] (ℓ : Dart E → M₃)
    (y : RoundGraphSpatialFeature E) :
    alignFeatureCLM ℓ y = (y.1, y.2.1, fun d ↦ y.2.2 d * ℓ d) := rfl

/-- The alignment applied to the three slots of a jet. -/
def alignJet {E : Type} [Fintype E] (ℓ : Dart E → M₃) (j : RoundGraphSpatialJetFeatures E) :
    RoundGraphSpatialJetFeatures E :=
  (alignFeatureCLM ℓ j.1, alignFeatureCLM ℓ j.2.1, alignFeatureCLM ℓ j.2.2)

theorem norm_alignFeature_sub_le {E : Type} [Fintype E] (ℓ ℓ' : Dart E → M₃)
    (hℓ : ∀ d, ‖ℓ d‖ ≤ 3) (y y' : RoundGraphSpatialFeature E) :
    ‖alignFeatureCLM ℓ y - alignFeatureCLM ℓ' y'‖ ≤ 4 * ‖y - y'‖ + ‖ℓ - ℓ'‖ * ‖y'‖ := by
  rw [alignFeatureCLM_apply, alignFeatureCLM_apply]
  have h0 : 0 ≤ ‖ℓ - ℓ'‖ * ‖y'‖ := by positivity
  have hyy : 0 ≤ ‖y - y'‖ := norm_nonneg _
  have h1 : ‖y.1 - y'.1‖ ≤ ‖y - y'‖ := norm_fst_le (y - y')
  have h21 : ‖y.2.1 - y'.2.1‖ ≤ ‖y - y'‖ := (norm_fst_le (y - y').2).trans (norm_snd_le (y - y'))
  refine norm_prod_le_iff.2 ⟨h1.trans (by linarith), norm_prod_le_iff.2 ⟨h21.trans (by linarith), ?_⟩⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d ↦ ?_
  change ‖y.2.2 d * ℓ d - y'.2.2 d * ℓ' d‖ ≤ _
  have hsplit : y.2.2 d * ℓ d - y'.2.2 d * ℓ' d =
      (y.2.2 d - y'.2.2 d) * ℓ d + y'.2.2 d * (ℓ d - ℓ' d) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have e1 : ‖y.2.2 d - y'.2.2 d‖ ≤ ‖y - y'‖ :=
    (norm_le_pi_norm (y - y').2.2 d).trans ((norm_snd_le (y - y').2).trans (norm_snd_le (y - y')))
  have e2 : ‖y'.2.2 d‖ ≤ ‖y'‖ :=
    (norm_le_pi_norm y'.2.2 d).trans ((norm_snd_le y'.2).trans (norm_snd_le y'))
  have e3 : ‖ℓ d - ℓ' d‖ ≤ ‖ℓ - ℓ'‖ := norm_le_pi_norm (ℓ - ℓ') d
  rw [hsplit]
  calc ‖(y.2.2 d - y'.2.2 d) * ℓ d + y'.2.2 d * (ℓ d - ℓ' d)‖
      ≤ ‖y.2.2 d - y'.2.2 d‖ * ‖ℓ d‖ + ‖y'.2.2 d‖ * ‖ℓ d - ℓ' d‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ‖y - y'‖ * 3 + ‖y'‖ * ‖ℓ - ℓ'‖ :=
        add_le_add (mul_le_mul e1 (hℓ d) (norm_nonneg _) hyy)
          (mul_le_mul e2 e3 (norm_nonneg _) (norm_nonneg _))
    _ ≤ 4 * ‖y - y'‖ + ‖ℓ - ℓ'‖ * ‖y'‖ := by
        rw [mul_comm ‖y'‖]
        linarith

theorem norm_alignJet_sub_le {E : Type} [Fintype E] (ℓ ℓ' : Dart E → M₃)
    (hℓ : ∀ d, ‖ℓ d‖ ≤ 3) (j j' : RoundGraphSpatialJetFeatures E) :
    ‖alignJet ℓ j - alignJet ℓ' j'‖ ≤ 4 * ‖j - j'‖ + ‖ℓ - ℓ'‖ * ‖j'‖ := by
  have hmono : ∀ y y' : RoundGraphSpatialFeature E, ‖y - y'‖ ≤ ‖j - j'‖ → ‖y'‖ ≤ ‖j'‖ →
      ‖alignFeatureCLM ℓ y - alignFeatureCLM ℓ' y'‖ ≤ 4 * ‖j - j'‖ + ‖ℓ - ℓ'‖ * ‖j'‖ := by
    intro y y' h1 h2
    refine (norm_alignFeature_sub_le ℓ ℓ' hℓ y y').trans ?_
    have := mul_le_mul_of_nonneg_left h2 (norm_nonneg (ℓ - ℓ'))
    linarith
  refine norm_prod_le_iff.2 ⟨hmono _ _ (norm_fst_le (j - j')) (norm_fst_le j'),
    norm_prod_le_iff.2 ⟨hmono _ _ ((norm_fst_le (j - j').2).trans (norm_snd_le (j - j')))
      ((norm_fst_le j'.2).trans (norm_snd_le j')),
      hmono _ _ ((norm_snd_le (j - j').2).trans (norm_snd_le (j - j')))
        ((norm_snd_le j'.2).trans (norm_snd_le j'))⟩⟩

/-! ## The exterior parts -/

/-- **Exterior identity.** On an open set where the raw straightened positions of `m` are those of
`m'` translated by `c` and the matrices of `T` are those of `T'` translated by `c` times a constant
alignment `ℓ`, the true jet of `m` in `T` is the translated true jet of `m'` in `T'` with its matrix
slots multiplied by `ℓ`. -/
theorem jetAt_eq_alignJet {V E : Type} [Fintype E] (G : Graph V E) (a : Dart E → Vec3)
    {s s' : Finset E} (m : MixedStageCompatibleCoreMap G s)
    (T : StripProductTransport (m.straightened a)) (m' : MixedStageCompatibleCoreMap G s')
    (T' : StripProductTransport (m'.straightened a)) (c : ℝ) (ℓ : Dart E → M₃)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hraw : ∀ w ∈ Floer.closedStrip, w ∈ O →
      Transport.rawMap G a m w = Transport.rawMap G a m' (w.1 + c, w.2))
    (hmat : ∀ w ∈ Floer.closedStrip, w ∈ O → ∀ d : Dart E,
      stripMap T.matrixMap w d = stripMap T'.matrixMap (w.1 + c, w.2) d * ℓ d)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) (hzO : z ∈ O) :
    mixedStageCompatibleCoreSpatialJetAt G a m T z =
      alignJet ℓ (mixedStageCompatibleCoreSpatialJetAt G a m' T' (z.1 + c, z.2)) := by
  have hval : ∀ w ∈ Floer.closedStrip, w ∈ O →
      mixedStageCompatibleCoreSpatialFeatureMap G a m T w =
        alignFeatureCLM ℓ (mixedStageCompatibleCoreSpatialFeatureMap G a m' T' (w.1 + c, w.2)) := by
    intro w hw hwO
    have hw' : ((w.1 + c, w.2) : ℝ × ℝ) ∈ Floer.closedStrip := hw
    rw [alignFeatureCLM_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (mixedStageCompatibleCoreSpatialFeatureMap G a m T w).1 =
        (mixedStageCompatibleCoreSpatialFeatureMap G a m' T' (w.1 + c, w.2)).1
      rw [mixedStageCompatibleCoreSpatialFeatureMap_time G a m T hw,
        mixedStageCompatibleCoreSpatialFeatureMap_time G a m' T' hw']
    · exact hraw w hw hwO
    · funext d
      exact hmat w hw hwO d
  have hev : mixedStageCompatibleCoreSpatialFeatureMap G a m T =ᶠ[𝓝[Floer.closedStrip] z]
      fun w ↦ alignFeatureCLM ℓ (mixedStageCompatibleCoreSpatialFeatureMap G a m' T' (w.1 + c, w.2)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO)] with w hw hwO
    exact hval w hw hwO
  have hz' : ((z.1 + c, z.2) : ℝ × ℝ) ∈ Floer.closedStrip := hz
  have hd : DifferentiableWithinAt ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m' T')
      Floer.closedStrip (z.1 + c, z.2) :=
    ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G a m' T').differentiableOn (by simp)) _ hz'
  have hD : HasFDerivWithinAt
      (fun w ↦ alignFeatureCLM ℓ (mixedStageCompatibleCoreSpatialFeatureMap G a m' T' (w.1 + c, w.2)))
      ((alignFeatureCLM ℓ).comp (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m' T')
        Floer.closedStrip (z.1 + c, z.2))) Floer.closedStrip z :=
    (alignFeatureCLM ℓ).hasFDerivAt.comp_hasFDerivWithinAt z (hasFDerivWithinAt_translate c hd)
  have hfd : fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) Floer.closedStrip z =
      (alignFeatureCLM ℓ).comp (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m' T')
        Floer.closedStrip (z.1 + c, z.2)) :=
    (hD.congr_of_eventuallyEq hev (hval z hz hzO)).fderivWithin (uniqueDiffOn_closedStrip' z hz)
  change (mixedStageCompatibleCoreSpatialFeatureMap G a m T z,
      fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) Floer.closedStrip z (1, 0),
      fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) Floer.closedStrip z (0, 1)) =
    (alignFeatureCLM ℓ (mixedStageCompatibleCoreSpatialFeatureMap G a m' T' (z.1 + c, z.2)),
      alignFeatureCLM ℓ (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m' T')
        Floer.closedStrip (z.1 + c, z.2) (1, 0)),
      alignFeatureCLM ℓ (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m' T')
        Floer.closedStrip (z.1 + c, z.2) (0, 1)))
  rw [hfd, hval z hz hzO]
  rfl

/-- **Exterior estimate.** A translation-continuous bounded jet `J`, a continuous family of
alignments bounded by `3`, and shifts `c` moving no faster than the neck: the aligned translated jets
converge uniformly on the closed strip. -/
theorem eventually_norm_alignJet_sub_lt {E : Type} [Fintype E] {st : ℝ} (R₀ : Ici st)
    (J : ℝ × ℝ → RoundGraphSpatialJetFeatures E)
    (hJ : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
      ‖J (z + (r, 0)) - J z‖ ≤ η)
    {B : ℝ} (hB : ∀ z ∈ Floer.closedStrip, ‖J z‖ ≤ B)
    (c : Ici st → ℝ) (hc : ∀ R : Ici st, |c R - c R₀| ≤ |R.val - R₀.val|)
    (ℓ : Ici st → Dart E → M₃) (hℓ : Continuous ℓ) (hℓ3 : ∀ R d, ‖ℓ R d‖ ≤ 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in 𝓝 R₀, ∀ z ∈ Floer.closedStrip,
      ‖alignJet (ℓ R₀) (J (z.1 + c R₀, z.2)) - alignJet (ℓ R) (J (z.1 + c R, z.2))‖ < ε := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0) ⟨le_rfl, zero_le_one⟩)
  obtain ⟨ρ, hρ, hJρ⟩ := hJ (ε / 8) (by positivity)
  have hκ : 0 < ε / (2 * (B + 1)) := by positivity
  have h1 : ∀ᶠ R in 𝓝 R₀, dist R R₀ < ρ := Metric.ball_mem_nhds R₀ hρ
  have h2 : ∀ᶠ R in 𝓝 R₀, dist (ℓ R) (ℓ R₀) < ε / (2 * (B + 1)) :=
    (hℓ.tendsto R₀).eventually (Metric.ball_mem_nhds (ℓ R₀) hκ)
  filter_upwards [h1, h2] with R hR1 hR2 z hz
  have hz₀ : ((z.1 + c R₀, z.2) : ℝ × ℝ) ∈ Floer.closedStrip := hz
  have hzR : ((z.1 + c R, z.2) : ℝ × ℝ) ∈ Floer.closedStrip := hz
  have hshift : ((z.1 + c R, z.2) : ℝ × ℝ) = (z.1 + c R₀, z.2) + (c R - c R₀, 0) :=
    Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add, add_zero])
  have hr : |c R - c R₀| ≤ ρ := by
    refine (hc R).trans ?_
    rw [Subtype.dist_eq, Real.dist_eq] at hR1
    exact hR1.le
  have hjj : ‖J (z.1 + c R, z.2) - J (z.1 + c R₀, z.2)‖ ≤ ε / 8 := by
    rw [hshift]
    exact hJρ _ hr _ hz₀
  have hkey := norm_alignJet_sub_le (ℓ R₀) (ℓ R) (hℓ3 R₀) (J (z.1 + c R₀, z.2)) (J (z.1 + c R, z.2))
  rw [norm_sub_rev (J (z.1 + c R₀, z.2))] at hkey
  have hℓd : ‖ℓ R₀ - ℓ R‖ < ε / (2 * (B + 1)) := by
    rw [← dist_eq_norm, dist_comm]
    exact hR2
  have hprod : ‖ℓ R₀ - ℓ R‖ * ‖J (z.1 + c R, z.2)‖ ≤ ε / (2 * (B + 1)) * B :=
    mul_le_mul hℓd.le (hB _ hzR) (norm_nonneg _) hκ.le
  have hfrac : ε / (2 * (B + 1)) * B < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ## The middle band -/

/-- The jet read from a jointly defined feature function: its value and its partial derivatives in
the two strip directions. -/
def jointJet {E : Type} [Fintype E] (𝓕 : ℝ × (ℝ × ℝ) → RoundGraphSpatialFeature E)
    (K : Set (ℝ × (ℝ × ℝ))) (p : ℝ × (ℝ × ℝ)) : RoundGraphSpatialJetFeatures E :=
  (𝓕 p, fderivWithin ℝ 𝓕 K p (0, (1, 0)), fderivWithin ℝ 𝓕 K p (0, (0, 1)))

theorem uniqueDiffOn_ray_band (st : ℝ) : UniqueDiffOn ℝ (Ici st ×ˢ neckBand) := by
  have h : neckBand = Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    exact ⟨fun hz ↦ ⟨abs_le.1 hz.2, hz.1⟩, fun hz ↦ ⟨hz.2, abs_le.2 hz.1⟩⟩
  rw [h]
  exact (uniqueDiffOn_Ici st).prod ((uniqueDiffOn_Icc (by norm_num)).prod
    (uniqueDiffOn_Icc zero_lt_one))

/-- **Slice identity.** If on the band the feature map of `m` in `T` is the slice `𝓕(R, ·)` of a
function differentiable on `I × neckBand`, then inside the band its true jet is the joint jet of `𝓕`. -/
theorem jetAt_eq_jointJet {V E : Type} [Fintype E] (G : Graph V E) (a : Dart E → Vec3)
    {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
    (T : StripProductTransport (m.straightened a)) {I : Set ℝ}
    {𝓕 : ℝ × (ℝ × ℝ) → RoundGraphSpatialFeature E} {R : ℝ} (hR : R ∈ I)
    (hF : DifferentiableOn ℝ 𝓕 (I ×ˢ neckBand))
    (heq : ∀ z ∈ Floer.closedStrip, |z.1| ≤ 2 →
      mixedStageCompatibleCoreSpatialFeatureMap G a m T z = 𝓕 (R, z))
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) (hz2 : |z.1| < 2) :
    mixedStageCompatibleCoreSpatialJetAt G a m T z = jointJet 𝓕 (I ×ˢ neckBand) (R, z) := by
  have hzB : z ∈ neckBand := ⟨hz, hz2.le⟩
  have hd : HasFDerivWithinAt 𝓕 (fderivWithin ℝ 𝓕 (I ×ˢ neckBand) (R, z)) (I ×ˢ neckBand) (R, z) :=
    (hF (R, z) ⟨hR, hzB⟩).hasFDerivWithinAt
  have hι : HasFDerivAt (fun w : ℝ × ℝ ↦ (R, w)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) z :=
    hasFDerivAt_prodMk_right R z
  have hcomp : HasFDerivWithinAt (fun w : ℝ × ℝ ↦ 𝓕 (R, w))
      ((fderivWithin ℝ 𝓕 (I ×ˢ neckBand) (R, z)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) neckBand z :=
    hd.comp z hι.hasFDerivWithinAt fun w hw ↦ ⟨hR, hw⟩
  have hBn : neckBand ∈ 𝓝[Floer.closedStrip] z := by
    rw [mem_nhdsWithin]
    refine ⟨{w : ℝ × ℝ | |w.1| < 2},
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const, hz2, ?_⟩
    rintro w ⟨hw2, hwS⟩
    exact ⟨hwS, hw2.le⟩
  have hev : mixedStageCompatibleCoreSpatialFeatureMap G a m T =ᶠ[𝓝[Floer.closedStrip] z]
      fun w ↦ 𝓕 (R, w) := by
    filter_upwards [hBn] with w hw
    exact heq w hw.1 hw.2
  have hfd : fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) Floer.closedStrip z =
      (fderivWithin ℝ 𝓕 (I ×ˢ neckBand) (R, z)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) :=
    ((hcomp.mono_of_mem_nhdsWithin hBn).congr_of_eventuallyEq hev
      (heq z hz hz2.le)).fderivWithin (uniqueDiffOn_closedStrip' z hz)
  change (mixedStageCompatibleCoreSpatialFeatureMap G a m T z,
      fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) Floer.closedStrip z (1, 0),
      fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G a m T) Floer.closedStrip z (0, 1)) =
    (𝓕 (R, z), fderivWithin ℝ 𝓕 (I ×ˢ neckBand) (R, z) (0, (1, 0)),
      fderivWithin ℝ 𝓕 (I ×ˢ neckBand) (R, z) (0, (0, 1)))
  rw [hfd, heq z hz hz2.le]
  rfl

/-- **Middle estimate.** For a function `C¹` on `ray × neckBand`, the joint jets at `R` converge to those
at `R₀` uniformly on `|s| ≤ 3/2` (Heine–Cantor on a compact neighbourhood). -/
theorem eventually_dist_jointJet_lt {E : Type} [Fintype E] {st : ℝ} (R₀ : Ici st)
    {𝓕 : ℝ × (ℝ × ℝ) → RoundGraphSpatialFeature E}
    (hF : ContDiffOn ℝ 1 𝓕 (Ici st ×ˢ neckBand)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in 𝓝 R₀, ∀ z ∈ Floer.closedStrip, |z.1| ≤ 3 / 2 →
      dist (jointJet 𝓕 (Ici st ×ˢ neckBand) (R₀.val, z)) (jointJet 𝓕 (Ici st ×ˢ neckBand) (R.val, z)) < ε := by
  have hU : UniqueDiffOn ℝ (Ici st ×ˢ neckBand) := uniqueDiffOn_ray_band st
  have hDc : ContinuousOn (fderivWithin ℝ 𝓕 (Ici st ×ˢ neckBand)) (Ici st ×ˢ neckBand) :=
    hF.continuousOn_fderivWithin hU le_rfl
  have hJc : ContinuousOn (jointJet 𝓕 (Ici st ×ˢ neckBand)) (Ici st ×ˢ neckBand) :=
    hF.continuousOn.prodMk ((hDc.clm_apply continuousOn_const).prodMk
      (hDc.clm_apply continuousOn_const))
  have hK₀ : IsCompact ((Icc (R₀.val - 1) (R₀.val + 1) ∩ Ici st) ×ˢ
      (Icc (-(3 / 2) : ℝ) (3 / 2) ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.inter_right isClosed_Ici).prod (isCompact_Icc.prod isCompact_Icc)
  have hK₀K : (Icc (R₀.val - 1) (R₀.val + 1) ∩ Ici st) ×ˢ
      (Icc (-(3 / 2) : ℝ) (3 / 2) ×ˢ Icc (0 : ℝ) 1) ⊆ Ici st ×ˢ neckBand := by
    rintro ⟨R, z⟩ ⟨⟨-, hR⟩, hz1, hz2⟩
    exact ⟨hR, hz2, abs_le.2 ⟨by linarith [hz1.1], by linarith [hz1.2]⟩⟩
  obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff.1
    (hK₀.uniformContinuousOn_of_continuous (hJc.mono hK₀K)) ε hε
  have hball : ∀ᶠ R in 𝓝 R₀, dist R R₀ < min δ 1 := Metric.ball_mem_nhds R₀ (lt_min hδ one_pos)
  filter_upwards [hball] with R hR z hz hz32
  have hRd : |R.val - R₀.val| < min δ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq] at hR
    exact hR
  have hRa := abs_lt.1 (hRd.trans_le (min_le_right _ _))
  have hzI : z ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ×ˢ Icc (0 : ℝ) 1 := ⟨abs_le.1 hz32, hz⟩
  refine hδK (R₀.val, z) ⟨⟨⟨by linarith, by linarith⟩, R₀.property⟩, hzI⟩ (R.val, z)
    ⟨⟨⟨by linarith [hRa.1], by linarith [hRa.2]⟩, R.property⟩, hzI⟩ ?_
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm]
  exact hRd.trans_le (min_le_left _ _)

/-- The splice input as a joint function of the neck and the strip point (per dart): the raw
position `Φd`, the translated fixed transports applied to `Euᵀ f`, `Evᵀ f`, and the cutoff. -/
def jointInput {uu vv : C(ChordInterval × ChordInterval, UnitSphere)}
    (Φd : ℝ × (ℝ × ℝ) → Fin 3 → ℝ) (Tu : SphereStripTransport uu) (Tv : SphereStripTransport vv)
    (fv : Fin 3 → ℝ) (p : ℝ × (ℝ × ℝ)) : SpliceInput :=
  (Φd p, stripMap Tu.matrix (p.2.1 + p.1, p.2.2) *ᵥ ((endLeft Tu)ᵀ *ᵥ fv),
    stripMap Tv.matrix (p.2.1 + -p.1, p.2.2) *ᵥ ((endRight Tv)ᵀ *ᵥ fv),
    spliceCutoff (stripParameter p.2.1))

/-- The feature function of the spliced family as a joint function of the neck and the strip point:
time, the jointly smooth raw position `Φ` of N3a, and per dart the splice frame of the joint input
times the alignment `spherePairRotationMatrix (Φ(R, (0, ½))) c`. -/
def jointFeature {E : Type} [Fintype E] {uS vS : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (Φ : ℝ × (ℝ × ℝ) → (Dart E → Fin 3 → ℝ)) (Tu : StripProductTransport uS)
    (Tv : StripProductTransport vS) (c : Dart E → UnitSphere) (p : ℝ × (ℝ × ℝ)) :
    RoundGraphSpatialFeature E :=
  (p.2.2, Φ p, fun d ↦ spliceFrame (rawPt (c d)) (orthoVec (c d))
      (jointInput (fun p ↦ Φ p d) (Tu.coords d) (Tv.coords d) (orthoVec (c d)) p) *
    spherePairRotationMatrix (Φ (p.1, ((0 : ℝ), (1 / 2 : ℝ))) d) (rawPt (c d)))

theorem stripParameter_zero : stripParameter 0 = stripTransportMidpoint := by
  apply Subtype.ext
  simp [stripParameter]

theorem chordParameter_half : chordParameter (1 / 2 : ℝ) = stripTransportMidpoint :=
  Set.projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩

/-- **The joint feature of the spliced family.** For a family with the spliced formula starting
after the threshold `N` of N3a, the feature map of the literal preglue in the spliced transport is on
the band the slice `R` of `jointFeature`, which is smooth on `ray × neckBand`. -/
theorem jointFeature_spec {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {a : Dart E → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian)
    {Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a)}
    {Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a)}
    (W : PreglueFrameFamily u v a Tu Tv) (hW : SplicedFormula hH W)
    {N : ℝ} (hN : N ≤ W.start) {Φ : ℝ × (ℝ × ℝ) → (Dart E → Fin 3 → ℝ)}
    (hΦ : ContDiffOn ℝ ∞ Φ (Ici N ×ˢ neckBand))
    (hΦeq : ∀ (R : ℝ), N ≤ R → ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
      (h : OriginalConstruction G φ P s input middle output u v R m),
      ∀ z ∈ Floer.closedStrip, |z.1| ≤ 2 →
        Transport.rawMap G a (FullPhysicalPreglue.core G (h.physical G φ P)) z = Φ (R, z)) :
    ContDiffOn ℝ ∞ (jointFeature Φ Tu Tv (fun d ↦ middle.val chordStart d)) (Ici W.start ×ˢ neckBand) ∧
      ∀ (R : ℝ) (hR : W.start ≤ R), ∀ z ∈ Floer.closedStrip, |z.1| ≤ 2 →
        mixedStageCompatibleCoreSpatialFeatureMap G a
          (FullPhysicalPreglue.core G ((W.construction R hR).physical G φ P)) (W.transport R hR) z =
          jointFeature Φ Tu Tv (fun d ↦ middle.val chordStart d) (R, z) := by
  classical
  obtain ⟨hgood, hmat, -⟩ := hW
  have hmidB : ((0 : ℝ), (1 / 2 : ℝ)) ∈ neckBand :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  -- the raw position of each sphere coordinate on the band
  have hraw : ∀ (R : ℝ) (hR : W.start ≤ R) (z : ℝ × ℝ), z ∈ neckBand → ∀ d : Dart E,
      rawPt ((spliceDataAt G a ((W.construction R hR).physical G φ P) d).U
        (stripParameter z.1, chordParameter z.2)) = Φ (R, z) d :=
    fun R hR z hz d ↦ congrFun (hΦeq R (hN.trans hR) (W.map R) (W.construction R hR) z hz.1 hz.2) d
  have hUmid : ∀ (R : ℝ) (hR : W.start ≤ R) (d : Dart E),
      rawPt ((spliceDataAt G a ((W.construction R hR).physical G φ P) d).U
        (stripTransportMidpoint, stripTransportMidpoint)) = Φ (R, ((0 : ℝ), (1 / 2 : ℝ))) d := by
    intro R hR d
    have h : rawPt ((spliceDataAt G a ((W.construction R hR).physical G φ P) d).U
        (stripParameter 0, chordParameter (1 / 2 : ℝ))) = Φ (R, ((0 : ℝ), (1 / 2 : ℝ))) d :=
      hraw R hR ((0 : ℝ), (1 / 2 : ℝ)) hmidB d
    rw [stripParameter_zero, chordParameter_half] at h
    exact h
  -- the splice input and the alignment on the band
  have hinput : ∀ (R : ℝ) (hR : W.start ≤ R) (z : ℝ × ℝ), z ∈ neckBand →
      ∀ d : Dart E,
      (spliceDataAt G a ((W.construction R hR).physical G φ P) d).input (Tu.coords d) (Tv.coords d)
          (orthoVec (middle.val chordStart d)) (stripParameter z.1, chordParameter z.2) =
        jointInput (fun p ↦ Φ p d) (Tu.coords d) (Tv.coords d) (orthoVec (middle.val chordStart d))
          (R, z) := by
    intro R hR z hz d
    refine Prod.ext (hraw R hR z hz d) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · change (Tu.coords d).matrix (lengthShift R (stripParameter z.1), chordParameter z.2) *ᵥ
          ((endLeft (Tu.coords d))ᵀ *ᵥ orthoVec (middle.val chordStart d)) =
        (Tu.coords d).matrix (stripParameter (z.1 + R), chordParameter z.2) *ᵥ
          ((endLeft (Tu.coords d))ᵀ *ᵥ orthoVec (middle.val chordStart d))
      rw [lengthShift_stripParameter]
    · change (Tv.coords d).matrix (lengthShift (-R) (stripParameter z.1), chordParameter z.2) *ᵥ
          ((endRight (Tv.coords d))ᵀ *ᵥ orthoVec (middle.val chordStart d)) =
        (Tv.coords d).matrix (stripParameter (z.1 + -R), chordParameter z.2) *ᵥ
          ((endRight (Tv.coords d))ᵀ *ᵥ orthoVec (middle.val chordStart d))
      rw [lengthShift_stripParameter]
  have halign : ∀ (R : ℝ) (hR : W.start ≤ R) (d : Dart E),
      (spliceDataAt G a ((W.construction R hR).physical G φ P) d).align (middle.val chordStart d) =
        spherePairRotationMatrix (Φ (R, ((0 : ℝ), (1 / 2 : ℝ))) d) (rawPt (middle.val chordStart d)) := by
    intro R hR d
    change spherePairRotationMatrix (rawPt ((spliceDataAt G a ((W.construction R hR).physical G φ P)
      d).U (stripTransportMidpoint, stripTransportMidpoint))) (rawPt (middle.val chordStart d)) = _
    rw [hUmid R hR d]
  have hmatrix : ∀ (R : ℝ) (hR : W.start ≤ R) (z : ℝ × ℝ), z ∈ neckBand →
      ∀ d : Dart E, stripMap (W.transport R hR).matrixMap z d =
        spliceFrame (rawPt (middle.val chordStart d)) (orthoVec (middle.val chordStart d))
          (jointInput (fun p ↦ Φ p d) (Tu.coords d) (Tv.coords d) (orthoVec (middle.val chordStart d))
            (R, z)) *
          spherePairRotationMatrix (Φ (R, ((0 : ℝ), (1 / 2 : ℝ))) d)
            (rawPt (middle.val chordStart d)) := by
    intro R hR z hz d
    change ((W.transport R hR).coords d).matrix (stripParameter z.1, chordParameter z.2) = _
    rw [hmat R hR d]
    change spliceFrame (rawPt (middle.val chordStart d)) (orthoVec (middle.val chordStart d))
        ((spliceDataAt G a ((W.construction R hR).physical G φ P) d).input (Tu.coords d) (Tv.coords d)
          (orthoVec (middle.val chordStart d)) (stripParameter z.1, chordParameter z.2)) *
        (spliceDataAt G a ((W.construction R hR).physical G φ P) d).align (middle.val chordStart d) = _
    rw [hinput R hR z hz d, halign R hR d]
  refine ⟨?_, ?_⟩
  · -- smoothness on `ray × neckBand`
    have hK : ∀ p ∈ Ici W.start ×ˢ neckBand, p ∈ Ici N ×ˢ neckBand :=
      fun p hp ↦ ⟨(hN.trans hp.1 : N ≤ p.1), hp.2⟩
    have hΦK : ContDiffOn ℝ ∞ Φ (Ici W.start ×ˢ neckBand) := hΦ.mono hK
    have hΦd : ∀ d : Dart E, ContDiffOn ℝ ∞ (fun p ↦ Φ p d) (Ici W.start ×ˢ neckBand) :=
      fun d ↦ contDiffOn_pi.1 hΦK d
    have hin : ∀ d : Dart E, ContDiffOn ℝ ∞
        (jointInput (fun p ↦ Φ p d) (Tu.coords d) (Tv.coords d) (orthoVec (middle.val chordStart d)))
        (Ici W.start ×ˢ neckBand) := by
      intro d
      have hTu' : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
          stripMap (Tu.coords d).matrix (p.2.1 + p.1, p.2.2)) (Ici W.start ×ˢ neckBand) :=
        (Tu.coords d).smooth.comp
          (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) ↦ (p.2.1 + p.1, p.2.2)).contDiffOn
          fun p hp ↦ hp.2.1
      have hTv' : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
          stripMap (Tv.coords d).matrix (p.2.1 + -p.1, p.2.2)) (Ici W.start ×ˢ neckBand) :=
        (Tv.coords d).smooth.comp
          (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) ↦ (p.2.1 + -p.1, p.2.2)).contDiffOn
          fun p hp ↦ hp.2.1
      have hA : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
          stripMap (Tu.coords d).matrix (p.2.1 + p.1, p.2.2) *ᵥ
            ((endLeft (Tu.coords d))ᵀ *ᵥ orthoVec (middle.val chordStart d))) (Ici W.start ×ˢ neckBand) :=
        (mulVecCLM ((endLeft (Tu.coords d))ᵀ *ᵥ orthoVec (middle.val chordStart d))).contDiff.comp_contDiffOn
          hTu'
      have hB : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
          stripMap (Tv.coords d).matrix (p.2.1 + -p.1, p.2.2) *ᵥ
            ((endRight (Tv.coords d))ᵀ *ᵥ orthoVec (middle.val chordStart d))) (Ici W.start ×ˢ neckBand) :=
        (mulVecCLM ((endRight (Tv.coords d))ᵀ *ᵥ orthoVec (middle.val chordStart d))).contDiff.comp_contDiffOn
          hTv'
      have hC : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ spliceCutoff (stripParameter p.2.1))
          (Ici W.start ×ˢ neckBand) :=
        (contDiff_spliceCutoff_strip.comp
          (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) ↦ p.2.1)).contDiffOn
      exact (hΦd d).prodMk (hA.prodMk (hB.prodMk hC))
    have hframe : ∀ d : Dart E, ContDiffOn ℝ ∞ (fun p ↦
        spliceFrame (rawPt (middle.val chordStart d)) (orthoVec (middle.val chordStart d))
          (jointInput (fun p ↦ Φ p d) (Tu.coords d) (Tv.coords d)
            (orthoVec (middle.val chordStart d)) p)) (Ici W.start ×ˢ neckBand) := by
      intro d
      refine (contDiffOn_spliceFrame _ _).comp (hin d) ?_
      rintro ⟨R, z⟩ ⟨hR, hz⟩
      have h := SpliceData.input_mem_spliceOpen (hgood R hR d) (stripParameter z.1, chordParameter z.2)
      rw [hinput R hR z hz d] at h
      exact h
    have hal : ∀ d : Dart E, ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
        spherePairRotationMatrix (Φ (p.1, ((0 : ℝ), (1 / 2 : ℝ))) d)
          (rawPt (middle.val chordStart d))) (Ici W.start ×ˢ neckBand) := by
      intro d
      have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ Φ (p.1, ((0 : ℝ), (1 / 2 : ℝ))))
          (Ici W.start ×ˢ neckBand) :=
        hΦ.comp
          (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) ↦ (p.1, ((0 : ℝ), (1 / 2 : ℝ)))).contDiffOn
          fun p (hp : p ∈ Ici W.start ×ˢ neckBand) ↦ ⟨(hN.trans hp.1 : N ≤ p.1), hmidB⟩
      have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ Φ (p.1, ((0 : ℝ), (1 / 2 : ℝ))) d)
          (Ici W.start ×ˢ neckBand) :=
        contDiffOn_pi.1 h0 d
      refine (contDiffOn_spherePairRotationMatrix (n := ∞)).comp (h1.prodMk contDiffOn_const) ?_
      rintro ⟨R, z⟩ ⟨hR, -⟩
      have h := (hgood R hR d).2
      rw [hUmid R hR d] at h
      exact h
    have hM : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ fun d : Dart E ↦
        spliceFrame (rawPt (middle.val chordStart d)) (orthoVec (middle.val chordStart d))
          (jointInput (fun p ↦ Φ p d) (Tu.coords d) (Tv.coords d)
            (orthoVec (middle.val chordStart d)) p) *
          spherePairRotationMatrix (Φ (p.1, ((0 : ℝ), (1 / 2 : ℝ))) d)
            (rawPt (middle.val chordStart d))) (Ici W.start ×ˢ neckBand) :=
      contDiffOn_pi.2 fun d ↦ (hframe d).mul (hal d)
    exact (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) ↦ p.2.2).contDiffOn.prodMk (hΦK.prodMk hM)
  · -- the slice identity on the band
    intro R hR z hz hz2
    refine Prod.ext (mixedStageCompatibleCoreSpatialFeatureMap_time G a _ _ hz)
      (Prod.ext ?_ (funext fun d ↦ ?_))
    · exact hΦeq R (hN.trans hR) (W.map R) (W.construction R hR) z hz hz2
    · exact hmatrix R hR z ⟨hz, hz2⟩ d

/-! ## N5 -/

/-- **Package N5** (frozen `SplicedJetsContinuous`, `Packages.lean`). For a family with the spliced
formula over certified transports of the two fixed strips of a pair of the class (weight `δ`),
starting after the thresholds of N3a and N3, the true jets converge uniformly on the closed strip at
every base neck. -/
theorem splicedJetsContinuous {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : SplicedJetsContinuous G φ := by
  intro axes ε F aL P δ hw s input middle output u v a hH Tu Tv hCu hCv
  obtain ⟨Na, Φ, hΦ, hΦeq⟩ := literalPreglueJointlySmooth G φ P s input middle output u v a hH
  obtain ⟨N3, hMapRay⟩ := originalConstructionContinuous G φ P s input middle output u v
  refine ⟨max Na N3, fun W hN hF R₀ ↦ ?_⟩
  -- neck continuity of the map and of the alignments (N3, N4)
  have hMap : Continuous fun R : Ici W.start ↦ W.map R.val :=
    hMapRay W.start ((le_max_right _ _).trans hN) W.map W.construction
  obtain ⟨-, hLeftC, hRightC⟩ := splicedMatricesContinuous G φ hH W hF hMap
  -- the joint feature on the band (N3a)
  obtain ⟨h𝓕, h𝓕eq⟩ := jointFeature_spec G φ hH W hF ((le_max_left _ _).trans hN) hΦ hΦeq
  -- the fixed jets (N5a)
  have hTailU := fixedStrip_jetDerivativeTails G φ P hw s middle output u a hH Tu hCu
  have hTailV := fixedStrip_jetDerivativeTails G φ P hw s input middle v a hH Tv hCv
  obtain ⟨Bu, hBu⟩ := exists_jet_bound_of_derivativeTails G a _ Tu hTailU
  obtain ⟨Bv, hBv⟩ := exists_jet_bound_of_derivativeTails G a _ Tv hTailV
  have hJu := jet_translation_of_derivativeTails G a _ Tu hTailU
  have hJv := jet_translation_of_derivativeTails G a _ Tv hTailV
  -- the alignments
  have hℓL : Continuous fun R : Ici W.start ↦ fun d ↦ W.leftAlign R.val d := continuous_pi hLeftC
  have hℓR : Continuous fun R : Ici W.start ↦ fun d ↦ W.rightAlign R.val d := continuous_pi hRightC
  have hℓL3 : ∀ (R : Ici W.start) (d : Dart E), ‖W.leftAlign R.val d‖ ≤ 3 :=
    fun R d ↦ norm_le_three_of_mem (W.leftAlign_mem R.val d R.property)
  have hℓR3 : ∀ (R : Ici W.start) (d : Dart E), ‖W.rightAlign R.val d‖ ≤ 3 := by
    intro R d
    rw [W.rightAlign_eq R.val d R.property]
    exact norm_le_three_of_mem (Submonoid.mul_mem _ (Submonoid.mul_mem _
      (transpose_mem_of_mem ((Tv.coords d).orthogonal _)) ((Tu.coords d).orthogonal _))
      (W.leftAlign_mem R.val d R.property))
  -- the exterior identities
  have hextL : ∀ (R : Ici W.start) (z : ℝ × ℝ), z ∈ Floer.closedStrip → z.1 < -1 →
      familyJet W R z = alignJet (fun d ↦ W.leftAlign R.val d)
        (mixedStageCompatibleCoreSpatialJetAt G a (MixedStageCompatibleCoreMap.ofStrip G u) Tu
          (z.1 + R.val, z.2)) := by
    intro R z hz hz1
    refine jetAt_eq_alignJet G a _ _ _ Tu R.val _ (isOpen_lt continuous_fst continuous_const)
      ?_ ?_ hz hz1
    · intro w _ hwO
      funext d
      have hq : ((stripParameter w.1 : ChordInterval) : ℝ) ≤ stripParameter (-1) :=
        stripParameter_val_le.2 (le_of_lt hwO)
      have h := congrFun (preglue_column_left G a ((W.construction R.val R.property).physical G φ P)
        (q := (stripParameter w.1, chordParameter w.2)) hq) d
      simp only [Transport.rawMap, stripMap]
      rw [h, lengthShift_stripParameter]
    · intro w hw hwO d
      exact W.left_eq R.val R.property d w hw (le_of_lt hwO)
  have hextR : ∀ (R : Ici W.start) (z : ℝ × ℝ), z ∈ Floer.closedStrip → 1 < z.1 →
      familyJet W R z = alignJet (fun d ↦ W.rightAlign R.val d)
        (mixedStageCompatibleCoreSpatialJetAt G a (MixedStageCompatibleCoreMap.ofStrip G v) Tv
          (z.1 + -R.val, z.2)) := by
    intro R z hz hz1
    refine jetAt_eq_alignJet G a _ _ _ Tv (-R.val) _ (isOpen_lt continuous_const continuous_fst)
      ?_ ?_ hz hz1
    · intro w _ hwO
      funext d
      have hq : (stripParameter 1 : ℝ) ≤ ((stripParameter w.1 : ChordInterval) : ℝ) :=
        stripParameter_val_le.2 (le_of_lt hwO)
      have h := congrFun (preglue_column_right G a ((W.construction R.val R.property).physical G φ P)
        (q := (stripParameter w.1, chordParameter w.2)) hq) d
      simp only [Transport.rawMap, stripMap]
      rw [h, lengthShift_stripParameter]
    · intro w hw hwO d
      have h := W.right_eq R.val R.property d w hw (le_of_lt hwO)
      rw [sub_eq_add_neg] at h
      exact h
  -- the middle identity
  have hmid : ∀ (R : Ici W.start) (z : ℝ × ℝ), z ∈ Floer.closedStrip → |z.1| < 2 →
      familyJet W R z = jointJet (jointFeature Φ Tu Tv (fun d ↦ middle.val chordStart d))
        (Ici W.start ×ˢ neckBand) (R.val, z) :=
    fun R z hz hz2 ↦ jetAt_eq_jointJet G a _ _ R.property (h𝓕.differentiableOn (by simp))
      (fun w hw hw2 ↦ h𝓕eq R.val R.property w hw hw2) hz hz2
  -- the three estimates
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hL := eventually_norm_alignJet_sub_lt R₀
    (mixedStageCompatibleCoreSpatialJetAt G a (MixedStageCompatibleCoreMap.ofStrip G u) Tu) hJu hBu
    (fun R ↦ R.val) (fun _ ↦ le_rfl) (fun R ↦ fun d ↦ W.leftAlign R.val d) hℓL hℓL3 hη
  have hRt := eventually_norm_alignJet_sub_lt R₀
    (mixedStageCompatibleCoreSpatialJetAt G a (MixedStageCompatibleCoreMap.ofStrip G v) Tv) hJv hBv
    (fun R ↦ -R.val)
    (fun R ↦ le_of_eq (by rw [neg_sub_neg, abs_sub_comm]))
    (fun R ↦ fun d ↦ W.rightAlign R.val d) hℓR hℓR3 hη
  have hM := eventually_dist_jointJet_lt R₀ (h𝓕.of_le (by simp)) hη
  filter_upwards [hL, hRt, hM] with R hRL hRR hRM z hz
  by_cases h1 : z.1 < -1
  · rw [hextL R₀ z hz h1, hextL R z hz h1, dist_eq_norm]
    exact hRL z hz
  by_cases h2 : 1 < z.1
  · rw [hextR R₀ z hz h2, hextR R z hz h2, dist_eq_norm]
    exact hRR z hz
  have hz32 : |z.1| ≤ 3 / 2 :=
    abs_le.2 ⟨by linarith [not_lt.1 h1], by linarith [not_lt.1 h2]⟩
  have hz2 : |z.1| < 2 := hz32.trans_lt (by norm_num)
  rw [hmid R₀ z hz hz2, hmid R z hz hz2]
  exact hRM z hz hz32

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
