module

public import JainFirst.Native.StripAnalysis.StripTailFrameCutoff
import all JainFirst.Native.StripAnalysis.StripTailFrameCutoff

/-! A longitudinal cutoff in the chart of an end, with its labelled homotopy. -/

public noncomputable section

open Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "P" => 𝓘(ℝ, Point)
local notation "T" => Icc (0 : ℝ) 1

/-- The factor left after cutting off an end, with homotopy parameter `a`. -/
@[expose] def cappedEndWeight (out : Bool) (R a : ℝ) (q : Point) : ℝ :=
  1 - a * stripTailModelCutoff out R q

theorem cappedEndWeight_mem_Icc (out : Bool) (R a : ℝ) (ha : a ∈ T) (q : Point) :
    cappedEndWeight out R a q ∈ T := by
  have hχ₀ : 0 ≤ stripTailModelCutoff out R q := Real.smoothTransition.nonneg _
  have hχ₁ : stripTailModelCutoff out R q ≤ 1 := Real.smoothTransition.le_one _
  change 0 ≤ 1 - a * stripTailModelCutoff out R q ∧ 1 - a * stripTailModelCutoff out R q ≤ 1
  constructor
  · linarith [mul_le_mul ha.2 hχ₁ hχ₀ (by norm_num : (0 : ℝ) ≤ 1)]
  · linarith [mul_nonneg ha.1 hχ₀]

theorem contDiff_cappedEndWeight (out : Bool) (R a : ℝ) :
    ContDiff ℝ ∞ (cappedEndWeight out R a) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_stripTailModelCutoff out R))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Scale the shrinking chart coordinate by the longitudinal cutoff factor. -/
@[expose] def cappedEndFibre (w : Point → V) (out : Bool) (R a : ℝ) (q : Point) : V :=
  cappedEndWeight out R a q • w q

theorem norm_cappedEndFibre_le (w : Point → V) (out : Bool) (R a : ℝ) (ha : a ∈ T) (q : Point) :
    ‖cappedEndFibre w out R a q‖ ≤ ‖w q‖ := by
  have h := cappedEndWeight_mem_Icc out R a ha q
  rw [cappedEndFibre, norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)).trans_eq (one_mul _)

/-- One operator-norm bound works for every translate and every homotopy parameter. -/
theorem exists_norm_fderiv_cappedEndFibre_le :
    ∃ K > (0 : ℝ), ∀ (out : Bool) (R a : ℝ), a ∈ T → ∀ (w : Point → V) (q : Point),
      DifferentiableAt ℝ w q →
        ‖fderiv ℝ (cappedEndFibre w out R a) q‖ ≤ K * (‖w q‖ + ‖fderiv ℝ w q‖) := by
  obtain ⟨B, hB, hder⟩ := exists_bound_fderiv_stripTailModelCutoff
  refine ⟨B + 1, by positivity, fun out R a ha w q hw ↦ ?_⟩
  have hχ := (contDiff_stripTailModelCutoff out R).differentiable (by simp) q
  have hη := (contDiff_cappedEndWeight out R a).differentiable (by simp) q
  have hη₀ : 0 ≤ cappedEndWeight out R a q := (cappedEndWeight_mem_Icc out R a ha q).1
  have hη₁ : cappedEndWeight out R a q ≤ 1 := (cappedEndWeight_mem_Icc out R a ha q).2
  have hD : ‖fderiv ℝ (cappedEndWeight out R a) q‖ ≤ B := by
    change ‖fderiv ℝ (fun x : Point ↦ 1 - a * stripTailModelCutoff out R x) q‖ ≤ B
    rw [fderiv_const_sub, fderiv_const_mul hχ, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact (mul_le_mul ha.2 (hder out R q) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
  change ‖fderiv ℝ (cappedEndWeight out R a • w) q‖ ≤ _
  rw [fderiv_smul hη hw]
  calc
    _ ≤ ‖cappedEndWeight out R a q • fderiv ℝ w q‖ +
        ‖(fderiv ℝ (cappedEndWeight out R a) q).smulRight (w q)‖ := norm_add_le _ _
    _ ≤ 1 * ‖fderiv ℝ w q‖ + B * ‖w q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη₀, ContinuousLinearMap.norm_smulRight_apply]
      exact add_le_add (mul_le_mul_of_nonneg_right hη₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    _ ≤ _ := by nlinarith [mul_nonneg hB.le (norm_nonneg (fderiv ℝ w q)), norm_nonneg (w q)]

variable {M : Type}

/-- Read the contracted coordinate back through the same time-dependent family. -/
@[expose] def cappedEndMap (Φ : ℝ × V → M) (w : Point → V) (out : Bool) (R a : ℝ)
    (q : Point) : M := Φ (q.2, cappedEndFibre w out R a q)

theorem cappedEndMap_at_zero (Φ : ℝ × V → M) (w : Point → V) (out : Bool) (R : ℝ) (q : Point) :
    cappedEndMap Φ w out R 0 q = Φ (q.2, w q) := by
  simp [cappedEndMap, cappedEndFibre, cappedEndWeight]

theorem cappedEndMap_before (Φ : ℝ × V → M) (w : Point → V) (out : Bool) (R a : ℝ)
    {q : Point} (hq : signedStripTailLength out q ≤ R) :
    cappedEndMap Φ w out R a q = Φ (q.2, w q) := by
  simp [cappedEndMap, cappedEndFibre, cappedEndWeight, stripTailModelCutoff_eq_zero out R hq]

theorem cappedEndMap_after (Φ : ℝ × V → M) (w : Point → V) (out : Bool) (R : ℝ)
    {q : Point} (hq : R + 1 ≤ signedStripTailLength out q) :
    cappedEndMap Φ w out R 1 q = Φ (q.2, 0) := by
  simp [cappedEndMap, cappedEndFibre, cappedEndWeight, stripTailModelCutoff_eq_one out R hq]

/-- Each straightened side plane is preserved throughout the homotopy. -/
theorem cappedEndMap_mem_label (Φ : ℝ × V → M) (w : Point → V) (out : Bool) (R a : ℝ)
    (ha : a ∈ T) (q : Point) (L : Submodule ℝ V) (label : Set M) {ρ : ℝ}
    (hw : w q ∈ L) (hr : ‖w q‖ < ρ)
    (hlabel : ∀ v ∈ L, ‖v‖ < ρ → Φ (q.2, v) ∈ label) :
    cappedEndMap Φ w out R a q ∈ label :=
  hlabel _ (L.smul_mem _ hw) ((norm_cappedEndFibre_le w out R a ha q).trans_lt hr)

variable [TopologicalSpace M]

/-- Continuity jointly in the homotopy parameter and the end point. -/
theorem continuousOn_cappedEndHomotopy (Φ : ℝ × V → M) (w : Point → V) (out : Bool) (R : ℝ)
    {ρ : ℝ} {U : Set Point}
    (hΦ : ContinuousOn Φ ((univ : Set ℝ) ×ˢ ball (0 : V) ρ))
    (hw : ContinuousOn w U) (hr : ∀ q ∈ U, ‖w q‖ < ρ) :
    ContinuousOn (fun aq : ℝ × Point ↦ cappedEndMap Φ w out R aq.1 aq.2) (T ×ˢ U) := by
  have hη : Continuous (fun aq : ℝ × Point ↦ cappedEndWeight out R aq.1 aq.2) :=
    continuous_const.sub (continuous_fst.mul ((contDiff_stripTailModelCutoff out R).continuous.comp
      continuous_snd))
  have hw' : ContinuousOn (fun aq : ℝ × Point ↦ w aq.2) (T ×ˢ U) :=
    hw.comp continuous_snd.continuousOn (fun _ h ↦ h.2)
  refine hΦ.comp (continuous_snd.snd.continuousOn.prodMk (hη.continuousOn.smul hw')) ?_
  intro aq haq
  exact ⟨mem_univ _, mem_ball_zero_iff.mpr
    ((norm_cappedEndFibre_le w out R aq.1 haq.1 aq.2).trans_lt (hr aq.2 haq.2))⟩

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- At every homotopy parameter the cutoff map is smooth on the original end. -/
theorem contMDiffOn_cappedEndMap (Φ : ℝ × V → M) (w : Point → V) (out : Bool) (R a : ℝ)
    (ha : a ∈ T) {ρ : ℝ} {U : Set Point}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × V) I ∞ Φ ((univ : Set ℝ) ×ˢ ball (0 : V) ρ))
    (hw : ContDiffOn ℝ ∞ w U) (hr : ∀ q ∈ U, ‖w q‖ < ρ) :
    ContMDiffOn P I ∞ (cappedEndMap Φ w out R a) U := by
  refine hΦ.comp ((contDiff_snd.contDiffOn.prodMk
    ((contDiff_cappedEndWeight out R a).contDiffOn.smul hw)).contMDiffOn) ?_
  intro q hq
  exact ⟨mem_univ _, mem_ball_zero_iff.mpr ((norm_cappedEndFibre_le w out R a ha q).trans_lt (hr q hq))⟩

section CompactLimit

variable {N : Type} [MetricSpace N] [ProperSpace V]

/-- A uniformly shrinking coordinate strip gives the exact time-dependent chord
limit, uniformly in the transverse coordinate, homotopy and cutoff parameters. -/
theorem eventually_cappedEndHomotopy_dist_lt (Φ : ℝ × V → N) (w : Point → V) (out : Bool)
    {l : Filter ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hΦ : ContinuousOn Φ ((univ : Set ℝ) ×ˢ ball (0 : V) ρ))
    (hw : ∀ ε > (0 : ℝ), ∀ᶠ s in l, ∀ t ∈ T, ‖w (s, t)‖ < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ T, ∀ a ∈ T, ∀ R : ℝ,
      dist (cappedEndMap Φ w out R a (s, t)) (Φ (t, 0)) < ε := by
  let r := ρ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let K := T ×ˢ closedBall (0 : V) r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKU : K ⊆ (univ : Set ℝ) ×ˢ ball (0 : V) ρ := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    exact ⟨mem_univ _, closedBall_subset_ball (by dsimp [r]; linarith) hv⟩
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hΦ.mono hKU)) ε hε
  filter_upwards [hw (min δ r) (lt_min hδ hr)] with s hs t ht a ha R
  let v := cappedEndFibre w out R a (s, t)
  have hv := (norm_cappedEndFibre_le w out R a ha (s, t)).trans_lt (hs t ht)
  have hvK : (t, v) ∈ K := ⟨ht, mem_closedBall_zero_iff.mpr (hv.le.trans (min_le_right _ _))⟩
  have h0K : (t, (0 : V)) ∈ K := ⟨ht, mem_closedBall_self hr.le⟩
  have hd : dist (t, v) (t, (0 : V)) < δ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
    exact hv.trans_le (min_le_left _ _)
  exact hclose _ hvK _ h0K hd

end CompactLimit

end JainFirst.Unconditional.Extraction.EnergyArea
