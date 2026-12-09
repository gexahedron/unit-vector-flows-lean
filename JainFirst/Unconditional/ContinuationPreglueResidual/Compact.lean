module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Core
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
public import JainFirst.Native.BlockG2NeckLinearization
import all JainFirst.Native.BlockG2NeckLinearization
import all JainFirst.StripGluingSmooth

/-!
# First-jet decay of the original physical splice

The compact set used here is the fixed coordinate ball, not the target
manifold. Thus the same two estimates apply to the compact sphere products
and to the moving target, with their own original ambient inclusions.

The two matched ends are read in the very chart retained by the preglue.
Only the autonomous component is translated. The common tail rate is not
decreased: at the moving splice it gives `exp (-rate * R/2)`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}

/-- The literal cutoff coordinate, before placing its centre at `±R/2`. -/
def cutoffCoordinate (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (a b : C(Square, M)) (T : ℝ) : Point → V :=
  preglue (fun _ ↦ 0) (C.chart ∘ C.straight a) (C.chart ∘ C.straight b) T

/-- The standard fixed-width interpolation estimate preserves the given
common first-jet decay rate. -/
theorem eventually_cutoffCoordinate_C1
    (C : ChordFlowCoordinates P L₀ L₁ γ V) (a b : C(Square, M))
    (ha : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap a) closedStrip)
    (hb : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap b) closedStrip)
    {rate K : ℝ} (hrate : 0 < rate) (hK : 0 < K)
    (haTail : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight a (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight a (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight a) closedStrip (s, t)‖ ≤
            K * Real.exp (-(rate * s)))
    (hbTail : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight b (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight b (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight b) closedStrip (s, t)‖ ≤
            K * Real.exp (rate * s)) :
    ∃ B > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ‖cutoffCoordinate C a b T z‖ + ‖fderiv ℝ (cutoffCoordinate C a b T) z‖ ≤
        B * Real.exp (-(rate * T)) := by
  have hstrip : closedStrip = Band := by
    ext z
    exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  have hda : ∀ᶠ s in atTop, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (C.chart ∘ C.straight a) Band (s, t) ∧
        ‖(C.chart ∘ C.straight a) (s, t)‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight a) Band (s, t)‖ ≤
            K * Real.exp (-(rate * s)) := by
    filter_upwards [haTail] with s hs t ht
    refine ⟨?_, by simpa only [Function.comp_apply, ← hstrip] using (hs t ht).2⟩
    apply MDifferentiableWithinAt.differentiableWithinAt
    apply (C.chart.mdifferentiableAt (by simp) (hs t ht).1).comp_mdifferentiableWithinAt
    exact (C.straight_smooth a ha).mdifferentiableOn (by simp) (s, t) ⟨mem_univ _, ht⟩
  have hdb : ∀ᶠ s in atBot, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (C.chart ∘ C.straight b) Band (s, t) ∧
        ‖(C.chart ∘ C.straight b) (s, t)‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight b) Band (s, t)‖ ≤
            K * Real.exp (rate * s) := by
    filter_upwards [hbTail] with s hs t ht
    refine ⟨?_, by simpa only [Function.comp_apply, ← hstrip] using (hs t ht).2⟩
    apply MDifferentiableWithinAt.differentiableWithinAt
    apply (C.chart.mdifferentiableAt (by simp) (hs t ht).1).comp_mdifferentiableWithinAt
    exact (C.straight_smooth b hb).mdifferentiableOn (by simp) (s, t) ⟨mem_univ _, ht⟩
  exact JainFirst.Native.BlockG2.preglue_C1_of_within_tails hK hrate hda hdb

/-- A physical germ in the chart, with chart-valued coordinates nearby,
inherits differentiability from the original smooth physical map. -/
theorem coordinate_differentiableAt_of_physical_germ
    (C : ChordFlowCoordinates P L₀ L₁ γ V) (m : C(Square, M))
    (hm : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap m) closedStrip)
    (ξ : Point → V) {z : Point} (hz : z ∈ openStrip)
    (hmap : stripMap m =ᶠ[𝓝 z] fun q ↦ C.flow q.2 (C.chart.symm (ξ q)))
    (hTarget : ∀ᶠ q in 𝓝 z, ξ q ∈ C.chart.target) :
    DifferentiableAt ℝ ξ z := by
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hBand : Band ∈ 𝓝 z := mem_of_superset (hopen.mem_nhds hz)
    (fun p hp ↦ ⟨mem_univ _, Ioo_subset_Icc_self hp⟩)
  have hstraight : MDifferentiableAt 𝓘(ℝ, Point) I (C.straight m) z :=
    ((C.straight_smooth m hm).contMDiffAt hBand).mdifferentiableAt (by simp)
  have he : (C.chart ∘ C.straight m) =ᶠ[𝓝 z] ξ := by
    filter_upwards [hmap, hTarget] with q hq hqT
    change C.chart (C.back q.2 (stripMap m q)) = ξ q
    rw [hq, C.back_flow]
    exact C.chart.toPartialEquiv.right_inv hqT
  have hsource : C.straight m z ∈ C.chart.source := by
    change C.back z.2 (stripMap m z) ∈ C.chart.source
    rw [hmap.eq_of_nhds, C.back_flow]
    exact C.chart.toPartialEquiv.map_target hTarget.self_of_nhds
  exact ((C.chart.mdifferentiableAt (by simp) hsource).comp z hstraight).differentiableAt
    |>.congr_of_eventuallyEq he.symm

section Negative

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- The actual negative coordinate at the original source location. -/
def negativeCoordinate (R : ℝ) (z : Point) : V :=
  cutoffCoordinate C u.map w.map (R / 2) (z + (R / 2, 0))

/-- The buffered original negative preglue has its literal coordinate
formula on a neighborhood of every point of the closed splice window. -/
theorem negative_coordinate_germ {R : ℝ}
    (hR : NegativeBreakingPreglueAtLength C w u R) {z : Point}
    (hz : z ∈ openStrip) (hwindow : |z.1 + R / 2| ≤ 1) :
    (stripMap (negativeBreakingPreglue C w u R) =ᶠ[𝓝 z]
      fun q ↦ C.flow q.2 (C.chart.symm (negativeCoordinate C w u R q))) ∧
    (∀ᶠ q in 𝓝 z, negativeCoordinate C w u R q ∈ C.chart.target) := by
  let U : Set Point := {q | |q.1 + R / 2| < 2} ∩ openStrip
  have hU : IsOpen U := (isOpen_lt (continuous_fst.add continuous_const).abs
    continuous_const).inter (isOpen_Ioo.preimage continuous_snd)
  have hUz : z ∈ U := ⟨lt_of_le_of_lt hwindow (show (1 : ℝ) < 2 from one_lt_two), hz⟩
  have hnear := hU.mem_nhds hUz
  have hboth : ∀ᶠ q in 𝓝 z,
      stripMap (negativeBreakingPreglue C w u R) q =
        C.flow q.2 (C.chart.symm (negativeCoordinate C w u R q)) ∧
      negativeCoordinate C w u R q ∈ C.chart.target := by
    filter_upwards [hnear] with q hq
    have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq.2
    obtain ⟨hu, hw, hξ⟩ := hR.neck_chart q hqC hq.1.le
    refine ⟨?_, hξ⟩
    have hshift : (q + (R / 2, 0)) + (R / 2, 0) = q + (R, 0) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero] <;> ring
    have hu' : C.straight u.map ((q + (R / 2, 0)) + (R / 2, 0)) ∈
        C.chart.source := by simpa only [hshift] using hu
    have hw' : C.straight w.map ((q + (R / 2, 0)) - (R / 2, 0)) ∈
        C.chart.source := by simpa only [add_sub_cancel_right] using hw
    rw [hR.formula q hqC]
    unfold ChordFlowCoordinates.negativeFormula ChordFlowCoordinates.negativeSplice
    rw [StripGluing.chartPreglue_eq_inverse _ _ _ hu' hw']
    rfl
  exact ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2⟩

/-- The original physical negative residual has the original tail rate
on its exact moving splice window. All constants precede the neck. -/
theorem exists_negative_ambient_residual_exp
    [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ A]
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ : ℝ} (hgood : NegativeBreakingPreglueAt C w u R₀)
    {rate B : ℝ} (hrate : 0 < rate) (hB : 0 < B)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s, t)‖ ≤
            B * Real.exp (-(rate * s)))
    (hw : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) closedStrip (s, t)‖ ≤
            B * Real.exp (rate * s)) :
    ∃ M₀ > (0 : ℝ), ∀ᶠ R in atTop, ∀ z ∈ openStrip, |z.1 + R / 2| ≤ 1 →
      ‖(show A from mfderiv I 𝓘(ℝ, A) i (stripMap (negativeBreakingPreglue C w u R) z)
        (continuationNativeResidual K (negativeBreakingPreglue C w u R) z))‖ ≤
          M₀ * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨r, hr, _, D, hD, hphysical⟩ := exists_ambient_residual_chart_bound i C
  obtain ⟨B₀, hB₀, hjet⟩ := eventually_cutoffCoordinate_C1 C u.map w.map
    u.smooth w.smooth hrate hB hu hw
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ B₀ * Real.exp (-(rate * (R / 2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hhalf.const_mul_atTop hrate)).const_mul B₀
  refine ⟨(D + 1) * B₀, mul_pos (by linarith) hB₀, ?_⟩
  filter_upwards [hhalf.eventually hjet, eventually_ge_atTop R₀,
    hexp.eventually (gt_mem_nhds hr)] with R hjetR hR hsmall
  intro z hz hwindow
  have hAt := hgood.at_length R hR
  have hsize : ‖negativeCoordinate C w u R z‖ +
      ‖fderiv ℝ (negativeCoordinate C w u R) z‖ ≤ B₀ * Real.exp (-(rate * (R / 2))) := by
    have h := hjetR (z + (R / 2, 0))
      ⟨by simpa only [Prod.fst_add, mem_Icc] using abs_le.mp hwindow,
        by simpa only [Prod.snd_add, add_zero] using hz⟩
    have hD : fderiv ℝ (negativeCoordinate C w u R) z =
        fderiv ℝ (cutoffCoordinate C u.map w.map (R / 2)) (z + (R / 2, 0)) := by
      change fderiv ℝ (fun q : Point ↦
        cutoffCoordinate C u.map w.map (R / 2) (q + (R / 2, 0))) z = _
      exact fderiv_comp_add_right (R / 2, 0)
    rw [hD]
    exact h
  obtain ⟨hmap, htarget⟩ := negative_coordinate_germ C w u hAt hz hwindow
  have hξ := coordinate_differentiableAt_of_physical_germ C
    (negativeBreakingPreglue C w u R) hAt.smooth (negativeCoordinate C w u R) hz hmap htarget
  have hsmall' : ‖negativeCoordinate C w u R z‖ ≤ r :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hsize.trans hsmall.le))
  have hExact : K.ExactOnStripData P {z.1} :=
    exactOnStripData_mono hAt.splice_exact (by
      intro s hs
      rw [mem_singleton_iff.mp hs]
      obtain ⟨hl, hu⟩ := abs_le.mp hwindow
      exact ⟨by linarith, by linarith⟩)
  calc
    _ ≤ D * ‖fderiv ℝ (negativeCoordinate C w u R) z‖ :=
      hphysical K (negativeBreakingPreglue C w u R) (negativeCoordinate C w u R)
        z hz hξ hsmall' hmap hExact
    _ ≤ D * (B₀ * Real.exp (-(rate * (R / 2)))) :=
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg _)).trans hsize) hD
    _ ≤ (D + 1) * B₀ * Real.exp (-(rate * (R / 2))) := by
      nlinarith [Real.exp_pos (-(rate * (R / 2)))]

end Negative

section Positive

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- The actual positive coordinate at the original source location. -/
def positiveCoordinate (R : ℝ) (z : Point) : V :=
  cutoffCoordinate C w.map u.map (R / 2) (z - (R / 2, 0))

/-- The positive buffered physical formula, including both seam endpoints. -/
theorem positive_coordinate_germ {R : ℝ}
    (hR : PositiveBreakingPreglueAtLength C w u R) {z : Point}
    (hz : z ∈ openStrip) (hwindow : |z.1 - R / 2| ≤ 1) :
    (stripMap (positiveBreakingPreglue C w u R) =ᶠ[𝓝 z]
      fun q ↦ C.flow q.2 (C.chart.symm (positiveCoordinate C w u R q))) ∧
    (∀ᶠ q in 𝓝 z, positiveCoordinate C w u R q ∈ C.chart.target) := by
  let U : Set Point := {q | |q.1 - R / 2| < 2} ∩ openStrip
  have hU : IsOpen U := (isOpen_lt (continuous_fst.sub continuous_const).abs
    continuous_const).inter (isOpen_Ioo.preimage continuous_snd)
  have hUz : z ∈ U := ⟨lt_of_le_of_lt hwindow (show (1 : ℝ) < 2 from one_lt_two), hz⟩
  have hnear := hU.mem_nhds hUz
  have hboth : ∀ᶠ q in 𝓝 z,
      stripMap (positiveBreakingPreglue C w u R) q =
        C.flow q.2 (C.chart.symm (positiveCoordinate C w u R q)) ∧
      positiveCoordinate C w u R q ∈ C.chart.target := by
    filter_upwards [hnear] with q hq
    have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq.2
    obtain ⟨hw, hu, hξ⟩ := hR.neck_chart q hqC hq.1.le
    refine ⟨?_, hξ⟩
    have hshift : (q - (R / 2, 0)) - (R / 2, 0) = q - (R, 0) := by
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] <;> ring
    have hw' : C.straight w.map ((q - (R / 2, 0)) + (R / 2, 0)) ∈
        C.chart.source := by simpa only [sub_add_cancel] using hw
    have hu' : C.straight u.map ((q - (R / 2, 0)) - (R / 2, 0)) ∈
        C.chart.source := by simpa only [hshift] using hu
    rw [hR.formula q hqC]
    unfold ChordFlowCoordinates.positiveFormula ChordFlowCoordinates.positiveSplice
    rw [StripGluing.chartPreglue_eq_inverse _ _ _ hw' hu']
    rfl
  exact ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2⟩

/-- The original physical positive residual has the same quantitative
decay as the negative splice, at the other original source location. -/
theorem exists_positive_ambient_residual_exp
    [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ A]
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ : ℝ} (hgood : PositiveBreakingPreglueAt C w u R₀)
    {rate B : ℝ} (hrate : 0 < rate) (hB : 0 < B)
    (hw : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) closedStrip (s, t)‖ ≤
            B * Real.exp (-(rate * s)))
    (hu : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s, t)‖ ≤
            B * Real.exp (rate * s)) :
    ∃ M₀ > (0 : ℝ), ∀ᶠ R in atTop, ∀ z ∈ openStrip, |z.1 - R / 2| ≤ 1 →
      ‖(show A from mfderiv I 𝓘(ℝ, A) i (stripMap (positiveBreakingPreglue C w u R) z)
        (continuationNativeResidual K (positiveBreakingPreglue C w u R) z))‖ ≤
          M₀ * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨r, hr, _, D, hD, hphysical⟩ := exists_ambient_residual_chart_bound i C
  obtain ⟨B₀, hB₀, hjet⟩ := eventually_cutoffCoordinate_C1 C w.map u.map
    w.smooth u.smooth hrate hB hw hu
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ B₀ * Real.exp (-(rate * (R / 2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hhalf.const_mul_atTop hrate)).const_mul B₀
  refine ⟨(D + 1) * B₀, mul_pos (by linarith) hB₀, ?_⟩
  filter_upwards [hhalf.eventually hjet, eventually_ge_atTop R₀,
    hexp.eventually (gt_mem_nhds hr)] with R hjetR hR hsmall
  intro z hz hwindow
  have hAt := hgood.at_length R hR
  have hsize : ‖positiveCoordinate C w u R z‖ +
      ‖fderiv ℝ (positiveCoordinate C w u R) z‖ ≤ B₀ * Real.exp (-(rate * (R / 2))) := by
    have h := hjetR (z - (R / 2, 0))
      ⟨by simpa only [Prod.fst_sub, mem_Icc] using abs_le.mp hwindow,
        by simpa only [Prod.snd_sub, sub_zero] using hz⟩
    have hD : fderiv ℝ (positiveCoordinate C w u R) z =
        fderiv ℝ (cutoffCoordinate C w.map u.map (R / 2)) (z - (R / 2, 0)) := by
      change fderiv ℝ (fun q : Point ↦
        cutoffCoordinate C w.map u.map (R / 2) (q - (R / 2, 0))) z = _
      exact fderiv_comp_sub (R / 2, 0)
    rw [hD]
    exact h
  obtain ⟨hmap, htarget⟩ := positive_coordinate_germ C w u hAt hz hwindow
  have hξ := coordinate_differentiableAt_of_physical_germ C
    (positiveBreakingPreglue C w u R) hAt.smooth (positiveCoordinate C w u R) hz hmap htarget
  have hsmall' : ‖positiveCoordinate C w u R z‖ ≤ r :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hsize.trans hsmall.le))
  have hExact : K.ExactOnStripData P {z.1} :=
    exactOnStripData_mono hAt.splice_exact (by
      intro s hs
      rw [mem_singleton_iff.mp hs]
      obtain ⟨hl, hu⟩ := abs_le.mp hwindow
      exact ⟨by linarith, by linarith⟩)
  calc
    _ ≤ D * ‖fderiv ℝ (positiveCoordinate C w u R) z‖ :=
      hphysical K (positiveBreakingPreglue C w u R) (positiveCoordinate C w u R)
        z hz hξ hsmall' hmap hExact
    _ ≤ D * (B₀ * Real.exp (-(rate * (R / 2)))) :=
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg _)).trans hsize) hD
    _ ≤ (D + 1) * B₀ * Real.exp (-(rate * (R / 2))) := by
      nlinarith [Real.exp_pos (-(rate * (R / 2)))]

end Positive

end JainFirst.Unconditional.ContinuationPreglueResidual
