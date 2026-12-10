module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Compact
public import JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral

/-!
# Quadratic energy bounds on the literal continuation splice

The original coordinate first jets decay at the original common end rate.
Their physical longitudinal derivative is the derivative of the same original
flow/chart readout.  A continuous quadratic coefficient is uniformly bounded
on a fixed compact coordinate ball, so its value on that derivative decays
quadratically.  The compact set is in the original finite-dimensional chart;
no compact-target assumption is imposed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer TauCeti.Floer
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "ds" => ((1, 0) : Point)

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}

/-- A fixed autonomous quadratic coefficient evaluated on the actual
ambient longitudinal velocity of the original compactified map. -/
def ambientLongitudinalQuadratic (i : M → A)
    (Q : (ℝ × A) → A →L[ℝ] A →L[ℝ] ℝ) (m : C(Square, M)) (z : Point) : ℝ :=
  Q (z.2, i (stripMap m z)) (fderiv ℝ (i ∘ stripMap m) z ds)
    (fderiv ℝ (i ∘ stripMap m) z ds)

/-- The literal original chart germ gives the physical longitudinal
chain rule, including points at the two splice seams. -/
theorem ambient_longitudinal_eq_chart_derivative
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (m : C(Square, M)) (ξ : Point → V) {z : Point}
    (hξ : DifferentiableAt ℝ ξ z) (hTarget : ξ z ∈ C.chart.target)
    (hmap : stripMap m =ᶠ[𝓝 z] fun q ↦ C.flow q.2 (C.chart.symm (ξ q))) :
    fderiv ℝ (i ∘ stripMap m) z ds =
      fderiv ℝ (ambientChordTube i C) (z.2, ξ z) (0, fderiv ℝ ξ z ds) := by
  have hg : DifferentiableAt ℝ (ambientChordTube i C) (z.2, ξ z) :=
    ((contDiffOn_ambientChordTube i C).contDiffAt
      ((isOpen_univ.prod C.chart.open_target).mem_nhds
        ⟨mem_univ _, hTarget⟩)).differentiableAt (by simp)
  have harg : HasFDerivAt (fun p : Point ↦ (p.2, ξ p))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ ξ z)) z :=
    hasFDerivAt_snd.prodMk hξ.hasFDerivAt
  have hemb : (fun p : Point ↦ ambientChordTube i C (p.2, ξ p)) =ᶠ[𝓝 z]
      i ∘ stripMap m := by
    filter_upwards [hmap] with p hp
    exact congrArg i hp.symm
  rw [← hemb.fderiv_eq]
  change fderiv ℝ (ambientChordTube i C ∘ fun p : Point ↦ (p.2, ξ p)) z ds = _
  rw [(hg.hasFDerivAt.comp z harg).fderiv]
  rfl

/-- Smooth original readout and a continuous original quadratic
coefficient give one uniform quadratic estimate on a fixed chart ball. -/
theorem exists_ambient_quadratic_chart_bound
    [FiniteDimensional ℝ V]
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (Q : (ℝ × A) → A →L[ℝ] A →L[ℝ] ℝ)
    (hQ : ContinuousOn (fun p : ℝ × V ↦ Q (p.1, ambientChordTube i C p))
      (univ ×ˢ C.chart.target)) :
    ∃ r > (0 : ℝ), closedBall (0 : V) r ⊆ C.chart.target ∧
      ∃ B ≥ (0 : ℝ), ∀ (m : C(Square, M)) (ξ : Point → V) (z : Point),
        z ∈ openStrip → DifferentiableAt ℝ ξ z → ‖ξ z‖ ≤ r →
        (stripMap m =ᶠ[𝓝 z] fun q ↦ C.flow q.2 (C.chart.symm (ξ q))) →
        ‖ambientLongitudinalQuadratic i Q m z‖ ≤ B * ‖fderiv ℝ ξ z‖ ^ 2 := by
  have hzero : (0 : V) ∈ C.chart.target := C.center_zero ▸ C.chart.map_source C.center_mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp C.chart.open_target 0 hzero
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hclosed : closedBall (0 : V) r ⊆ C.chart.target :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  let U : Set (ℝ × V) := univ ×ˢ C.chart.target
  let S : Set (ℝ × V) := Width ×ˢ closedBall (0 : V) r
  let g := ambientChordTube i C
  have hU : IsOpen U := isOpen_univ.prod C.chart.open_target
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hSU : S ⊆ U := fun p hp ↦ ⟨mem_univ _, hclosed hp.2⟩
  have hg : ContDiffOn ℝ ∞ g U := contDiffOn_ambientChordTube i C
  have hD : ContinuousOn (fderiv ℝ g) U :=
    hg.continuousOn_fderiv_of_isOpen hU (by simp)
  obtain ⟨D₀, hD₀⟩ := hS.exists_bound_of_continuousOn (hD.mono hSU)
  obtain ⟨Q₀, hQ₀⟩ := hS.exists_bound_of_continuousOn
    (E := A →L[ℝ] A →L[ℝ] ℝ)
    (f := fun p : ℝ × V ↦ Q (p.1, ambientChordTube i C p)) (hQ.mono hSU)
  let D := max D₀ 0
  let B := max Q₀ 0
  have hDnonneg : 0 ≤ D := le_max_right _ _
  have hBnonneg : 0 ≤ B := le_max_right _ _
  refine ⟨r, hr, hclosed, B * D ^ 2, by positivity, ?_⟩
  intro m ξ z hz hξ hξr hmap
  have hq : (z.2, ξ z) ∈ S :=
    ⟨Ioo_subset_Icc_self hz, mem_closedBall_zero_iff.mpr hξr⟩
  have hd : ‖fderiv ℝ g (z.2, ξ z)‖ ≤ D :=
    (hD₀ _ hq).trans (le_max_left _ _)
  have hqbound : ‖Q (z.2, i (stripMap m z))‖ ≤ B := by
    have he : i (stripMap m z) = g (z.2, ξ z) := congrArg i hmap.eq_of_nhds
    rw [he]
    exact (hQ₀ _ hq).trans (le_max_left _ _)
  let v := fderiv ℝ (i ∘ stripMap m) z ds
  have hv : ‖v‖ ≤ D * ‖fderiv ℝ ξ z‖ := by
    dsimp only [v]
    rw [ambient_longitudinal_eq_chart_derivative i C m ξ hξ
      (hclosed (mem_closedBall_zero_iff.mpr hξr)) hmap]
    have hdir : ‖fderiv ℝ ξ z ds‖ ≤ ‖fderiv ℝ ξ z‖ := by
      simpa only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one,
        mul_one] using (fderiv ℝ ξ z).le_opNorm ds
    refine ((fderiv ℝ g (z.2, ξ z)).le_opNorm _).trans ?_
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact mul_le_mul hd hdir (norm_nonneg _) hDnonneg
  calc
    ‖ambientLongitudinalQuadratic i Q m z‖ ≤
        (‖Q (z.2, i (stripMap m z))‖ * ‖v‖) * ‖v‖ :=
      ((Q _ v).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((Q _).le_opNorm v) (norm_nonneg _))
    _ ≤ (B * (D * ‖fderiv ℝ ξ z‖)) * (D * ‖fderiv ℝ ξ z‖) := by
      gcongr
    _ = (B * D ^ 2) * ‖fderiv ℝ ξ z‖ ^ 2 := by ring

section Negative

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- Quadratic energy on the actual negative splice decays at the square
of the original first-jet rate.  All constants precede the neck length. -/
theorem exists_negative_preglue_quadratic_exp
    [FiniteDimensional ℝ V]
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (Q : (ℝ × A) → A →L[ℝ] A →L[ℝ] ℝ)
    (hQ : ContinuousOn (fun p : ℝ × V ↦ Q (p.1, ambientChordTube i C p))
      (univ ×ˢ C.chart.target))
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
      ‖ambientLongitudinalQuadratic i Q (negativeBreakingPreglue C w u R) z‖ ≤
        M₀ * (Real.exp (-(rate * (R / 2)))) ^ 2 := by
  obtain ⟨r, hr, _, D, hD, hphysical⟩ := exists_ambient_quadratic_chart_bound i C Q hQ
  obtain ⟨B₀, hB₀, hjet⟩ := eventually_cutoffCoordinate_C1 C u.map w.map
    u.smooth w.smooth hrate hB hu hw
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ B₀ * Real.exp (-(rate * (R / 2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hhalf.const_mul_atTop hrate)).const_mul B₀
  refine ⟨(D + 1) * B₀ ^ 2, mul_pos (by linarith) (sq_pos_of_pos hB₀), ?_⟩
  filter_upwards [hhalf.eventually hjet, eventually_ge_atTop R₀,
    hexp.eventually (gt_mem_nhds hr)] with R hjetR hR hsmall
  intro z hz hwindow
  have hAt := hgood.at_length R hR
  have hsize : ‖negativeCoordinate C w u R z‖ +
      ‖fderiv ℝ (negativeCoordinate C w u R) z‖ ≤ B₀ * Real.exp (-(rate * (R / 2))) := by
    have h := hjetR (z + (R / 2, 0))
      ⟨by simpa only [Prod.fst_add, mem_Icc] using abs_le.mp hwindow,
        by simpa only [Prod.snd_add, add_zero] using hz⟩
    have hderiv : fderiv ℝ (negativeCoordinate C w u R) z =
        fderiv ℝ (cutoffCoordinate C u.map w.map (R / 2)) (z + (R / 2, 0)) := by
      exact fderiv_comp_add_right (R / 2, 0)
    rw [hderiv]
    exact h
  obtain ⟨hmap, htarget⟩ := negative_coordinate_germ C w u hAt hz hwindow
  have hξ := coordinate_differentiableAt_of_physical_germ C
    (negativeBreakingPreglue C w u R) hAt.smooth (negativeCoordinate C w u R) hz hmap htarget
  have hsmall' : ‖negativeCoordinate C w u R z‖ ≤ r :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hsize.trans hsmall.le))
  have hd : ‖fderiv ℝ (negativeCoordinate C w u R) z‖ ≤
      B₀ * Real.exp (-(rate * (R / 2))) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hsize
  calc
    _ ≤ D * ‖fderiv ℝ (negativeCoordinate C w u R) z‖ ^ 2 :=
      hphysical _ _ z hz hξ hsmall' hmap
    _ ≤ D * (B₀ * Real.exp (-(rate * (R / 2)))) ^ 2 := by gcongr
    _ ≤ (D + 1) * B₀ ^ 2 * (Real.exp (-(rate * (R / 2)))) ^ 2 := by
      nlinarith [sq_nonneg (B₀ * Real.exp (-(rate * (R / 2))))]

end Negative

section Positive

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- The same original-rate quadratic estimate at the positive splice. -/
theorem exists_positive_preglue_quadratic_exp
    [FiniteDimensional ℝ V]
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (Q : (ℝ × A) → A →L[ℝ] A →L[ℝ] ℝ)
    (hQ : ContinuousOn (fun p : ℝ × V ↦ Q (p.1, ambientChordTube i C p))
      (univ ×ˢ C.chart.target))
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
      ‖ambientLongitudinalQuadratic i Q (positiveBreakingPreglue C w u R) z‖ ≤
        M₀ * (Real.exp (-(rate * (R / 2)))) ^ 2 := by
  obtain ⟨r, hr, _, D, hD, hphysical⟩ := exists_ambient_quadratic_chart_bound i C Q hQ
  obtain ⟨B₀, hB₀, hjet⟩ := eventually_cutoffCoordinate_C1 C w.map u.map
    w.smooth u.smooth hrate hB hw hu
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ B₀ * Real.exp (-(rate * (R / 2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hhalf.const_mul_atTop hrate)).const_mul B₀
  refine ⟨(D + 1) * B₀ ^ 2, mul_pos (by linarith) (sq_pos_of_pos hB₀), ?_⟩
  filter_upwards [hhalf.eventually hjet, eventually_ge_atTop R₀,
    hexp.eventually (gt_mem_nhds hr)] with R hjetR hR hsmall
  intro z hz hwindow
  have hAt := hgood.at_length R hR
  have hsize : ‖positiveCoordinate C w u R z‖ +
      ‖fderiv ℝ (positiveCoordinate C w u R) z‖ ≤ B₀ * Real.exp (-(rate * (R / 2))) := by
    have h := hjetR (z - (R / 2, 0))
      ⟨by simpa only [Prod.fst_sub, mem_Icc] using abs_le.mp hwindow,
        by simpa only [Prod.snd_sub, sub_zero] using hz⟩
    have hderiv : fderiv ℝ (positiveCoordinate C w u R) z =
        fderiv ℝ (cutoffCoordinate C w.map u.map (R / 2)) (z - (R / 2, 0)) := by
      exact fderiv_comp_sub (R / 2, 0)
    rw [hderiv]
    exact h
  obtain ⟨hmap, htarget⟩ := positive_coordinate_germ C w u hAt hz hwindow
  have hξ := coordinate_differentiableAt_of_physical_germ C
    (positiveBreakingPreglue C w u R) hAt.smooth (positiveCoordinate C w u R) hz hmap htarget
  have hsmall' : ‖positiveCoordinate C w u R z‖ ≤ r :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hsize.trans hsmall.le))
  have hd : ‖fderiv ℝ (positiveCoordinate C w u R) z‖ ≤
      B₀ * Real.exp (-(rate * (R / 2))) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hsize
  calc
    _ ≤ D * ‖fderiv ℝ (positiveCoordinate C w u R) z‖ ^ 2 :=
      hphysical _ _ z hz hξ hsmall' hmap
    _ ≤ D * (B₀ * Real.exp (-(rate * (R / 2)))) ^ 2 := by gcongr
    _ ≤ (D + 1) * B₀ ^ 2 * (Real.exp (-(rate * (R / 2)))) ^ 2 := by
      nlinarith [sq_nonneg (B₀ * Real.exp (-(rate * (R / 2))))]

end Positive

end JainFirst.Unconditional.ContinuationEnergyConvergence
