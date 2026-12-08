module

public import JainFirst.Unconditional.ContinuationChordEnds.Reading
public import JainFirst.Unconditional.ContinuationEndWindowPassage.WindowGradient

/-!
# A first-jet bound for one raw map on a window of small endpoint energy

Blueprint action `continuation-maps--central-level-chord-ends`, lane `continuation_chord_ends`.

The confined endpoint estimate `ContinuationEndWindowPassage.exists_localGradientEstimate` is stated for
compactified squares. It is applied here to the localized square of a raw closed-strip map, so it
bounds the first jet of the map at every point of the slice `s`, as soon as the endpoint equation and
labels hold on the unit window around `s` and the endpoint energy of that window is below one threshold.
The threshold and the bound depend only on the endpoint datum, the two closed Lagrangian labels and the
compact confinement set. The estimate is of `r² + E` type: it gives a bounded, not a small, derivative.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordEnds

open JainFirst.Floer JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

/-- The closed unit window of the closed strip around the slice `s`. -/
abbrev unitWindow (s : ℝ) : Set R2 := Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) 1

theorem unitWindow_subset_closedStrip (s : ℝ) : unitWindow s ⊆ closedStrip :=
  fun _ hz ↦ hz.2

theorem measurableSet_unitWindow (s : ℝ) : MeasurableSet (unitWindow s) :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem abs_sub_lt_of_mem_ball {z q : R2} {r : ℝ} (hq : q ∈ ball z r) :
    |q.1 - z.1| < r := by
  have h := mem_ball.1 hq
  rw [Prod.dist_eq, Real.dist_eq] at h
  exact (le_max_left _ _).trans_lt h

private theorem relativeBall_subset_unitWindow {s t r : ℝ} (hr : r ≤ 1) :
    relativeBall (s, t) r ⊆ unitWindow s := by
  intro q hq
  have h := abs_sub_lt_of_mem_ball hq.1
  refine ⟨⟨?_, ?_⟩, hq.2⟩ <;> linarith [(abs_lt.1 h).1, (abs_lt.1 h).2]

/-- **First-jet bound on one slice.** There are a threshold `δ > 0` and a bound `G` such that every
smooth closed-strip map with values in the compact set, satisfying the endpoint equation and the two
labels on the unit window around `s`, with endpoint energy of that window below `δ`, has squared first
jet at most `G` at every point of the slice `s`. -/
theorem exists_slice_gradient_bound
    (hform : form.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    (hιe : IsEmbedding ι) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hform.IsLagrangianEmbedding I₀ j₀) (hj₁ : hform.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {Kc : Set M} (hKc : IsCompact Kc) (A : StripData form) :
    ∃ δ > 0, ∃ G ≥ (0 : ℝ), ∀ {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip) {s : ℝ},
      MapsTo v closedStrip Kc →
      (∀ z ∈ openStrip, |z.1 - s| < 1 → StripEquationAt A v z) →
      (∀ z ∈ closedStrip, |z.1 - s| ≤ 1 → z.2 = 0 → v z ∈ range j₀) →
      (∀ z ∈ closedStrip, |z.1 - s| ≤ 1 → z.2 = 1 → v z ∈ range j₁) →
      IntegrableOn (stripRawDensity A v) (unitWindow s) →
      (∀ z ∈ unitWindow s, z ∈ openStrip → 0 ≤ stripRawDensity A v z) →
      (∫ z in unitWindow s, stripRawDensity A v z) < δ →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖fderivWithin ℝ (ι ∘ v) closedStrip (s, t)‖ ^ 2 ≤ G := by
  obtain ⟨δ₀, hδ₀, C, hC, hEst⟩ := exists_localGradientEstimate (P := A) hform hι hιe hj₀ hj₁
    hclosed₀ hclosed₁ hKc
  let ρ : ℝ := min (1 / 4) (δ₀ / 4)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ4 : ρ ≤ 1 / 4 := min_le_left _ _
  have hρδ : ρ ≤ δ₀ / 4 := min_le_right _ _
  have hρsq : ρ ^ 2 < δ₀ / 2 := by
    have : ρ ^ 2 ≤ (1 / 4) * (δ₀ / 4) := by
      rw [sq]; exact mul_le_mul hρ4 hρδ hρ.le (by norm_num)
    linarith
  refine ⟨δ₀ / 2, by positivity, C * (ρ ^ 2 + δ₀ / 2) / ρ ^ 2, by positivity, ?_⟩
  intro v hv s hvK hEq hL₀ hL₁ hInt hPos hE t ht
  let z : R2 := (s, t)
  let m := localSquare hv.continuousOn s
  have hz : z ∈ closedStrip := ht
  have hWsub : relativeBall z ρ ⊆ unitWindow s :=
    relativeBall_subset_unitWindow (hρ4.trans (by norm_num))
  have hWmeas : MeasurableSet (relativeBall z ρ) :=
    measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  have hnear (q : R2) (hq : q ∈ ball z ρ) : |q.1 - s| < 1 :=
    (abs_sub_lt_of_mem_ball hq).trans_le (hρ4.trans (by norm_num))
  -- the density of the square agrees with the raw density a.e. on the window
  have hdens : ∀ᵐ q ∂(volume.restrict (relativeBall z ρ)),
      stripDensity A m q = stripRawDensity A v q := by
    have hae := closedStrip_ae_le_openStrip (S := relativeBall z ρ) inter_subset_right
    rw [ae_restrict_iff' hWmeas]
    filter_upwards [hae] with q hq hqW
    rw [stripDensity_eq_stripRawDensity]
    exact stripRawDensity_congr
      (stripMap_localSquare_eventuallyEq hv.continuousOn (hq hqW) (hnear q hqW.1))
  have hIntW : IntegrableOn (stripRawDensity A v) (relativeBall z ρ) := hInt.mono_set hWsub
  have hIntSq : IntegrableOn (stripDensity A m) (relativeBall z ρ) :=
    hIntW.congr_fun_ae (EventuallyEq.symm hdens)
  have hEq' : (∫ q in relativeBall z ρ, stripDensity A m q) =
      ∫ q in relativeBall z ρ, stripRawDensity A v q := integral_congr_ae hdens
  have hPosW : 0 ≤ᵐ[volume.restrict (unitWindow s)] stripRawDensity A v := by
    rw [EventuallyLE, ae_restrict_iff' (measurableSet_unitWindow s)]
    filter_upwards [closedStrip_ae_le_openStrip (unitWindow_subset_closedStrip s)] with q hq hqW
    exact hPos q hqW (hq hqW)
  have hle : (∫ q in relativeBall z ρ, stripRawDensity A v q) ≤
      ∫ q in unitWindow s, stripRawDensity A v q :=
    setIntegral_mono_set hInt hPosW (Eventually.of_forall hWsub)
  have hnonneg : 0 ≤ ∫ q in relativeBall z ρ, stripRawDensity A v q :=
    setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hWsub hPosW)
  have hm := hEst m hz hρ hρ4 (localSquare_smooth hv s)
    (fun q hq ↦ (stripEquationAt_congr
      (stripMap_localSquare_eventuallyEq hv.continuousOn hq.2 (hnear q hq.1))).2
        (hEq q hq.2 (hnear q hq.1)))
    (fun q hq hq0 ↦ by
      have hqS : q ∈ closedStrip := by
        change q.2 ∈ Icc (0 : ℝ) 1
        rw [hq0]; exact ⟨le_rfl, zero_le_one⟩
      rw [stripMap_localSquare_of_near hv.continuousOn hqS (hnear q hq).le]
      exact hL₀ q hqS (hnear q hq).le hq0)
    (fun q hq hq1 ↦ by
      have hqS : q ∈ closedStrip := by
        change q.2 ∈ Icc (0 : ℝ) 1
        rw [hq1]; exact ⟨zero_le_one, le_rfl⟩
      rw [stripMap_localSquare_of_near hv.continuousOn hqS (hnear q hq).le]
      exact hL₁ q hqS (hnear q hq).le hq1)
    (fun q hq ↦ by
      obtain ⟨w, hw, hwq⟩ := stripMap_localSquare_mem_image hv.continuousOn s hq.2
      rw [← hwq]
      exact hvK hw)
    hIntSq (by rw [hEq']; positivity) (by rw [hEq']; linarith)
  rw [hEq'] at hm
  have hfd : fderivWithin ℝ (ι ∘ stripMap m) closedStrip z = fderivWithin ℝ (ι ∘ v) closedStrip z := by
    have hev := stripMap_localSquare_eventuallyEq_within hv.continuousOn
      (c := s) (z := z) (by simp [z])
    have hval : stripMap m z = v z :=
      stripMap_localSquare_of_near hv.continuousOn hz (by simp [z])
    exact (hev.fun_comp ι).fderivWithin_eq (congrArg ι hval)
  rw [hfd] at hm
  have hbound : ρ ^ 2 * ‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ ^ 2 ≤ C * (ρ ^ 2 + δ₀ / 2) :=
    hm.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hbound

end JainFirst.Unconditional.ContinuationChordEnds
