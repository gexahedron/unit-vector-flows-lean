module

public import JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityReadback
public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityReadback
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-!
# Actual density readings from the original continuation first jets

The central component is read without a source translation. At an escaping
end, the original coefficients agree with the specified autonomous datum on
each sufficiently late evaluation window. Canonical first chart jets give
the corresponding density limit for the literal shifted maps. These maps
are not asserted to solve a global autonomous equation.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLimitUniqueness

open Floer ContinuationCentralEquationPassage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

omit [FiniteDimensional ℝ E] in
private theorem limitDensity_map (K : ContinuationData form)
    (m : C(ChordInterval × ChordInterval, M)) (q : Point) :
    continuationLimitDensity K (stripMap m) q = continuationDensity K m q := by
  rw [continuationLimitDensity_eq_native]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem limitDensity_ofStripData (A : StripData form)
    (m : C(ChordInterval × ChordInterval, M)) (q : Point) :
    continuationLimitDensity (ContinuationData.ofStripData A) (stripMap m) q =
      stripDensity A m q := by
  rw [continuationLimitDensity_eq_native, stripDensity, stripTimeDerivative]
  rfl

/-- The original local chart formula applies to arbitrary differentiable
maps. It requires no equation, ends, energy or strip-membership certificate. -/
private theorem intrinsic_density_tendsto_of_first_jets
    (hω : form.IsNondegenerate) (K : ContinuationData form)
    {f : ℕ → Point → M} {v : Point → M} {q : Point}
    (hf : ∀ᶠ n in atTop, MDifferentiableAt IR I (f n) q)
    (hv : MDifferentiableAt IR I v q)
    (hValues : Tendsto (fun n ↦ f n q) atTop (𝓝 (v q)))
    (hFirst : Tendsto (fun n ↦ fderiv ℝ (extChartAt I (v q) ∘ f n) q)
      atTop (𝓝 (fderiv ℝ (extChartAt I (v q) ∘ v) q))) :
    Tendsto (fun n ↦ continuationLimitDensity K (f n) q) atTop
      (𝓝 (continuationLimitDensity K v q)) := by
  let p := v q
  let χ := extChartAt I p
  let Q : Set ((Point × E) × (Point →L[ℝ] E)) :=
    (univ ×ˢ χ.target) ×ˢ univ
  have hp : v q ∈ χ.source := mem_extChartAt_source p
  have hqQ : ((q, χ (v q)), fderiv ℝ (χ ∘ v) q) ∈ Q :=
    ⟨⟨mem_univ _, χ.map_source hp⟩, mem_univ _⟩
  have hChart : Tendsto (fun n ↦ χ (f n q)) atTop (𝓝 (χ (v q))) :=
    (continuousAt_extChartAt' hp).tendsto.comp hValues
  have hJet : Tendsto
      (fun n ↦ ((q, χ (f n q)), fderiv ℝ (χ ∘ f n) q)) atTop
      (𝓝 ((q, χ (v q)), fderiv ℝ (χ ∘ v) q)) :=
    (tendsto_const_nhds.prodMk_nhds hChart).prodMk_nhds hFirst
  have hWithin : Tendsto
      (fun n ↦ ((q, χ (f n q)), fderiv ℝ (χ ∘ f n) q)) atTop
      (𝓝[Q] ((q, χ (v q)), fderiv ℝ (χ ∘ v) q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hJet, ?_⟩
    filter_upwards [hValues.eventually ((isOpen_extChartAt_source p).mem_nhds hp)]
      with n hn
    exact ⟨⟨mem_univ _, χ.map_source hn⟩, mem_univ _⟩
  have hCont : Tendsto (centralChartJetDensity K p)
      (𝓝[Q] ((q, χ (v q)), fderiv ℝ (χ ∘ v) q))
      (𝓝 (centralChartJetDensity K p ((q, χ (v q)), fderiv ℝ (χ ∘ v) q))) :=
    continuousOn_centralChartJetDensity (D := K) hω p _ hqQ
  have hDensity := hCont.comp hWithin
  have hCentre := centralChartJetDensity_eq_intrinsic (D := K) p hv hp
  rw [hCentre] at hDensity
  refine hDensity.congr' ?_
  filter_upwards [hf, hValues.eventually ((isOpen_extChartAt_source p).mem_nhds hp)]
    with n hn hc
  exact centralChartJetDensity_eq_intrinsic (D := K) p hn hc

/-- The actual unchanged central continuation first jets give the original
physical density on the entire source exhaustion. No energy is assumed. -/
theorem central_densityReading (hω : form.IsNondegenerate)
    {centralInput centralOutput : C(ChordInterval, M)}
    (w : ℕ → ContinuationStrip D lower upper input output)
    (centre : ContinuationStrip D lower upper centralInput centralOutput)
    (h : FirstJetReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) centre.map) :
    DensityReading w (fun _ ↦ 0) (continuationDensity D centre.map) := by
  apply densityReading_of_openStrip
  intro q hq
  have hN : closedStrip ∈ 𝓝 q := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
    (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hValues : Tendsto (fun n ↦ stripMap (w n).map q) atTop
      (𝓝 (stripMap centre.map q)) := by
    simpa only [show ((0 : ℝ), (0 : ℝ)) = (0 : Point) from rfl, add_zero]
      using h.values.tendsto_at (Ioo_subset_Icc_self hq)
  have hFirst : Tendsto
      (fun n ↦ fderiv ℝ (extChartAt I (stripMap centre.map q) ∘ stripMap (w n).map) q)
      atTop (𝓝 (fderiv ℝ (extChartAt I (stripMap centre.map q) ∘ stripMap centre.map) q)) := by
    simpa only [compactStripShift_zero] using h.first q hq
  have hDensity := continuation_density_of_pointwise_first_jet hω w hq
    ((centre.smooth.contMDiffAt hN).mdifferentiableAt (by simp)) hValues hFirst
  simpa only [limitDensity_map, show ((0 : ℝ), (0 : ℝ)) = (0 : Point) from rfl,
    add_zero] using hDensity

/-- The original endpoint coefficients and first jets identify the
shifted original continuation density with the actual autonomous end
density. Only the evaluation point must eventually lie in the exact end. -/
theorem end_densityReading (hω : form.IsNondegenerate)
    {A : StripData form} {A₀ A₁ : Set M} {i o : HamiltonianChord A A₀ A₁}
    (w : ℕ → ContinuationStrip D lower upper input output) (u : Strip A i o)
    (a : ℕ → ℝ)
    (h : FirstJetReading (I := I) (fun n ↦ (w n).map) a u.map)
    {S : Set ℝ} (hExact : D.ExactOnStripData A S)
    (hTail : ∀ q ∈ openStrip, ∀ᶠ n in atTop, q.1 + a n ∈ S) :
    DensityReading w a (stripDensity A u.map) := by
  apply densityReading_of_openStrip
  intro q hq
  have hN : closedStrip ∈ 𝓝 q := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
    (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hValues : Tendsto
      (fun n ↦ stripMap (compactStripShift (a n) (w n).map) q) atTop
      (𝓝 (stripMap u.map q)) := by
    refine (h.values.tendsto_at (Ioo_subset_Icc_self hq)).congr'
      (Eventually.of_forall fun n ↦ ?_)
    change stripMap (w n).map (q + (a n,0)) =
      stripMap (compactStripShift (a n) (w n).map) q
    rw [stripMap_compactStripShift]
    exact congrArg (stripMap (w n).map) (Prod.ext rfl (add_zero q.2))
  have hDensity := intrinsic_density_tendsto_of_first_jets hω
    (ContinuationData.ofStripData A)
    (Eventually.of_forall fun n ↦
      (((w n).compactStripShift_smooth (a n)).contMDiffAt hN).mdifferentiableAt (by simp))
    ((u.smooth.contMDiffAt hN).mdifferentiableAt (by simp)) hValues (h.first q hq)
  have hAutonomous : Tendsto
      (fun n ↦ stripDensity A (compactStripShift (a n) (w n).map) q) atTop
      (𝓝 (stripDensity A u.map q)) := by
    simpa only [limitDensity_ofStripData] using hDensity
  refine hAutonomous.congr' ?_
  filter_upwards [hTail q hq] with n hn
  exact (w n).compactStripShift_density_onEnd hExact (a n) q hq hn

/-- The negative autonomous endpoint is read with the original negative
centres and original exact half-line. No tail threshold is reselected. -/
theorem negative_end_densityReading (hω : form.IsNondegenerate)
    {A : StripData form} {A₀ A₁ : Set M} {i o : HamiltonianChord A A₀ A₁}
    (w : ℕ → ContinuationStrip D lower upper input output) (u : Strip A i o)
    (a : ℕ → ℝ)
    (h : FirstJetReading (I := I) (fun n ↦ (w n).map) a u.map)
    {c : ℝ} (hExact : D.ExactOnStripData A (Iic c))
    (hEscape : Tendsto a atTop atBot) :
    DensityReading w a (stripDensity A u.map) := by
  apply end_densityReading hω w u a h hExact
  intro q _
  filter_upwards [hEscape.eventually (eventually_le_atBot (c - q.1))] with n hn
  change q.1 + a n ≤ c
  linarith

/-- The positive autonomous endpoint is read with the original positive
centres and original exact half-line. -/
theorem positive_end_densityReading (hω : form.IsNondegenerate)
    {A : StripData form} {A₀ A₁ : Set M} {i o : HamiltonianChord A A₀ A₁}
    (w : ℕ → ContinuationStrip D lower upper input output) (u : Strip A i o)
    (a : ℕ → ℝ)
    (h : FirstJetReading (I := I) (fun n ↦ (w n).map) a u.map)
    {c : ℝ} (hExact : D.ExactOnStripData A (Ici c))
    (hEscape : Tendsto a atTop atTop) :
    DensityReading w a (stripDensity A u.map) := by
  apply end_densityReading hω w u a h hExact
  intro q _
  filter_upwards [hEscape.eventually (eventually_ge_atTop (c - q.1))] with n hn
  change c ≤ q.1 + a n
  linarith

end JainFirst.Unconditional.ContinuationLimitUniqueness
