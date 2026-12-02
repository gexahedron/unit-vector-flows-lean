module

public import JainFirst.Pairwise.StripChartSliceEnergy
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.StripCore
import all JainFirst.StripCapsChart

/-!
# Vanishing caps at constant native strip ends

The native continuous compactification gives uniform smallness in every
centred chart. Finite energy supplies integrable slices of bounded energy;
the native chart estimate bounds their squared coordinate speed. The actual
smooth radial chart caps therefore have vanishing areas. No exponential
convergence, C¹ convergence, Hamiltonian pullback, or transversality of the
two boundary planes is used.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "T" => Icc (0 : ℝ) 1
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Continuous compactification gives uniform coordinate smallness at a
constant input chord in every prescribed centred partial chart. -/
theorem Strip.eventually_chart_small_atInput (u : Strip D input output)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {x : M}
    (hx : x ∈ ψ.source) (hcentre : ψ x = 0) (hend : ∀ t, input.val t = x)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in atTop, ∀ t ∈ T,
      stripMap u.map (s, t) ∈ ψ.source ∧ ‖ψ (stripMap u.map (s, t))‖ ≤ r := by
  have hn : ψ.source ∩ ψ ⁻¹' ball (0 : V) r ∈ 𝓝 x :=
    inter_mem (ψ.open_source.mem_nhds hx)
      ((ψ.toOpenPartialHomeomorph.continuousAt hx).preimage_mem_nhds
        (isOpen_ball.mem_nhds (by
          change ψ x ∈ ball (0 : V) r
          rw [hcentre]
          exact mem_ball_self hr)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atTop u.map) δ hδ
  filter_upwards [hu] with s hs t _
  have hnear : stripMap u.map (s, t) ∈ ball x δ := by
    simpa only [stripMap, u.atInput, hend, mem_ball, dist_comm] using hs (chordParameter t)
  exact ⟨(hsub hnear).1, (by simpa only [mem_preimage, mem_ball, dist_zero_right]
    using (hsub hnear).2 : ‖ψ (stripMap u.map (s, t))‖ < r).le⟩

/-- The same uniform coordinate smallness holds at the constant output chord. -/
theorem Strip.eventually_chart_small_atOutput (u : Strip D input output)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {x : M}
    (hx : x ∈ ψ.source) (hcentre : ψ x = 0) (hend : ∀ t, output.val t = x)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in atBot, ∀ t ∈ T,
      stripMap u.map (s, t) ∈ ψ.source ∧ ‖ψ (stripMap u.map (s, t))‖ ≤ r := by
  have hn : ψ.source ∩ ψ ⁻¹' ball (0 : V) r ∈ 𝓝 x :=
    inter_mem (ψ.open_source.mem_nhds hx)
      ((ψ.toOpenPartialHomeomorph.continuousAt hx).preimage_mem_nhds
        (isOpen_ball.mem_nhds (by
          change ψ x ∈ ball (0 : V) r
          rw [hcentre]
          exact mem_ball_self hr)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atBot u.map) δ hδ
  filter_upwards [hu] with s hs t _
  have hnear : stripMap u.map (s, t) ∈ ball x δ := by
    simpa only [stripMap, u.atOutput, hend, mem_ball, dist_comm] using hs (chordParameter t)
  exact ⟨(hsub hnear).1, (by simpa only [mem_preimage, mem_ball, dist_zero_right]
    using (hsub hnear).2 : ‖ψ (stripMap u.map (s, t))‖ < r).le⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- Small actual chart values and bounded native slice energies suffice for
vanishing manifold cap areas. The squared-speed bound is derived here from
the Floer equation, tameness, and compactness of a fixed chart ball. -/
theorem Strip.tendsto_chartCap_area_zero_of_small_values (u : Strip D input output)
    (hω : form.IsNondegenerate) {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hcentre : (0 : V) ∈ ψ.target)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {α : Type*} {l : Filter α} {a : α → ℝ} {C : ℝ}
    (hsmall : ∀ r > 0, ∀ᶠ i in l, ∀ t ∈ T,
      stripMap u.map (a i, t) ∈ ψ.source ∧ ‖ψ (stripMap u.map (a i, t))‖ ≤ r)
    (hE : ∀ᶠ i in l, IntegrableOn (fun t ↦ stripDensity D u.map (a i, t)) T)
    (hbound : ∀ᶠ i in l, u.sliceEnergy (a i) ≤ C) :
    Tendsto (fun i ↦ ∫ z in unitSquare,
      planeAreaDensity form.val (stripChartCap ψ (stripMap u.map) (a i)) z) l (𝓝 0) := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hcentre)
  let K := closedBall (0 : V) (R / 2)
  have hKψ : K ⊆ ψ.target :=
    (closedBall_subset_ball (half_lt_self hR)).trans hball
  obtain ⟨A, B, hA, _, hspeed⟩ :=
    exists_integral_native_chartSlice_speedSq_bound (D := D) (L₀ := L₀) (L₁ := L₁)
      hω ψ (isCompact_closedBall _ _) hKψ
  let C₁ := 2 * A * max C 0 + 2 * B ^ 2
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  let k := (‖σ.toBilinForm.toContinuousBilinearMap‖ / 4) * (1 + C₁)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  apply Metric.tendsto_nhds.2
  intro ε hε
  let r := min (R / 4) (ε / (k + 1))
  have hr : 0 < r := lt_min (div_pos hR (by norm_num)) (div_pos hε (by positivity))
  have hrR : r < R := (min_le_left _ _).trans_lt (by linarith)
  have hrK : r ≤ R / 2 := (min_le_left _ _).trans (by linarith)
  have hkr : k * r < ε := by
    calc
      _ < (k + 1) * r := mul_lt_mul_of_pos_right (lt_add_one k) hr
      _ ≤ (k + 1) * (ε / (k + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε := by field_simp [ne_of_gt (show 0 < k + 1 by positivity)]
  filter_upwards [hsmall r hr, hE, hbound] with i hi hEi hbi
  have hs : ∀ t ∈ T, stripMap u.map (a i, t) ∈ ψ.source := fun t ht ↦ (hi t ht).1
  have hv : ∀ t ∈ T, ‖ψ (stripMap u.map (a i, t))‖ ≤ r := fun t ht ↦ (hi t ht).2
  have hKi : ∀ t ∈ T, ψ (stripMap u.map (a i, t)) ∈ K := by
    intro t ht
    exact mem_closedBall_zero_iff.mpr ((hv t ht).trans hrK)
  have hsi : (∫ t in T,
      ‖derivWithin (stripCapSlice ψ (stripMap u.map) (a i)) T t‖ ^ 2) ≤ C₁ :=
    (hspeed u (a i) hs hKi hEi).trans (by
      dsimp [C₁]
      gcongr
      exact hbi.trans (le_max_left _ _))
  have hu : ContMDiffOn IR I 2 (stripMap u.map) ((univ : Set ℝ) ×ˢ T) :=
    (u.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).mono (fun _ hz ↦ hz.2)
  have hcap := abs_integral_stripChartCap_le_radius_mul_speedSq ψ hform
    hu hs hball hr.le hrR hv
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt (hcap.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl 1) hsi) (by positivity)))
  convert hkr using 1
  dsimp [k]
  ring

/-- Finite energy and the native continuous compactification construct
exhausting cuts with vanishing actual Darboux cap areas at both constant ends. -/
theorem Strip.exists_vanishing_end_chartCaps (u : Strip D input output)
    (hω : form.IsNondegenerate)
    {σMinus σPlus : SymplecticForm V}
    (ψMinus ψPlus : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {xMinus xPlus : M}
    (hxMinus : xMinus ∈ ψMinus.source) (hxPlus : xPlus ∈ ψPlus.source)
    (hcentreMinus : ψMinus xMinus = 0) (hcentrePlus : ψPlus xPlus = 0)
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus)
    (hformMinus : ∀ y ∈ ψMinus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σMinus (mfderiv I 𝓘(ℝ, V) ψMinus y v) (mfderiv I 𝓘(ℝ, V) ψMinus y w))
    (hformPlus : ∀ y ∈ ψPlus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σPlus (mfderiv I 𝓘(ℝ, V) ψPlus y v) (mfderiv I 𝓘(ℝ, V) ψPlus y w)) :
    ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      (∀ n, a n ≤ -(n : ℝ) ∧ (n : ℝ) ≤ b n) ∧
      Tendsto (fun n ↦ ∫ z in unitSquare,
        planeAreaDensity form.val (stripChartCap ψMinus (stripMap u.map) (a n)) z) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ z in unitSquare,
        planeAreaDensity form.val (stripChartCap ψPlus (stripMap u.map) (b n)) z) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hb, hcuts⟩ := u.exists_energy_controlled_cuts zero_lt_one
  refine ⟨a, b, ha, hb, fun n ↦ ⟨(hcuts n).1, (hcuts n).2.1⟩, ?_, ?_⟩
  · apply u.tendsto_chartCap_area_zero_of_small_values hω ψMinus
      (by simpa only [hcentreMinus] using ψMinus.map_source hxMinus) hformMinus
      (C := 1)
    · intro r hr
      exact ha.eventually (u.eventually_chart_small_atOutput ψMinus hxMinus hcentreMinus hendMinus hr)
    · exact Eventually.of_forall fun n ↦ (hcuts n).2.2.1
    · exact Eventually.of_forall fun n ↦ (hcuts n).2.2.2.2.1
  · apply u.tendsto_chartCap_area_zero_of_small_values hω ψPlus
      (by simpa only [hcentrePlus] using ψPlus.map_source hxPlus) hformPlus
      (C := 1)
    · intro r hr
      exact hb.eventually (u.eventually_chart_small_atInput ψPlus hxPlus hcentrePlus hendPlus hr)
    · exact Eventually.of_forall fun n ↦ (hcuts n).2.2.2.1
    · exact Eventually.of_forall fun n ↦ (hcuts n).2.2.2.2.2

end JainFirst.Floer
