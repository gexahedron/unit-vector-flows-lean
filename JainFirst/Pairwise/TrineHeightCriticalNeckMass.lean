module

public import JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessDisc
import all JainFirst.HamiltonianFirstBubbleData
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exhaustion of the original source energy by the critical first disc

The footprint retained by a physical first-bubble witness has the full
component area. If that area exhausts the original source energy bound,
the energy of its actual complement tends to zero. The same conclusion
holds on every varying source set eventually disjoint from the footprint.
The footprint shrinks to the original concentration point, so all source
energy outside any fixed neighborhood of that point tends to zero.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}
  {u : ℕ → Floer.Strip D input output} {e : M → W}
  {upper : Bool} {z₀ : ℂ} {A : ℝ}

namespace PhysicalFirstBubbleWitness

/-- The expanding bubble window, on the original physical source. -/
def diagonalFootprint (w : PhysicalFirstBubbleWitness u e upper z₀ A) (n : ℕ) : Set ℂ :=
  w.component.chart upper (w.center n) (w.scale n) ''
    (w.component.locus ∩ closedBall 0 ((n : ℝ) + 1))

/-- The literal retained diagonal footprint is compact. -/
theorem isCompact_diagonalFootprint
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) (n : ℕ) :
    IsCompact (w.diagonalFootprint n) := by
  have hL : IsClosed w.component.locus := by
    cases w.component with
    | inl s => exact isClosed_univ
    | inr d => exact isClosed_le continuous_const Complex.continuous_im
  apply ((isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)).inter_left hL).image
  cases w.component with
  | inl s =>
      change Continuous (fun z : ℂ ↦ w.center n + w.scale n • z)
      fun_prop
  | inr d =>
      cases upper
      · change Continuous (fun z : ℂ ↦ w.center n + w.scale n • z)
        fun_prop
      · change Continuous (fun z : ℂ ↦ w.center n - w.scale n • z)
        fun_prop

/-- Both boundary orientations obey the same physical radius bound. -/
theorem diagonalFootprint_dist_le
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) (n : ℕ)
    {z : ℂ} (hz : z ∈ w.diagonalFootprint n) :
    dist z z₀ ≤ dist (w.center n) z₀ + |w.scale n| * ((n : ℝ) + 1) := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hnorm : ‖x‖ ≤ (n : ℝ) + 1 := mem_closedBall_zero_iff.1 hx.2
  have hrad : dist (w.component.chart upper (w.center n) (w.scale n) x)
      (w.center n) ≤ |w.scale n| * ((n : ℝ) + 1) := by
    cases w.component with
    | inl s =>
        simpa [PhysicalFirstBubbleComponent.chart, dist_eq_norm, norm_smul,
          Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hnorm (abs_nonneg (w.scale n))
    | inr d =>
        cases upper <;>
          simpa [PhysicalFirstBubbleComponent.chart, dist_eq_norm, norm_smul,
            Real.norm_eq_abs, sub_sub_cancel_left] using
              mul_le_mul_of_nonneg_left hnorm (abs_nonneg (w.scale n))
  exact (dist_triangle _ (w.center n) z₀).trans (by linarith)

/-- The same full-area footprints shrink into every fixed neighborhood of
the concentration point; no new subsequence is chosen. -/
theorem diagonalFootprint_eventually_subset_ball
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, w.diagonalFootprint n ⊆ ball z₀ r := by
  have hsmall : Tendsto
      (fun n ↦ dist (w.center n) z₀ + |w.scale n| * ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 w.center_tendsto).add w.shrinking
  exact (hsmall.eventually (gt_mem_nhds hr)).mono fun n hn z hz ↦
    mem_ball.2 ((w.diagonalFootprint_dist_le n hz).trans_lt hn)

/-- Exact energy subtraction on the original source, before taking limits. -/
theorem diagonalFootprint_complement_mass
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) (n : ℕ) :
    (∫ z in (w.diagonalFootprint n)ᶜ, (u (w.sub n)).complexDensity z) =
      (u (w.sub n)).energy - ∫ z in w.diagonalFootprint n, (u (w.sub n)).complexDensity z := by
  have h := integral_add_compl (w.isCompact_diagonalFootprint n).measurableSet
    (u (w.sub n)).integrable_complexDensity
  rw [(u (w.sub n)).integral_complexDensity] at h
  linarith

/-- Exhausting the source energy bound by this actual component forces
the energy of the entire complementary source to vanish. -/
theorem complement_mass_tendsto_zero
    (w : PhysicalFirstBubbleWitness u e upper z₀ A)
    (hFull : ∀ n, (u (w.sub n)).energy ≤ w.component.area form) :
    Tendsto (fun n ↦ ∫ z in (w.diagonalFootprint n)ᶜ,
      (u (w.sub n)).complexDensity z) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun n ↦ w.component.area form -
      ∫ z in w.diagonalFootprint n, (u (w.sub n)).complexDensity z) atTop (𝓝 0) := by
    simpa [diagonalFootprint] using
      (tendsto_const_nhds (x := w.component.area form)).sub w.full_mass
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
  · intro n
    exact integral_nonneg (u (w.sub n)).complexDensity_nonneg
  · intro n
    dsimp only
    rw [w.diagonalFootprint_complement_mass n]
    exact sub_le_sub_right (hFull n) _

/-- Every varying region disjoint from the same full-area footprint has
vanishing original strip energy. Its shape and size are unrestricted. -/
theorem mass_tendsto_zero_of_eventually_disjoint
    (w : PhysicalFirstBubbleWitness u e upper z₀ A)
    (hFull : ∀ n, (u (w.sub n)).energy ≤ w.component.area form)
    (S : ℕ → Set ℂ)
    (hDisjoint : ∀ᶠ n in atTop, Disjoint (S n) (w.diagonalFootprint n)) :
    Tendsto (fun n ↦ ∫ z in S n, (u (w.sub n)).complexDensity z) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n ↦
    integral_nonneg (u (w.sub n)).complexDensity_nonneg) _ (w.complement_mass_tendsto_zero hFull)
  filter_upwards [hDisjoint] with n hn
  exact setIntegral_mono_set (u (w.sub n)).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u (w.sub n)).complexDensity_nonneg)
    (Eventually.of_forall (disjoint_left.1 hn))

/-- The critical component accounts for all source energy near its
concentration point, including energy in both distant strip tails. -/
theorem mass_outside_ball_tendsto_zero
    (w : PhysicalFirstBubbleWitness u e upper z₀ A)
    (hFull : ∀ n, (u (w.sub n)).energy ≤ w.component.area form)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ ∫ z in (ball z₀ r)ᶜ, (u (w.sub n)).complexDensity z)
      atTop (𝓝 0) := by
  apply w.mass_tendsto_zero_of_eventually_disjoint hFull (fun _ ↦ (ball z₀ r)ᶜ)
  exact (w.diagonalFootprint_eventually_subset_ball hr).mono fun n hn ↦
    disjoint_left.2 fun z hz hz' ↦ hz (hn hz')

end PhysicalFirstBubbleWitness

end JainFirst.StripCompactness
