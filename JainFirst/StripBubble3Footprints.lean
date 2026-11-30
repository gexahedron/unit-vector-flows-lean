module

public import JainFirst.StripBubble2Footprints
public import JainFirst.StripBubble2Separation
import all JainFirst.StripBubble2Footprints
import all Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Expanding windows with shrinking footprints and full limiting mass

Local mass convergence and integrability of a limiting bubble density give
expanding windows on one subsequence. Their original-source radii tend to zero
while their native masses converge to the entire limiting mass.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

/-- A diagonal subsequence retains the full iterated mass limit while making
the original-source radii tend to zero. No convergence of total energies is used. -/
theorem exists_shrinking_mass_diagonal {f : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    {A : ℝ} (hf : ∀ m, Tendsto (fun n ↦ f n m) atTop (𝓝 (a m)))
    (ha : Tendsto a atTop (𝓝 A)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun m ↦ f (σ m) m) atTop (𝓝 A) ∧
      Tendsto (fun m ↦ |ε (σ m)| * ((m : ℝ) + 1)) atTop (𝓝 0) := by
  have hchoose (m : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
      |f n m - a m| < 1 / ((m : ℝ) + 1) ∧
        |ε n| * ((m : ℝ) + 1) < 1 / ((m : ℝ) + 1) := by
    have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have h₁ := (hf m).eventually (Metric.ball_mem_nhds (a m) hpos)
    have hsmall : Tendsto (fun n ↦ |ε n| * ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using hε.abs.mul_const ((m : ℝ) + 1)
    have h₂ := hsmall.eventually (gt_mem_nhds hpos)
    exact eventually_atTop.1 ((h₁.and h₂).mono fun n hn ↦ by
      simpa only [mem_ball, Real.dist_eq] using hn)
  choose N hN using hchoose
  let σ : ℕ → ℕ := Nat.rec (N 0) (fun m prev ↦ max (N (m + 1)) (prev + 1))
  have hσN (m : ℕ) : N m ≤ σ m := by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_left _ _
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun m ↦
    (Nat.lt_succ_self (σ m)).trans_le (le_max_right _ _)
  have herr : Tendsto (fun m ↦ f (σ m) m - a m) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun m ↦ by
      simpa only [Real.norm_eq_abs] using (hN m (σ m) (hσN m)).1.le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨σ, hσ, ?_, ?_⟩
  · simpa only [sub_add_cancel, zero_add] using herr.add ha
  · exact squeeze_zero (fun _ ↦ mul_nonneg (abs_nonneg _) (by positivity))
      (fun m ↦ (hN m (σ m) (hσN m)).2.le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- The integral of an integrable plane density is exhausted by growing closed balls. -/
theorem tendsto_integral_closedBall_nat {a : ℂ → ℝ} (ha : Integrable a) :
    Tendsto (fun m : ℕ ↦ ∫ z in closedBall 0 ((m : ℝ) + 1), a z) atTop
      (𝓝 (∫ z, a z)) := by
  have hUnion : (⋃ m : ℕ, closedBall (0 : ℂ) ((m : ℝ) + 1)) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.2 ⟨m, mem_closedBall_zero_iff.2 (by linarith)⟩
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := a)
    (s := fun m : ℕ ↦ closedBall (0 : ℂ) ((m : ℝ) + 1))
    (fun m : ℕ ↦ measurableSet_closedBall)
    (fun m n hmn ↦ closedBall_subset_closedBall
      (add_le_add (Nat.cast_le.2 hmn) (le_refl (1 : ℝ))))
    ha.integrableOn
  simpa only [hUnion, setIntegral_univ] using h

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- Compact-window mass convergence supplies shrinking measurable native
footprints whose masses converge to the entire integrable limiting density.
The compact windows grow to the plane along the selected subsequence. -/
theorem exists_shrinking_affineFootprints_of_local_mass_limits
    (u : ℕ → Floer.Strip D input output) {c : ℕ → ℂ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℂ → ℝ} (ha : Integrable a)
    (hlocal : ∀ m : ℕ, Tendsto (fun n ↦ ∫ z in
      affineFootprint (c n) (ε n) (closedBall 0 ((m : ℝ) + 1)), (u n).complexDensity z)
      atTop (𝓝 (∫ z in closedBall 0 ((m : ℝ) + 1), a z))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun m ↦ |ε (σ m)| * ((m : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ ∫ z in
        affineFootprint (c (σ m)) (ε (σ m)) (closedBall 0 ((m : ℝ) + 1)),
          (u (σ m)).complexDensity z) atTop (𝓝 (∫ z, a z)) ∧
      ∀ m, IsCompact (affineFootprint (c (σ m)) (ε (σ m))
        (closedBall 0 ((m : ℝ) + 1))) := by
  obtain ⟨σ, hσ, hm, hr⟩ := exists_shrinking_mass_diagonal hlocal
    (tendsto_integral_closedBall_nat ha) hε
  exact ⟨σ, hσ, hr, hm, fun m ↦
    isCompact_affineFootprint (isCompact_closedBall _ _) (c (σ m)) (ε (σ m))⟩

/-- The lower-limit native residual energy is realized by an actual subsequence
of residual masses. The sequence of total strip energies need not converge. -/
theorem exists_subseq_tendsto_residualEnergy
    (u : ℕ → Floer.Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (S : ℕ → Set ℂ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto
      (fun n ↦ ∫ z in S (σ n), (u (σ n)).complexDensity z)
        atTop (𝓝 (residualEnergy u S)) := by
  have hlow : IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ ∫ z in S n, (u n).complexDensity z) :=
    isBoundedUnder_of ⟨0, fun n ↦
      setIntegral_nonneg_of_ae (Eventually.of_forall (u n).complexDensity_nonneg)⟩
  have hupp : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ ∫ z in S n, (u n).complexDensity z) :=
    isBoundedUnder_of ⟨A, fun n ↦ (footprint_energy_le (u n) (S n)).trans (hA n)⟩
  obtain ⟨τ, hτlim, hτtop⟩ := exists_seq_tendsto_liminf hupp.isCoboundedUnder_ge hlow
  obtain ⟨ψ, hψ, hτψ⟩ := strictMono_subseq_of_tendsto_atTop hτtop
  exact ⟨τ ∘ ψ, hτψ, hτlim.comp hψ.tendsto_atTop⟩

/-- A zero-residual state has a subsequence with uniformly vanishing energy on
every remaining source subset. In particular no positive concentration cost
can persist at any residual point on that subsequence. -/
theorem exists_subseq_uniformly_vanishing_of_residualEnergy_eq_zero
    (u : ℕ → Floer.Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (S : ℕ → Set ℂ) (hzero : residualEnergy u S = 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ Q : Set ℂ, Q ⊆ S (σ n) → ∫ z in Q, (u (σ n)).complexDensity z < δ := by
  obtain ⟨σ, hσ, hmass⟩ := exists_subseq_tendsto_residualEnergy u hA S
  rw [hzero] at hmass
  refine ⟨σ, hσ, fun δ hδ ↦ ?_⟩
  filter_upwards [hmass.eventually (gt_mem_nhds hδ)] with n hn Q hQS
  refine lt_of_le_of_lt ?_ hn
  exact setIntegral_mono_set (u (σ n)).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u (σ n)).complexDensity_nonneg) (Eventually.of_forall hQS)

end JainFirst.StripCompactness
