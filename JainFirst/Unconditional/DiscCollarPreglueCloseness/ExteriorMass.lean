module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.AnnularArea
import all JainFirst.StripBubble3Boundary

/-! Actual exterior mass of the recorded microscopic disc footprint.
Only the supplied convergence and the exact native total are used. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

local notation "HP" => boundaryHalfPlane

theorem smallOriginalMass_outside_discFootprint
    (u : ℕ → Strip D input output) (upper : Bool) (s : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    {Q : ℝ} (hTotal : Tendsto (fun n ↦ (u n).energy) atTop (𝓝 Q))
    (mass : ℕ → ℝ) (hExhaust : Tendsto mass atTop (𝓝 Q))
    (hMass : ∀ k : ℕ, Tendsto (fun n ↦ ∫ z in boundaryAffine upper s (ε n) ''
      (HP ∩ closedBall (0 : ℂ) ((k : ℝ) + 1)), (u n).complexDensity z)
      atTop (𝓝 (mass k))) :
    ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ S : Set ℂ,
      S ⊆ (closedBall (boundaryAffine upper s 1 0) (ε n * R))ᶜ →
      (∫ z in S, (u n).complexDensity z) < η := by
  intro η hη
  have hDif : Tendsto (fun k ↦ Q - mass k) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds.sub hExhaust :
      Tendsto (fun k ↦ Q - mass k) atTop (𝓝 (Q - Q)))
  obtain ⟨k,hk⟩ := (hDif.eventually_lt_const hη).exists
  let R : ℝ := (k : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let C (n : ℕ) := boundaryAffine upper s (ε n) '' (HP ∩ closedBall (0 : ℂ) R)
  have hc : ∀ n, IsCompact (C n) := by
    intro n
    have hCp : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
    apply ((isCompact_closedBall (0 : ℂ) R).inter_left hCp).image
    cases upper
    · change Continuous (fun z : ℂ ↦ (s : ℂ) + ((ε n : ℝ) : ℂ) * z)
      fun_prop
    · change Continuous (fun z : ℂ ↦ (s : ℂ) + Complex.I - ((ε n : ℝ) : ℂ) * z)
      fun_prop
  have hIn (n : ℕ) : C n ⊆ closedBall (boundaryAffine upper s 1 0) (ε n * R) := by
    rintro z ⟨x,hx,rfl⟩
    rw [mem_closedBall,boundaryAffine_dist_same_node,abs_of_pos (hε n)]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx.2) (hε n).le
  refine ⟨R,hR,?_⟩
  filter_upwards [(hTotal.sub (hMass k)).eventually_lt_const hk] with n hn S hS
  have hCompl := integral_add_compl (hc n).measurableSet (u n).integrable_complexDensity
  rw [(u n).integral_complexDensity] at hCompl
  have hCmp := setIntegral_mono_set (u n).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u n).complexDensity_nonneg)
    (Eventually.of_forall (hS.trans (compl_subset_compl.2 (hIn n))))
  change (u n).energy - ∫ z in C n, (u n).complexDensity z < η at hn
  linarith only [hn,hCompl,hCmp]

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.smallOriginalMass_outside_discFootprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.smallOriginalMass_outside_discFootprint
