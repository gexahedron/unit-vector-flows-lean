module

public import JainFirst.StripCompactnessHamiltonianEnergy
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
# A strip-energy gap from discrete relative periods

A positive real affine lattice has a least positive element. If there are finitely
many chords and the energy differences of strips with the same endpoints lie in
one positive cyclic period group, positivity of nonstationary strip energy gives
a single positive gap for all of them. No energy-index identity is asserted.

The discrete-period comparison is explicit. Deriving it from the labelled geometric
classes and the common monotonicity constant remains a topological assembly input.
-/

public noncomputable section

open Filter Metric Set
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

/-- Every affine lattice of positive spacing has a uniform positive lower bound
on its positive elements, including when the offset is not itself positive. -/
theorem exists_pos_affine_lattice_gap (a : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ δ > 0, ∀ k : ℤ, 0 < a + q * k → δ ≤ a + q * k := by
  let m : ℤ := ⌊-a / q⌋ + 1
  have hm : -a / q < (m : ℝ) := by
    simpa only [m, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (-a / q)
  have hδ : 0 < a + q * m := by
    have h := (div_lt_iff₀ hq).1 hm
    nlinarith
  refine ⟨a + q * m, hδ, fun k hk ↦ ?_⟩
  have hk' : -a / q < (k : ℝ) := (div_lt_iff₀ hq).2 (by nlinarith)
  have hmk : m ≤ k := by
    dsimp [m]
    exact Int.add_one_le_iff.2 (Int.floor_lt.2 hk')
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hmk) hq.le)

private theorem exists_pos_uniform_lower_bound {ι : Type*} [Finite ι]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) : ∃ δ > 0, ∀ i, δ ≤ d i := by
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, ∀ i, x < d i :=
    eventually_all.2 fun i ↦ gt_mem_nhds (hd i)
  obtain ⟨r, hr, hrall⟩ := Metric.mem_nhds_iff.1 hnear
  refine ⟨r / 2, half_pos hr, fun i ↦ (hrall ?_ i).le⟩
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

end JainFirst.StripCompactness

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {form : TauCeti.SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}

/-- Finite chord sets and discrete same-endpoint energy periods give a uniform
gap for every nonstationary Hamiltonian strip. The target structure may depend on
time. The period hypothesis is a precise open class-area comparison, not a
regularity or strip-compactness assumption. -/
theorem exists_uniform_strip_energy_gap_of_discrete_periods
    {C : Type*} [Finite C] (chord : C → HamiltonianChord D L₀ L₁)
    {q : ℝ} (hq : 0 < q)
    (hperiod : ∀ i j, ∀ u v : Strip D (chord i) (chord j),
      ∃ k : ℤ, u.energy - v.energy = q * k) :
    ∃ δ > 0, ∀ i j, ∀ u : Strip D (chord i) (chord j),
      u.Nonstationary → δ ≤ u.energy := by
  classical
  have hpair (p : C × C) : ∃ δ > 0,
      ∀ u : Strip D (chord p.1) (chord p.2), u.Nonstationary → δ ≤ u.energy := by
    by_cases h : Nonempty (Strip D (chord p.1) (chord p.2))
    · let v := Classical.choice h
      obtain ⟨δ, hδ, hgap⟩ := StripCompactness.exists_pos_affine_lattice_gap v.energy hq
      refine ⟨δ, hδ, fun u hu ↦ ?_⟩
      obtain ⟨k, hk⟩ := hperiod p.1 p.2 u v
      have henergy : u.energy = v.energy + q * k := by linarith
      rw [henergy]
      apply hgap k
      rw [← henergy]
      exact u.energy_pos_of_nonstationary_hamiltonian hu
    · exact ⟨1, one_pos, fun u _ ↦ (h ⟨u⟩).elim⟩
  choose d hd hgap using hpair
  obtain ⟨δ, hδ, hδd⟩ := StripCompactness.exists_pos_uniform_lower_bound d hd
  exact ⟨δ, hδ, fun i j u hu ↦ (hδd (i, j)).trans (hgap (i, j) u hu)⟩

end JainFirst.Floer
