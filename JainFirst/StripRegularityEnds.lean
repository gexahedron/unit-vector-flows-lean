module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform chord ends and compact coordinate images

Uniform end convergence follows from an explicit decaying bound, and transports
through an inverse chart on a compact coordinate set. Continuous, time-dependent
end chords are allowed. Uniform limits on a compact time interval also bound the
entire coordinate strip image, which supplies the spatial compact set used by the
Banach parameter cutoff construction. No time-independence of `J` is assumed.
The geometric exponential estimate itself is an explicit input.
-/

public noncomputable section

open Filter Metric Set Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {ι T V : Type*} [NormedAddCommGroup V]

/-- A uniform norm bound tending to zero proves uniform convergence to the end chord. -/
theorem tendstoUniformlyOn_of_eventually_norm_sub_le {l : Filter ι}
    {u : ι → T → V} {x : T → V} {A : Set T} {b : ι → ℝ}
    (hb : Tendsto b l (𝓝 0))
    (hu : ∀ᶠ i in l, ∀ t ∈ A, ‖u i t - x t‖ ≤ b i) :
    TendstoUniformlyOn u x l A := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [hu, hb.eventually (gt_mem_nhds hε)] with i hi hb
  intro t ht
  rw [dist_comm, dist_eq_norm]
  exact (hi t ht).trans_lt hb

/-- A positive exponential bound at the positive end gives uniform chord convergence. -/
theorem tendstoUniformlyOn_atTop_of_exp_bound {u : ℝ → T → V} {x : T → V}
    {A : Set T} {C δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ A, ‖u s t - x t‖ ≤ C * Real.exp (-δ * s)) :
    TendstoUniformlyOn u x atTop A := by
  apply tendstoUniformlyOn_of_eventually_norm_sub_le _ hu
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hδ)
  simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using h.const_mul C

/-- A positive exponential bound at the negative end gives uniform chord convergence. -/
theorem tendstoUniformlyOn_atBot_of_exp_bound {u : ℝ → T → V} {x : T → V}
    {A : Set T} {C δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ᶠ s in atBot, ∀ t ∈ A, ‖u s t - x t‖ ≤ C * Real.exp (δ * s)) :
    TendstoUniformlyOn u x atBot A := by
  apply tendstoUniformlyOn_of_eventually_norm_sub_le _ hu
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)
  simpa only [Function.comp_def, id_eq, mul_zero] using h.const_mul C

/-- A uniform coordinate end limit transports through an inverse chart on a compact
coordinate neighbourhood. This applies to nonconstant time-dependent chord limits. -/
theorem tendstoUniformlyOn_inverseChart {M : Type*} [UniformSpace M]
    (ψ : OpenPartialHomeomorph M V) {l : Filter ι} {u : ι → T → V} {x : T → V}
    {A : Set T} {K : Set V} (hK : IsCompact K) (hKt : K ⊆ ψ.target)
    (huK : ∀ᶠ i in l, ∀ t ∈ A, u i t ∈ K) (hxK : ∀ t ∈ A, x t ∈ K)
    (hu : TendstoUniformlyOn u x l A) :
    TendstoUniformlyOn (fun i t ↦ ψ.symm (u i t)) (fun t ↦ ψ.symm (x t)) l A :=
  UniformContinuousOn.comp_tendstoUniformlyOn_eventually huK hxK
    (hK.uniformContinuousOn_of_continuous (ψ.continuousOn_symm.mono hKt)) hu

/-- A coordinate strip continuous on a compact time band, with continuous uniform
chord limits at both ends, has its whole band image in a compact spatial set. -/
theorem exists_compact_stripImage [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {u : ℝ × ℝ → V} {xm xp : ℝ → V} {A : Set ℝ} (hA : IsCompact A)
    (hu : ContinuousOn u (univ ×ˢ A)) (hxm : ContinuousOn xm A) (hxp : ContinuousOn xp A)
    (hm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot A)
    (hp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop A) :
    ∃ C : Set V, IsCompact C ∧ ∀ z ∈ univ ×ˢ A, u z ∈ C := by
  obtain ⟨m, hm⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hm 1 zero_lt_one)
  obtain ⟨p, hp⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hp 1 zero_lt_one)
  obtain ⟨Cm, hCm⟩ := hA.exists_bound_of_continuousOn hxm
  obtain ⟨Cp, hCp⟩ := hA.exists_bound_of_continuousOn hxp
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := m) (b := p)).prod hA
    |>.exists_bound_of_continuousOn (hu.mono (prod_mono (subset_univ _) Subset.rfl))
  let B := max C₀ (max (Cm + 1) (Cp + 1))
  refine ⟨closedBall 0 B, isCompact_closedBall _ _, fun z hz ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right]
  by_cases hzm : z.1 ≤ m
  · have hdist : ‖u z - xm z.2‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact hm z.1 hzm z.2 hz.2
    exact ((norm_le_norm_sub_add (u z) (xm z.2)).trans (by linarith [hCm z.2 hz.2]))
      |>.trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases hzp : p ≤ z.1
  · have hdist : ‖u z - xp z.2‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact hp z.1 hzp z.2 hz.2
    exact ((norm_le_norm_sub_add (u z) (xp z.2)).trans (by linarith [hCp z.2 hz.2]))
      |>.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact (hC₀ z ⟨⟨(not_le.1 hzm).le, (not_le.1 hzp).le⟩, hz.2⟩).trans (le_max_left _ _)

end JainFirst.UREG
