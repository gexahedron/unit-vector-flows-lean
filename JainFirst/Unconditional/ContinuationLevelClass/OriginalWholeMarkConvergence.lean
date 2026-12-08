module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Linarith

/-! Uncovered punctures whose entire prelimit neighborhoods enter the
filled mark require no class subtraction. With the existing uniform
convergence on the complement, the original maps already converge
uniformly locally through these points. -/

@[expose] public section

open Filter Metric Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false

theorem original_whole_mark_neighbourhoods_restore_unpunctured_locally_uniform
    {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {S F : Set X} (hF : IsClosed F) {f : X → M} {u : ℕ → X → M}
    (hf : ContinuousOn f S)
    (hAway : TendstoLocallyUniformlyOn u f atTop (S \ F))
    (hWhole : ∀ q ∈ S ∩ F, ∀ U ∈ 𝓝 (f q), ∃ V ∈ 𝓝[S] q,
      ∀ᶠ n in atTop, MapsTo (u n) V U) :
    TendstoLocallyUniformlyOn u f atTop S := by
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro η hη x hx
  by_cases hX : x ∈ F
  · let U := ball (f x) (η/2)
    have hU : U ∈ 𝓝 (f x) := ball_mem_nhds _ (half_pos hη)
    obtain ⟨V,hV,hImage⟩ := hWhole x ⟨hx,hX⟩ U hU
    have hCont : f ⁻¹' U ∈ 𝓝[S] x := (hf x hx).preimage_mem_nhdsWithin hU
    refine ⟨V ∩ f ⁻¹' U,inter_mem hV hCont,?_⟩
    filter_upwards [hImage] with n hn y hy
    have h₀ : dist (f y) (f x) < η/2 := mem_ball.1 hy.2
    have h₁ : dist (u n y) (f x) < η/2 := mem_ball.1 (hn hy.1)
    linarith [dist_triangle (f y) (f x) (u n y),dist_comm (f x) (u n y)]
  · obtain ⟨V,hV,hImage⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hAway η hη x ⟨hx,hX⟩
    have hG : Fᶜ ∈ 𝓝[S] x := nhdsWithin_le_nhds (hF.isOpen_compl.mem_nhds hX)
    rw [Set.sdiff_eq,nhdsWithin_inter_of_mem' hG] at hV
    exact ⟨V,hV,hImage⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_whole_mark_neighbourhoods_restore_unpunctured_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_whole_mark_neighbourhoods_restore_unpunctured_locally_uniform
