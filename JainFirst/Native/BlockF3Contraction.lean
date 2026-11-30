module

public import JainFirst.Native.BlockF2CommonDecay
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import all Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Relative contractions in transverse corner charts

A sufficiently small chart ball contracts radially to the corner while
preserving both actual boundary labels. The construction uses only their
simultaneous linearization, not any classification of strips. Disjointness of
the two linear boundary planes makes the corner the unique intersection in
this neighbourhood.
-/

public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {V M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace M] [T2Space M]

set_option linter.unusedSectionVars false in
/-- A compact radial chart ball has a continuous relative contraction preserving
both actual boundary labels. It can be chosen inside any prescribed corner neighbourhood. -/
theorem exists_relative_chartContraction (ψ : OpenPartialHomeomorph M V)
    {c : M} (hc : c ∈ ψ.source) (hzero : ψ c = 0)
    {L₀ L₁ : Set M} {F₀ F₁ : Submodule ℝ V}
    (h₀ : ψ.IsImage L₀ F₀) (h₁ : ψ.IsImage L₁ F₁) (hF : Disjoint F₀ F₁)
    {W : Set M} (hW : W ∈ 𝓝 c) :
    ∃ U : Set M, IsCompact U ∧ c ∈ interior U ∧ U ⊆ W ∧ U ⊆ ψ.source ∧
      (∀ x ∈ U, x ∈ L₀ → x ∈ L₁ → x = c) ∧
      ∃ R : C(unitInterval × U, M),
        (∀ x : U, R (0, x) = x.val) ∧ (∀ x : U, R (1, x) = c) ∧
        (∀ τ (x : U), x.val = c → R (τ, x) = c) ∧
        (∀ τ (x : U), x.val ∈ L₀ → R (τ, x) ∈ L₀) ∧
        (∀ τ (x : U), x.val ∈ L₁ → R (τ, x) ∈ L₁) ∧
        ∀ τ x, R (τ, x) ∈ U := by
  have h0 : (0 : V) ∈ ψ.target := hzero ▸ ψ.map_source hc
  have hinvc : ContinuousAt ψ.symm 0 := ψ.symm.continuousAt h0
  have hinv0 : ψ.symm 0 = c := by rw [← hzero, ψ.left_inv hc]
  have hN : ψ.target ∩ ψ.symm ⁻¹' W ∈ 𝓝 (0 : V) := by
    apply inter_mem (ψ.open_target.mem_nhds h0)
    exact hinvc.preimage_mem_nhds (hinv0 ▸ hW)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hclosed : closedBall (0 : V) r ⊆ ψ.target ∩ ψ.symm ⁻¹' W :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  let U : Set M := ψ.symm '' closedBall (0 : V) r
  have hUψ : U ⊆ ψ.source := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ψ.symm.map_source (hclosed hy).1
  have hcoord (x : U) : ψ x.val ∈ closedBall (0 : V) r := by
    obtain ⟨y, hy, hxy⟩ := x.property
    rw [← hxy, ψ.right_inv (hclosed hy).1]
    exact hy
  have hscale (τ : unitInterval) (x : U) :
      (1 - (τ : ℝ)) • ψ x.val ∈ closedBall (0 : V) r := by
    have hτ : |1 - (τ : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 τ.property.2)]
      linarith [τ.property.1]
    rw [mem_closedBall_zero_iff]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ).trans (mem_closedBall_zero_iff.1 (hcoord x))
  have hcoordc : Continuous (fun x : U ↦ ψ x.val) :=
    ψ.continuousOn.comp_continuous continuous_subtype_val (fun x ↦ hUψ x.property)
  let R : C(unitInterval × U, M) :=
    ⟨fun p ↦ ψ.symm ((1 - (p.1 : ℝ)) • ψ p.2.val),
      ψ.symm.continuousOn.comp_continuous
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (hcoordc.comp continuous_snd))
        (fun p ↦ (hclosed (hscale p.1 p.2)).1)⟩
  have hUcompact : IsCompact U :=
    (isCompact_closedBall (0 : V) r).image_of_continuousOn
      (ψ.symm.continuousOn.mono (fun _ hy ↦ (hclosed hy).1))
  have hcU : U ∈ 𝓝 c := by
    have hpre : ψ ⁻¹' ball (0 : V) r ∈ 𝓝 c :=
      ψ.continuousAt hc |>.preimage_mem_nhds
        (hzero ▸ ball_mem_nhds (0 : V) hr)
    apply mem_of_superset (inter_mem (ψ.open_source.mem_nhds hc) hpre)
    intro x hx
    exact ⟨ψ x, ball_subset_closedBall hx.2, ψ.left_inv hx.1⟩
  refine ⟨U, hUcompact, mem_interior_iff_mem_nhds.2 hcU, ?_, hUψ, ?_, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    exact (hclosed hy).2
  · intro x hx hx₀ hx₁
    have hcx : ψ x = 0 := (Submodule.disjoint_def.1 hF)
      (ψ x) ((h₀.apply_mem_iff (hUψ hx)).2 hx₀)
        ((h₁.apply_mem_iff (hUψ hx)).2 hx₁)
    exact ψ.injOn (hUψ hx) hc (hcx.trans hzero.symm)
  · intro x
    change ψ.symm ((1 - (0 : ℝ)) • ψ x.val) = x.val
    simpa using ψ.left_inv (hUψ x.property)
  · intro x
    change ψ.symm ((1 - (1 : ℝ)) • ψ x.val) = c
    simpa using hinv0
  · intro τ x hxc
    change ψ.symm ((1 - (τ : ℝ)) • ψ x.val) = c
    rw [hxc, hzero, smul_zero, hinv0]
  · intro τ x hx
    apply (h₀.symm_apply_mem_iff (hclosed (hscale τ x)).1).2
    exact F₀.smul_mem _ ((h₀.apply_mem_iff (hUψ x.property)).2 hx)
  · intro τ x hx
    apply (h₁.symm_apply_mem_iff (hclosed (hscale τ x)).1).2
    exact F₁.smul_mem _ ((h₁.apply_mem_iff (hUψ x.property)).2 hx)
  · intro τ x
    exact ⟨_, hscale τ x, rfl⟩

end JainFirst.Native.Slice.Block.F3
