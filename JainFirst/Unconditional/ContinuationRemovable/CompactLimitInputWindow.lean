module

public import JainFirst.Unconditional.ContinuationRemovable.CylindricalLimitInputCore

/-! Compact localization of the unchanged real punctured strip.
At either original edge, the branch used for removal is a true fixed
boundary trace, not a perturbation of a different line or support. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

/-- A finite family of true real punctures is isolated on a positive
compact Cartesian source window, with radius at most one. -/
theorem native_puncture_isolating_ball (Z : Finset R2) (p : R2) :
    ∃ r > 0, r ≤ 1 ∧ ball p r ∩ (Z : Set R2) ⊆ {p} := by
  let V := ((Z : Set R2) \ {p})ᶜ
  have hV : IsOpen V := (Z.finite_toSet.sdiff (t := {p})).isClosed.isOpen_compl
  have hpV : p ∈ V := by simp [V]
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.1 hV p hpV
  refine ⟨min r 1,lt_min hr zero_lt_one,min_le_right _ _,?_⟩
  intro q hq
  by_contra hNot
  exact hB (ball_subset_ball (min_le_left _ _) hq.1) ⟨hq.2,hNot⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

/-- The exact local analytical inputs for the verified fixed-boundary
removal theorem, taken on the original selected map and its literal
trace. Only the finite set of other already selected punctures limits
the source radius. -/
structure FixedNativeBoundaryPunctureWindow
    (D : ContinuationData form) (lo hi K : Set M) (Z : Finset R2) (v : R2 → M)
    (upper : Bool) (p : R2) (r : ℝ) : Prop where
  radius_pos : 0 < r
  radius_le_one : r ≤ 1
  compact_source : IsCompact (closedBall p r)
  isolates : ball p r ∩ (Z : Set R2) ⊆ {p}
  smooth_off : ContMDiffOn IR I ∞ v ((closedStrip ∩ ball p r) \ {p})
  equation_inside : ∀ q ∈ openStrip ∩ ball p r, LocalContinuationEquation D v q
  energy_inside : IntegrableOn (localContinuationDensity D v) (closedStrip ∩ ball p r)
  confined_off : MapsTo v ((closedStrip ∩ ball p r) \ {p}) K
  true_trace_off : ∀ q ∈ ball p r \ {p}, q.2 = p.2 → v q ∈ if upper then hi else lo

/-- Either original boundary line supplies the corresponding original
fixed brane trace on the same isolated compact source window. -/
theorem NativePunctureRemovalInput.exists_fixed_boundary_window
    {lo hi K : Set M} {Z : Finset R2} {v : R2 → M}
    (h : NativePunctureRemovalInput D (fun _ ↦ lo) (fun _ ↦ hi) K Z v)
    (upper : Bool) {p : R2} (hp : p.2 = if upper then 1 else 0) :
    ∃ r : ℝ, FixedNativeBoundaryPunctureWindow D lo hi K Z v upper p r := by
  obtain ⟨r,hr,hr1,hIso⟩ := native_puncture_isolating_ball Z p
  have hNo (q : R2) (hb : q ∈ ball p r) (hne : q ∉ ({p} : Set R2)) :
      q ∉ (Z : Set R2) := fun hz ↦ hne (hIso ⟨hb,hz⟩)
  have hSub : (closedStrip ∩ ball p r) \ {p} ⊆ closedStrip \ (Z : Set R2) :=
    fun q hq ↦ ⟨hq.1.1,hNo q hq.1.2 hq.2⟩
  refine ⟨r,hr,hr1,isCompact_closedBall _ _,hIso,h.smooth_off.mono hSub,
    ?_,h.finite_energy.mono_set inter_subset_left,fun q hq ↦ h.confined_off (hSub hq),?_⟩
  · intro q hq
    refine h.equation_off q ⟨hq.1,hNo q hq.2 ?_⟩
    intro he
    have hqp : q.2 = p.2 := congrArg Prod.snd (mem_singleton_iff.1 he)
    cases upper with
    | false =>
      change p.2 = 0 at hp
      exact hq.1.1.ne' (hqp.trans hp)
    | true =>
      change p.2 = 1 at hp
      exact hq.1.2.ne (hqp.trans hp)
  · intro q hq hqp
    have hZq := hNo q hq.1 hq.2
    cases upper with
    | false =>
      change p.2 = 0 at hp
      have hq0 : q = (q.1,0) := Prod.ext rfl (hqp.trans hp)
      exact hq0.symm ▸ h.lower_trace_off q.1 (hq0 ▸ hZq)
    | true =>
      change p.2 = 1 at hp
      have hq1 : q = (q.1,1) := Prod.ext rfl (hqp.trans hp)
      exact hq1.symm ▸ h.upper_trace_off q.1 (hq1 ▸ hZq)

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.native_puncture_isolating_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.native_puncture_isolating_ball

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.NativePunctureRemovalInput.exists_fixed_boundary_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.NativePunctureRemovalInput.exists_fixed_boundary_window
