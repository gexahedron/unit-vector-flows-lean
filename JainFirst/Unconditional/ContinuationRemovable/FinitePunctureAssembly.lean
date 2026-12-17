module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! A finite genuine concentration set can be filled from disjoint local
germs without changing the map away from those points. -/

@[expose] public noncomputable section

open Filter Function Manifold Set Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable

set_option autoImplicit false

variable {E H X F H' Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [T1Space X] [ChartedSpace H X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- Every retained puncture is replaced by the value of its own certified
germ. The global map agrees near each puncture, within the original source,
with the exact local filling, not just with its point value. -/
theorem exists_fill_finite_punctures
    {S Z : Set X} (hZ : Z.Finite) {u : X → Y}
    (hu : ContMDiffOn I J ∞ u (S \ Z)) (Q : X → (X → Y) → Prop)
    (hLocal : ∀ p : Z, ∃ (U : Set X) (w : X → Y),
      IsOpen U ∧ p.1 ∈ U ∧ ContMDiffOn I J ∞ w (S ∩ U) ∧
      EqOn w u ((S ∩ U) \ {p.1}) ∧ Q p.1 w) :
    ∃ (w : X → Y) (fill : Z → X → Y),
      EqOn w u (S \ Z) ∧ ContMDiffOn I J ∞ w S ∧
      ∀ p : Z, ∃ U : Set X, IsOpen U ∧ p.1 ∈ U ∧
        ContMDiffOn I J ∞ (fill p) (S ∩ U) ∧
        EqOn (fill p) u ((S ∩ U) \ {p.1}) ∧
        Q p.1 (fill p) ∧ w =ᶠ[𝓝[S] p.1] fill p := by
  classical
  choose U fill hU hpU hsmooth heq hq using hLocal
  let w (x : X) := if hx : x ∈ Z then fill ⟨x,hx⟩ x else u x
  have hoff : EqOn w u (S \ Z) := fun x hx ↦ dite_eq_right hx.2
  have hagree (p : Z) :
      EqOn w (fill p) (S ∩ (U p \ (Z \ {p.1}))) := by
    intro x hx
    by_cases h : x ∈ Z
    · have hxp : x = p.1 := by
        by_contra he
        exact hx.2.2 ⟨h,by simpa using he⟩
      subst x
      exact dite_eq_left p.2
    · rw [show w x = u x from dite_eq_right h]
      symm
      exact heq p ⟨⟨hx.1,hx.2.1⟩,fun hx' ↦ h ((mem_singleton_iff.1 hx').symm ▸ p.2)⟩
  have hopen (p : Z) : IsOpen (U p \ (Z \ {p.1})) :=
    (hU p).sdiff (hZ.subset sdiff_subset).isClosed
  have hmem (p : Z) : p.1 ∈ U p \ (Z \ {p.1}) :=
    ⟨hpU p,fun h ↦ h.2 (mem_singleton _)⟩
  have hevent (p : Z) : w =ᶠ[𝓝[S] p.1] fill p :=
    Filter.eventually_iff_exists_mem.2
      ⟨S ∩ (U p \ (Z \ {p.1})), inter_mem_nhdsWithin S ((hopen p).mem_nhds (hmem p)), hagree p⟩
  refine ⟨w,fill,hoff,?_ ,fun p ↦ ⟨U p,hU p,hpU p,hsmooth p,heq p,hq p,hevent p⟩⟩
  intro x hxS
  by_cases hx : x ∈ Z
  · let p : Z := ⟨x,hx⟩
    have hu' := hsmooth p x ⟨hxS,hpU p⟩
    have hnh : U p ∈ 𝓝 x := (hU p).mem_nhds (hpU p)
    have h' : ContMDiffWithinAt I J ∞ (fill p) S x := (contMDiffWithinAt_inter hnh).1 hu'
    exact h'.congr_of_eventuallyEq (hevent p) (dite_eq_left hx)
  · have hu' := hu x ⟨hxS,hx⟩
    have hnh : Zᶜ ∈ 𝓝 x := hZ.isClosed.isOpen_compl.mem_nhds hx
    have h' : ContMDiffWithinAt I J ∞ u S x := (contMDiffWithinAt_inter hnh).1 hu'
    have hEq : w =ᶠ[𝓝[S] x] u :=
      Filter.eventually_iff_exists_mem.2 ⟨S \ Z, inter_mem_nhdsWithin S hnh, hoff⟩
    exact h'.congr_of_eventuallyEq hEq (dite_eq_right hx)

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.exists_fill_finite_punctures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.exists_fill_finite_punctures
