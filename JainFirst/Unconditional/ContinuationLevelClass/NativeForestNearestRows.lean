module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestConstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! To remove an uncovered internal puncture one must use the actual
nearest-chart hierarchy. The marked forest alone retains only the
forward attachment implication; the rows below preserve the geometric
nearest choices needed to certify actual coverage. -/

@[expose] public section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

private theorem original_relative_centre_via_smaller_chart
    {a b c : ℕ → ℂ} {r s : ℕ → ℝ} {z q : ℂ}
    (hr : ∀ᶠ n in atTop, r n ≠ 0) (hs : ∀ᶠ n in atTop, s n ≠ 0)
    (h₁ : Tendsto (fun n ↦ (a n-b n)/(r n:ℂ)) atTop (𝓝 z))
    (h₂ : Tendsto (fun n ↦ r n/s n) atTop (𝓝 0))
    (h₃ : Tendsto (fun n ↦ (b n-c n)/(s n:ℂ)) atTop (𝓝 q)) :
    Tendsto (fun n ↦ (a n-c n)/(s n:ℂ)) atTop (𝓝 q) := by
  have h₂' : Tendsto (fun n ↦ (r n:ℂ)/(s n:ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp h₂
    rw [Complex.ofReal_zero] at h
    exact h.congr fun n ↦ Complex.ofReal_div (r n) (s n)
  have h : Tendsto (fun n ↦ ((a n-b n)/(r n:ℂ))*((r n:ℂ)/(s n:ℂ)) +
      (b n-c n)/(s n:ℂ)) atTop (𝓝 q) := by
    simpa only [mul_zero,zero_add] using (h₁.mul h₂').add h₃
  refine h.congr' ?_
  filter_upwards [hr,hs] with n hn hn'
  have hnC : (r n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hn'C : (s n : ℂ) ≠ 0 := by exact_mod_cast hn'
  field_simp [hnC,hn'C]
  ring

variable {E H M ρ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ N} {roots : ρ → NativeBubbleRootDatum form}

/-- These are exactly the rows chosen inside the actual nearest-ancestor
construction, not an arbitrary topological property of a labelled tree. -/
structure NativeForestNearestRows (F : MatchedNativeBubbleForest P roots) : Prop where
  no_ancestor : ∀ i, F.parent i = none →
    ¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j
  nearest : ∀ i j z, F.parent i = some (j,z) → immediateNativeAncestor P i j

/-- Any geometrically represented internal puncture is the literal marked
attachment of at least one direct child. Ascending through a smaller
intermediate chart does not move the parent coordinate. -/
theorem NativeForestNearestRows.exists_direct_child_at_represented_puncture
    {F : MatchedNativeBubbleForest P roots} (h : NativeForestNearestRows F)
    (p : Fin N) {q : ℂ} (hq : q ∈ P.attachment p) (k : Fin N)
    (hAt : Tendsto (fun n ↦ (P.center k n-P.center p n)/(P.scale p n:ℂ)) atTop (𝓝 q))
    (hSmall : Tendsto (fun n ↦ P.scale k n/P.scale p n) atTop (𝓝 0)) :
    ∃ j, F.parent j = some (p,q) := by
  revert hAt hSmall
  induction k using F.parent_wellFounded.induction with
  | h k ih =>
    intro hAt hSmall
    have hAnc : NativeAffineParent P.center P.scale P.attachment k p := ⟨q,hq,hAt,hSmall⟩
    cases hp : F.parent k with
    | none => exact (h.no_ancestor k hp ⟨p,hAnc⟩).elim
    | some v =>
      obtain ⟨j,z⟩ := v
      have hSite := F.parent_site hp
      by_cases hj : j = p
      · subst j
        have hz : z = q := tendsto_nhds_unique hSite.2.2.2.1 hAt
        exact ⟨k,hz ▸ hp⟩
      · obtain ⟨q',_,hUp,hRatio⟩ := (h.nearest k j z hp).2 p hAnc (fun hpj : p = j ↦ hj hpj.symm)
        have hAt' := original_relative_centre_via_smaller_chart (P.scale_nonzero j)
          (P.scale_nonzero p) hSite.2.2.2.1 hRatio hUp
        have hh : q' = q := tendsto_nhds_unique hAt' hAt
        exact ih j ⟨z,hp⟩ (hh ▸ hUp) hRatio

/-- Absence of a recorded direct attachment is a genuine uncovered
coordinate only after retaining the nearest-source certificate. -/
theorem NativeForestNearestRows.no_chart_at_unrepresented_puncture
    {F : MatchedNativeBubbleForest P roots} (h : NativeForestNearestRows F)
    (p : Fin N) {q : ℂ} (hq : q ∈ P.attachment p)
    (hNone : ∀ j, F.parent j ≠ some (p,q)) (k : Fin N)
    (hAt : Tendsto (fun n ↦ (P.center k n-P.center p n)/(P.scale p n:ℂ)) atTop (𝓝 q))
    (hSmall : Tendsto (fun n ↦ P.scale k n/P.scale p n) atTop (𝓝 0)) : False := by
  obtain ⟨j,hj⟩ := h.exists_direct_child_at_represented_puncture p hq k hAt hSmall
  exact hNone j hj

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.exists_direct_child_at_represented_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.exists_direct_child_at_represented_puncture

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.no_chart_at_unrepresented_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.no_chart_at_unrepresented_puncture
