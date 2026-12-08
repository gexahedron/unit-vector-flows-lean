module

public import JainFirst.Unconditional.ContinuationBubbles.TreeFootprintBudget
public import Mathlib.Data.Fintype.Card

/-! A genuine attaching edge always has vanishing child-to-parent scale.
Consequently the geometric native incidence has no cycles, including
after insertion of an intermediate parent or common subsequence. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

variable {ι : Type*}

/-- The original signed scale of the child is negligible compared to
the parent's signed scale. Sign does not affect this asymptotic order. -/
def NativeScaleBelow (r : ι → ℕ → ℝ) (child parent : ι) : Prop :=
  Tendsto (fun n ↦ r child n / r parent n) atTop (𝓝 0)

theorem nativeScaleBelow_trans {r : ι → ℕ → ℝ}
    (hnz : ∀ i, ∀ᶠ n in atTop, r i n ≠ 0) :
    ∀ ⦃i j k⦄, NativeScaleBelow r i j → NativeScaleBelow r j k → NativeScaleBelow r i k := by
  intro i j k hij hjk
  unfold NativeScaleBelow at hij hjk ⊢
  have hmul := hij.mul hjk
  rw [zero_mul] at hmul
  apply hmul.congr'
  filter_upwards [hnz j,hnz k] with n hj hk
  field_simp

theorem nativeScaleBelow_irrefl {r : ι → ℕ → ℝ}
    (hnz : ∀ i, ∀ᶠ n in atTop, r i n ≠ 0) : ∀ i, ¬ NativeScaleBelow r i i := by
  intro i hi
  unfold NativeScaleBelow at hi
  have hone : (fun n ↦ r i n / r i n) =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
    (hnz i).mono fun _ h ↦ div_self h
  have he := hi.congr' hone
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds he)

theorem nativeScaleBelow_wellFounded [Finite ι] {r : ι → ℕ → ℝ}
    (hnz : ∀ i, ∀ᶠ n in atTop, r i n ≠ 0) : WellFounded (NativeScaleBelow r) := by
  let _ : IsTrans ι (NativeScaleBelow r) := ⟨fun _ _ _ h₁ h₂ ↦ nativeScaleBelow_trans hnz h₁ h₂⟩
  let _ : Std.Irrefl (NativeScaleBelow r) := ⟨nativeScaleBelow_irrefl hnz⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem NativeScaleBelow.refine {r : ι → ℕ → ℝ} {i j : ι}
    (h : NativeScaleBelow r i j) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    NativeScaleBelow (fun i ↦ r i ∘ σ) i j :=
  h.comp hσ.tendsto_atTop

/-- The native tree edge includes the literal asymptotic source point.
Area, target value matching and class data are deliberately not hidden
in this geometric relation. -/
def NativeAffineParent (c : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (Z : ι → Finset ℂ)
    (child parent : ι) : Prop :=
  ∃ z ∈ Z parent, Tendsto (fun n ↦ (c child n - c parent n) / (r parent n : ℂ))
    atTop (𝓝 z) ∧ NativeScaleBelow r child parent

theorem nativeAffineParent_wellFounded [Finite ι] {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ}
    {Z : ι → Finset ℂ} (hnz : ∀ i, ∀ᶠ n in atTop, r i n ≠ 0) :
    WellFounded (NativeAffineParent c r Z) := by
  exact Subrelation.wf (fun {_ _} h ↦ h.choose_spec.2.2) (nativeScaleBelow_wellFounded hnz)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeScaleBelow_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeScaleBelow_trans

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeScaleBelow_irrefl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeScaleBelow_irrefl

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeScaleBelow_wellFounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeScaleBelow_wellFounded

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeScaleBelow.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeScaleBelow.refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeAffineParent_wellFounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeAffineParent_wellFounded
