module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonPackedChildRay
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedAnchor

/-! The exact old packed sphere's real ray at positive width. This
reads the original curve at its original infinity mark even after
the native sign of its original scale is retained. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}

theorem actual_packed_width_tendsto_zero
    {r : ℕ → ℝ} (hR : Tendsto r atTop (𝓝 0)) (hr : ∀ᶠ n in atTop,r n ≠ 0) :
    Tendsto (actualPackedBoundaryWidth r) atTop (𝓝 0) := by
  have hh := hR.abs
  rw [abs_zero] at hh
  exact hh.congr' (hr.mono fun n hn ↦ by simp only [actualPackedBoundaryWidth,ite_eq_right hn])

theorem actual_packed_width_pos (r : ℕ → ℝ) (n : ℕ) :
    0 < actualPackedBoundaryWidth r n := by
  by_cases h : r n = 0
  · simp [actualPackedBoundaryWidth,h]
  · simpa only [actualPackedBoundaryWidth,ite_eq_right h] using abs_pos.2 h

theorem packed_interior_child_abs_ray_of_actual_domain
    {D' : ContinuationData Ω} {p : R2} {S : Set ℂ} {m : ℂ → X} {Z : Finset ℂ}
    {σ : ℕ → ℕ} {c : ℕ → ℂ} {r : ℕ → ℝ}
    (T : FrozenPayloadOnChart D' p L₀ L₁ univ m S) (hS : S = univ)
    (hMap : NativePhysicalAffineMapReadback u σ c r m S Z)
    (he : ∀ᶠ n in atTop,r n ≠ 0) (s : ℕ → ℝ) {k : ℝ} (hk : k = 1 ∨ k = -1)
    (hSign : ∀ᶠ n in atTop, |r n| = k*r n) :
    Tendsto (fun t : ℝ ↦ m ((k*t : ℝ) : ℂ)) atTop (𝓝 T.payload.attachmentValue) ∧
    ∃ R₀ : ℝ, ∀ R ≥ R₀, Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
      (L (c n-(s n:ℂ)+((actualPackedBoundaryWidth r n*R:ℝ):ℂ))))
      atTop (𝓝 (m ((k*R : ℝ) : ℂ))) := by
  subst S
  obtain ⟨hInf,R₀,hRay⟩ := packed_interior_child_abs_ray_to_infinity T hMap s hk hSign
  refine ⟨hInf,R₀,fun R hR ↦ (hRay R hR).congr' ?_⟩
  filter_upwards [he] with n hn
  simp only [actualPackedBoundaryWidth,ite_eq_right hn]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.actual_packed_width_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.actual_packed_width_tendsto_zero

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.actual_packed_width_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.actual_packed_width_pos

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_interior_child_abs_ray_of_actual_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_interior_child_abs_ray_of_actual_domain

