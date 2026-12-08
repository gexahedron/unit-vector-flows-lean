module

public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindowsGradient
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsBlowup

/-! At any genuine retained point of a compact selected central or
escaping level, actual embedded derivatives diverge on a further
subsequence of the same original shifted strips. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "R2" => (ℝ × ℝ)

/-- The exact physical compact window satisfies the shared gradient
blow-up extraction hypothesis, using the original Hamiltonian and
unchanged target inclusion at each actual translated point. -/
theorem compact_selected_bubble_window_gradient_blowup
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) {lower upper : ChordInterval → Set X}
    {input output : C(ChordInterval, X)}
    (u : ℕ → ContinuationStrip (F.family.data b) lower upper input output)
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {K : Set X} {Z : Finset R2} {v : R2 → X}
    (h : NativeSelectedBubbleWindows u σ a δ K Z v) {p : R2} (hp : p ∈ Z) :
    ∃ (τ : ℕ → ℕ) (x : ℕ → R2), StrictMono τ ∧ (∀ n, x n ∈ openStrip) ∧
      Tendsto x atTop (𝓝 p) ∧
      Tendsto (fun n ↦ selectedBubbleWindowGradient ι u (σ ∘ τ) (a ∘ τ) n (x n))
        atTop atTop := by
  obtain ⟨C,hC,A,hA,hBd⟩ := compact_selected_original_density_le_gradient F b
    (lower := lower) (upper := upper) (input := input) (output := output)
  refine h.exists_embedded_gradient_blowup hp (e := ι) hC hA ?_
  apply Eventually.of_forall
  intro n y hy
  have hPhysical : y + (a n,0) ∈ openStrip := by simpa [openStrip] using hy.2
  have hOriginal := hBd (u (σ n)) (y + (a n,0)) hPhysical
  simpa only [selectedBubbleWindowGradient,selectedBubbleWindowMap,
    compact_selected_shifted_gradient_eq (u (σ n)) (a n) hy.2] using hOriginal

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_bubble_window_gradient_blowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_bubble_window_gradient_blowup
