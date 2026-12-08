module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindows

/-! Finite diagonalization over the actual selected level–puncture pairs.
The extraction and stability of each local rescaling certificate are
separate analytic inputs; no phase, centre, label or puncture is selected
again by the diagonal argument. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Finite diagonal extraction relative to the given actual sequence.
The extraction theorem is applied to each original level-point pair on
an already refined exact window, while its stability guarantees that all
local certificates eventually share one original sequence. -/
theorem common_selected_bubble_refinement
    {ι : Type} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (hσ : StrictMono σ) (a : ι → ℕ → ℝ) (δ : ι → ℝ) (K : ι → Set M)
    (Z : ι → Finset R2) (v : ι → R2 → M)
    (hSelected : ∀ i, NativeSelectedBubbleWindows u σ (a i) (δ i) (K i) (Z i) (v i))
    (Cert : ι → R2 → (ℕ → ℕ) → (ℕ → ℝ) → Prop)
    (hKeep : ∀ i q, q ∈ Z i → ∀ τ ρ : ℕ → ℕ, StrictMono τ → StrictMono ρ →
      Cert i q (σ ∘ τ) (a i ∘ τ) → Cert i q (σ ∘ (τ ∘ ρ)) (a i ∘ (τ ∘ ρ)))
    (hExtract : ∀ i q, q ∈ Z i → ∀ τ : ℕ → ℕ, StrictMono τ →
      NativeSelectedBubbleWindows u (σ ∘ τ) (a i ∘ τ) (δ i) (K i) (Z i) (v i) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Cert i q (σ ∘ (τ ∘ ρ)) (a i ∘ (τ ∘ ρ))) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ i, NativeSelectedBubbleWindows u (σ ∘ τ) (a i ∘ τ) (δ i) (K i) (Z i) (v i)) ∧
      ∀ i q, q ∈ Z i → Cert i q (σ ∘ τ) (a i ∘ τ) := by
  classical
  let points : Finset (Σ _i : ι, R2) := Finset.univ.sigma Z
  obtain ⟨τ,hτ,_,hCert⟩ := exists_common_level_subsequence_from points
    (Q := fun x τ ↦ Cert x.1 x.2 (σ ∘ τ) (a x.1 ∘ τ)) id strictMono_id
    (fun x hx τ ρ hτ hρ h ↦ hKeep x.1 x.2 (Finset.mem_sigma.1 hx).2 τ ρ hτ hρ h)
    (fun x hx τ hτ ↦ hExtract x.1 x.2 (Finset.mem_sigma.1 hx).2 τ hτ
      ((hSelected x.1).refine hτ))
  refine ⟨τ,hτ,hσ.comp hτ,fun i ↦ (hSelected i).refine hτ,fun i q hq ↦ ?_⟩
  exact hCert ⟨i,q⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _,hq⟩)

end JainFirst.Unconditional.ContinuationBubbles


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.common_selected_bubble_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.common_selected_bubble_refinement
