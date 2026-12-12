module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Subsequences of real source shifts
-/

@[expose] public noncomputable section

open Filter Set Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

set_option autoImplicit false

theorem offset_subsequence (s : ℕ → ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (Tendsto (s ∘ σ) atTop atBot ∨ (∃ q, Tendsto (s ∘ σ) atTop (𝓝 q)) ∨
        Tendsto (s ∘ σ) atTop atTop) := by
  obtain ⟨q,σ,hσ,hq⟩ := CompactSpace.tendsto_subseq (fun n ↦ (s n : EReal))
  refine ⟨σ,hσ,?_⟩
  induction q with
  | bot => exact Or.inl (EReal.tendsto_coe_nhds_bot_iff.1 hq)
  | coe r => exact Or.inr (Or.inl ⟨r,EReal.tendsto_coe.1 hq⟩)
  | top => exact Or.inr (Or.inr (EReal.tendsto_coe_nhds_top_iff.1 hq))

end JainFirst.Unconditional.CompactHomotopyEquationPassage
