module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryChartSequences
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumTopology
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumInterior

/-!
# Subsequence classification of the actual minimum unary quotient

Compactness supplies a subsequence. The exact interior comparison and
the phase-sector characterization then classify every possible result.
-/

public noncomputable section

open Filter Function Set Topology
open scoped Fact.Manifold Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

open FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

/-- Every sequence of actual geometric quotients has an interior limit
or an approach to a specific collision or antipodal sector, after
passing to a subsequence. -/
theorem minimumFibre_subseq_classification (i : Fin 3) (u : ℕ → MinimumFibre i) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ q : MinimumFibre i, Tendsto (u ∘ σ) atTop (𝓝 q)) ∨
        ∃ (upper antipodal : Bool),
          (∀ᶠ n in atTop, phaseSector (minimumFibreHomeomorphPhase i (u (σ n))) = upper) ∧
          Tendsto (fun n ↦ (minimumFibreHomeomorphPhase i (u (σ n))).val) atTop
            (𝓝 (if antipodal then -1 else 1 : Circle))) := by
  obtain ⟨p, σ, hσ, hp⟩ := CompactSpace.tendsto_subseq (embedMinimumFibre i ∘ u)
  refine ⟨σ, hσ, ?_⟩
  by_cases hBoundary : p ∈ (𝓡∂ 1).boundary ClosedPhaseArcs
  · apply Or.inr
    rw [closedPhaseArcs_boundary] at hBoundary
    obtain ⟨⟨upper, antipodal⟩, rfl⟩ := hBoundary
    let w (n : ℕ) := minimumFibreHomeomorphPhase i (u (σ n))
    have hw (n : ℕ) : Quotient.mk _ (fromPhase i (w n)) = u (σ n) := by
      rw [← minimumFibreEquivPhase_symm_apply i (w n)]
      exact (minimumFibreEquivPhase i).symm_apply_apply (u (σ n))
    have h := hp.congr (fun n ↦ congrArg (embedMinimumFibre i) (hw n).symm)
    exact ⟨upper, antipodal, (phaseRepresentatives_tendsto_closedEnd_iff i w upper antipodal).1 h⟩
  · apply Or.inl
    have hInterior : p ∈ range (embedMinimumFibre i) := by
      rw [embedMinimumFibre_range]
      exact hBoundary
    obtain ⟨q, rfl⟩ := hInterior
    exact ⟨q, (embedMinimumFibre_open i).isEmbedding.toIsInducing.tendsto_nhds_iff.2 hp⟩

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
