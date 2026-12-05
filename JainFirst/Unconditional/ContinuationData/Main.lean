module

public import JainFirst.Unconditional.ContinuationData.CompactPairs
public import JainFirst.Unconditional.ContinuationData.CylindricalMoving

/-!
# Main theorem for blueprint action `continuation-data`

Assembles the unconditional theorem `admissibleContinuationFamilies : AdmissibleContinuationFamilies G φ`,
providing one separable-Hilbert-parameterized admissible continuation family for every required
ordered pair of retained endpoint data (compact ordinary-stage pairs, compact ordinary-to-cylindrical
physical and final-frame pairs in both directions, and moving-boundary cylindrical comparison pairs
in both directions over the constructed `lowerBrane` and `upperBrane`).
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.ContinuationData

set_option autoImplicit false

/-- **Action `continuation-data` ("Construct the admissible continuation family").**
Unconditionally constructs the admissible separable-Hilbert-parameterized continuation families
joining every required ordered pair of retained endpoint data. -/
theorem admissibleContinuationFamilies {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    AdmissibleContinuationFamilies G φ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P_minus P_plus
    exact exists_compactContinuationFamily P_minus P_plus
  · intro _ _ _ _ _ _ _ _ P₁ P₂ s₁ s₂
    exact ordinaryStage_compactContinuationFamily G φ P₁ P₂ s₁ s₂
  · intro _ _ _ _ P s _ hRef upper hUpper a_cyl i
    exact ordinaryToCylindrical_compactContinuationFamily G φ P s hRef upper hUpper a_cyl i
  · intro edge _ hRef upper hUpper _ hR _ W s a_cyl forward
    exact exists_cylindricalContinuationFamily G φ edge hRef upper hUpper hR W s a_cyl forward

end JainFirst.Unconditional.ContinuationData
