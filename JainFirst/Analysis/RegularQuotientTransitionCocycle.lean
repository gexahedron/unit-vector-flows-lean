module

public import JainFirst.Analysis.RegularRepresentedQuotient
public import JainFirst.Imports.PaperLib.TransitionCocycle

/-! Exact transition domains for the already selected quotient-coordinate
records. The representatives and quotient carrier are unchanged. These
identities do not construct collars, prove coverage, or prove smoothness. -/

public section

open Set

namespace JainFirst.Analysis.RegularQuotientCoordinates

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ Q : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup X₃] [NormedSpace ℝ X₃]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
  [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
  [TopologicalSpace Q]
  {D₁ : X₁ →L[ℝ] Y₁} {D₂ : X₂ →L[ℝ] Y₂} {D₃ : X₃ →L[ℝ] Y₃}
  {q₁ q₂ q₃ : Q} {R₁ : X₁ → Q → Prop} {R₂ : X₂ → Q → Prop}
  {R₃ : X₃ → Q → Prop}

/-- Three supplied charts compose on precisely the triple overlap. -/
theorem transition_source
    (S : RegularQuotientCoordinates D₁ q₁ R₁)
    (T : RegularQuotientCoordinates D₂ q₂ R₂)
    (U : RegularQuotientCoordinates D₃ q₃ R₃) :
    ((S.chart.symm.trans T.chart).trans (T.chart.symm.trans U.chart)).source =
      (S.chart.symm.trans U.chart).source ∩ S.chart.symm ⁻¹' T.chart.source :=
  JainFirst.PaperLib.transition_source S.chart T.chart U.chart

/-- The selected charts satisfy the cocycle law on the exact open overlap. -/
theorem transition_cocycle
    (S : RegularQuotientCoordinates D₁ q₁ R₁)
    (T : RegularQuotientCoordinates D₂ q₂ R₂)
    (U : RegularQuotientCoordinates D₃ q₃ R₃) :
    (S.chart.symm.trans T.chart).trans (T.chart.symm.trans U.chart) ≈
      (S.chart.symm.trans U.chart).restrOpen
        (S.chart '' (S.chart.source ∩ T.chart.source))
        (S.chart.isOpen_image_source_inter T.chart.open_source) :=
  JainFirst.PaperLib.transition_cocycle S.chart T.chart U.chart

/-- Cancelling the middle chart requires coverage of the outer overlap. -/
theorem transition_cocycle_of_overlap
    (S : RegularQuotientCoordinates D₁ q₁ R₁)
    (T : RegularQuotientCoordinates D₂ q₂ R₂)
    (U : RegularQuotientCoordinates D₃ q₃ R₃)
    (h : S.chart.source ∩ U.chart.source ⊆ T.chart.source) :
    (S.chart.symm.trans T.chart).trans (T.chart.symm.trans U.chart) ≈
      S.chart.symm.trans U.chart :=
  JainFirst.PaperLib.transition_cocycle_of_overlap h

/-- The two original readouts represent the same original quotient point. -/
theorem transition_representatives
    (S : RegularQuotientCoordinates D₁ q₁ R₁)
    (T : RegularQuotientCoordinates D₂ q₂ R₂)
    {k : D₁.ker} (hk : k ∈ (S.chart.symm.trans T.chart).source) :
    R₁ (S.rep k) (S.chart.symm k) ∧
      R₂ (T.rep (T.chart (S.chart.symm k))) (S.chart.symm k) := by
  refine ⟨S.rep_spec k hk.1, ?_⟩
  have hT : S.chart.symm k ∈ T.chart.source := hk.2
  have h := T.rep_spec (T.chart (S.chart.symm k)) (T.chart.map_source hT)
  rwa [T.chart.left_inv hT] at h

end JainFirst.Analysis.RegularQuotientCoordinates
