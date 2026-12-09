module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The exact first-jet formula at a possibly noncentral spatial state. -/

public noncomputable section

namespace JainFirst.Analysis

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual four-term derivative symbol. The transverse state derivative
is retained independently of the raw weighted variation slots. -/
@[expose] def spatialCoefficientFirstJet
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (background : Z) (x tx : E) (j : E × E × E) : E :=
  j.2.1 + G (background, x) j.2.2 +
    fderiv ℝ G (background, x) (0, j.1) tx +
    fderiv ℝ (fun y ↦ F (background, y)) x j.1

end JainFirst.Analysis
