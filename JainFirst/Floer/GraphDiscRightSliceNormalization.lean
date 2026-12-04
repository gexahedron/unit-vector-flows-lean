module

public import JainFirst.Floer.GraphDiscPiSlicedRegularity
import all JainFirst.Floer.GraphDiscSliceNormalization
import all JainFirst.Floer.RoundDiscProductLinearization

/-! Right-active binary source normalization. The original source slots
remain in their fixed order; only the right factor contributes the two
actual source reparametrization vectors. -/

@[expose] public noncomputable section

open Function MeasureTheory TauCeti
open JainFirst.Floer
open scoped ENNReal

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X Y E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The right active factor supplies both original source directions;
the left factor is kept in its original position and remains unsliced. -/
def graphDiscProdMapRightNormalization (A : X →L[ℝ] E) (B : Y →L[ℝ] F)
    (N : GraphDiscSliceNormalization B) : GraphDiscSliceNormalization (A.prodMap B) where
  slice := N.slice.comp (ContinuousLinearMap.snd ℝ X Y)
  orbit₀ := (0, N.orbit₀)
  orbit₁ := (0, N.orbit₁)
  kernel₀ := by
    change (A 0, B N.orbit₀) = (0, 0)
    rw [map_zero, N.kernel₀]
  kernel₁ := by
    change (A 0, B N.orbit₁) = (0, 0)
    rw [map_zero, N.kernel₁]
  slice₀ := N.slice₀
  slice₁ := N.slice₁

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- Right-active normalization in the true native product completion. -/
def graphDiscProductRightNormalization (P : ℂ → Submodule ℝ E)
    (Q : ℂ → Submodule ℝ F)
    (A : W(P) →L[ℝ] Lp E p μ) (B : W(Q) →L[ℝ] Lp F p μ)
    (N : GraphDiscSliceNormalization B) :
    GraphDiscSliceNormalization (roundDiscProductDerivative A B) :=
  (graphDiscProdMapRightNormalization A B N).conjugate
    (roundDiscProductDomainEquiv P Q) (roundDiscProductLpEquiv (E := E) (F := F) (p := p) μ).symm

end JainFirst.NativeInterface.V2
