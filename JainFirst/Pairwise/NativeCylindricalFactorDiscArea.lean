module

public import JainFirst.Pairwise.NativeCylindricalFactorTransport
public import JainFirst.DiscAreaClass
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import all JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
import all JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts

/-!
# Physical smooth-disc area on the actual factor support

The support carries the existing atlas pulled back from its original
embedding. Its inclusion is a genuine smooth embedding, so the actual
source integral of every smooth disc agrees with the full integral relative
area pairing used by the factor calibration.
-/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer JainFirst.Unconditional.CrossBlock
open JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E H B Hβ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H] [TopologicalSpace Hβ]
  {I : ModelWithCorners ℝ E H} {Iβ : ModelWithCorners ℝ B Hβ}
  {M N : Type}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SecondCountableTopology M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace Hβ N] [IsManifold Iβ ∞ N]

/-- The factor support inclusion with its original pulled-back atlas is a
smooth embedding, not merely a smooth topological inclusion. -/
theorem factor_isSmoothEmbedding_val (β : SmoothEmbedding Iβ I ∞ N M) :
    letI := factorCharts β
    Manifold.IsSmoothEmbedding Iβ I ∞ (Subtype.val : range β → M) := by
  let := factorCharts β
  let := factor_isManifold β
  have : IsManifold (factorBrane β).model ∞ (factorBrane β).carrier :=
    inferInstanceAs (IsManifold Iβ ∞ N)
  let a : range β ≃ₘ⟮Iβ, Iβ⟯ N :=
    supportDiffeomorph (factorBrane β) rfl β.isSmoothEmbedding.isEmbedding
  have hv : β ∘ a = (Subtype.val : range β → M) :=
    supportDiffeomorph_val (factorBrane β) rfl β.isSmoothEmbedding.isEmbedding
  rw [← hv]
  exact isSmoothEmbedding_comp_diffeomorph a β.isSmoothEmbedding

/-- The original smooth disc integral is the original factor relative area
on exactly its full relative class. -/
theorem factor_disc_area_eq (β : SmoothEmbedding Iβ I ∞ N M)
    (form : SmoothTwoForm I M) (hclosed : mextDeriv form.val = 0)
    (hvan : mpullback Iβ I β form.val = 0) (u : Disc I (range β)) :
    u.area form = factorArea form hclosed β hvan u.relClass := by
  let := factorCharts β
  let := factor_isManifold β
  let := factor_sigmaCompact β
  exact DiscAreaComparison.area_eq_relativeArea (factor_isSmoothEmbedding_val β)
    form hclosed (factor_pullback_zero β form hvan) u

end JainFirst.Pairwise.NativeCylindricalFactor
