module

public import JainFirst.StripPrismPeriods
public import JainFirst.DiscAreaClass
import all JainFirst.TrineRelativeArea
import all JainFirst.TrineLagrangian

/-!
# Disc bubble contributions to labelled area

The disc source integral agrees with relative area by the disc-area comparison.
The labelled-area restriction then identifies the contribution of an attached
disc with that integral. For the trine this also gives the actual Maslov formula.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped ContDiff Manifold

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ

namespace PolygonClass

variable {E H M F H' ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  (L : ι → Set M) [∀ j, ChartedSpace H' (L j)] [∀ j, SigmaCompactSpace (L j)]
  [∀ j, IsManifold I' ∞ (L j)]

/-- An actual smooth disc contributes exactly its source integral to labelled area. -/
theorem areaEvaluation_disc_relClass
    (φ : SmoothTwoForm I M) (hφ : mextDeriv φ.val = 0)
    (hL : ∀ j, Manifold.IsSmoothEmbedding I' I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : L j → M) φ.val = 0)
    (j : ι) (u : Floer.Disc I (L j)) :
    areaEvaluation L φ hφ (fun j ↦ (hL j).contMDiff) hVan
      (disc (X := TopCat.of M) L j u.relClass) = u.area φ := by
  rw [areaEvaluation_disc]
  exact (DiscAreaComparison.area_eq_relativeArea (hL j) φ hφ (hVan j) u).symm

/-- Relative monotonicity computes the source area of every smooth disc on a label. -/
theorem disc_area_eq_pi_mul_of_relative_monotonicity
    (φ : SmoothTwoForm I M) (hφ : mextDeriv φ.val = 0)
    (hL : ∀ j, Manifold.IsSmoothEmbedding I' I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : L j → M) φ.val = 0)
    (μ : ∀ j,
      ↥((TopPair.ofSubset (X := TopCat.of M) (L j)).singularHomology Zₘ 2) →+ ℤ)
    (hmono : ∀ j z, relativeArea (hL j).contMDiff Topology.IsEmbedding.subtypeVal
      φ hφ (hVan j) z = Real.pi * (μ j z : ℝ))
    (j : ι) (u : Floer.Disc I (L j)) :
    u.area φ = Real.pi * (μ j u.relClass : ℝ) := by
  rw [DiscAreaComparison.area_eq_relativeArea (hL j) φ hφ (hVan j)]
  exact hmono j u.relClass

end PolygonClass

namespace StripPrism

/-- Every smooth trine disc has area π times its actual relative Maslov index. -/
theorem trineDisc_area_eq_pi_mul_maslov
    (u : Floer.Disc ((𝓡 2).prod ((𝓡 2).prod (𝓡 2)))
      {p : TrineProduct | trineMomentCoordinates p = 0}) :
    u.area trineProductForm = Real.pi * (trineRelativeMaslov u.relClass : ℝ) := by
  let : ChartedSpace (Fin 3 → ℝ) {p : TrineProduct | trineMomentCoordinates p = 0} :=
    trineLevelChartedSpace
  let : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ {p : TrineProduct | trineMomentCoordinates p = 0} :=
    trineLevelIsManifold
  let : CompactSpace {p : TrineProduct | trineMomentCoordinates p = 0} :=
    trineLevelCompactSpace
  rw [DiscAreaComparison.area_eq_relativeArea
    isLagrangianEmbedding_trineLevel.isSmoothEmbedding trineProductForm
    ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
    mpullback_trineProductForm_trineLevel]
  exact trineRelativeArea_eq_pi_mul_maslov u.relClass

end StripPrism

end JainFirst
