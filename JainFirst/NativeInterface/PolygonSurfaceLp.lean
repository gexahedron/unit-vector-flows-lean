module

public import JainFirst.NativeInterface.Sobolev
public import JainFirst.DiscBoundaryExpansionEmbedding
public import TauCeti.MeasureTheory.Function.Lp.Subtype

/-!
# Reading the original polygon norm on the punctured surface

Coefficient fields on a polygon need only be continuous away from the deleted punctures.
The area measure of the literal polygon norm already lives on this surface. Its restriction
to the surface subtype and the original ambient norm are isometrically equivalent.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.NativeInterface

variable {n : ℕ} (S : SobolevData) (d : Domain n)

theorem measurableSet_polygonSurface : MeasurableSet d.surface :=
  Metric.isClosed_closedBall.measurableSet.diff (finite_range d.puncture).isClosed.measurableSet

theorem measure_restrict_polygonSurface : S.measure.restrict d.surface = S.measure := by
  rw [SobolevData.measure, Measure.restrict_restrict (measurableSet_polygonSurface d),
    inter_eq_right.mpr (DiscBoundaryExpansion.openDisc_subset_surface d)]

/-- The identical weighted norm measure, read on the actual punctured source. -/
def polygonSurfaceMeasure : Measure d.surface :=
  S.measure.comap (Subtype.val : d.surface → ℂ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Neither jet components nor the equation norm change under this subtype readout. -/
def polygonSurfaceLpEquiv : PolygonLp (V := V) S p ≃ₗᵢ[ℝ] Lp V p (polygonSurfaceMeasure S d) :=
  (TauCeti.castLpₗᵢ (measure_restrict_polygonSurface S d).symm).trans
    (Lp.comapSubtypeEquivₗᵢ ℝ S.measure (measurableSet_polygonSurface d))

theorem polygonSurfaceLpEquiv_ae (x : PolygonLp (V := V) S p) :
    polygonSurfaceLpEquiv S d p x =ᵐ[polygonSurfaceMeasure S d] fun w ↦ x w.val := by
  apply (Lp.coeFn_comapSubtypeEquivₗᵢ (measurableSet_polygonSurface d)
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) (measure_restrict_polygonSurface S d).symm x)).trans
  exact Eventually.of_forall fun w ↦
    TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (measure_restrict_polygonSurface S d).symm x w.val

theorem polygonSurfaceLpEquiv_symm_ae {f : ℂ → V} (x : Lp V p (polygonSurfaceMeasure S d))
    (hx : x =ᵐ[polygonSurfaceMeasure S d] fun w ↦ f w.val) :
    (polygonSurfaceLpEquiv S d p).symm x =ᵐ[S.measure] f := by
  have h := polygonSurfaceLpEquiv_ae S d p ((polygonSurfaceLpEquiv S d p).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  have h' : (polygonSurfaceLpEquiv S d p).symm x =ᵐ[S.measure.restrict d.surface] f := by
    apply (ae_restrict_iff_subtype (measurableSet_polygonSurface d)).2
    exact h.symm.trans hx
  rwa [measure_restrict_polygonSurface] at h'

variable (F : Fin (n + 1) → ℂ → Submodule ℝ V)

/-- All three slots of the actual completed polygon section are retained isometrically. -/
def polygonSurfaceJet : PolygonW1p S d F p →L[ℝ]
    Lp (V × V × V) p (polygonSurfaceMeasure S d) :=
  (polygonSurfaceLpEquiv S d p).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (PolygonW1p S d F p).subtypeL

theorem polygonSurfaceJet_ae (x : PolygonW1p S d F p) :
    polygonSurfaceJet S d p F x =ᵐ[polygonSurfaceMeasure S d] fun w ↦ x.val w.val :=
  polygonSurfaceLpEquiv_ae S d p x.val

theorem polygonSurfaceJet_smoothCore (x : PolygonW1p S d F p) (ξ : ℂ → V)
    (hξ : (x.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ) :
    polygonSurfaceJet S d p F x =ᵐ[polygonSurfaceMeasure S d] fun w ↦ weightedJet S d ξ w.val := by
  apply (polygonSurfaceJet_ae S d p F x).trans
  have hp : (x.val : ℂ → V × V × V) =ᵐ[S.measure.restrict d.surface] weightedJet S d ξ := by
    rwa [measure_restrict_polygonSurface]
  exact (ae_restrict_iff_subtype (measurableSet_polygonSurface d)).1 hp

end JainFirst.NativeInterface
