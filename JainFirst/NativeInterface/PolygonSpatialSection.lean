module

public import JainFirst.NativeInterface.PolygonSurfaceLp
public import JainFirst.Analysis.RelativeJetSection
import all JainFirst.Analysis.RelativeJetSection

/-!
# Joint spatial equations on the literal completed polygon jets

All three weighted jet components are retained in the original norm. The domain
parameter is constant on the source. A separate weighted compact window allows
an inhomogeneous term for changing domains while the prescribed data coincide
on the cylindrical collars.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (S : SobolevData) (d : Domain n)
  {V Z P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Fin (n + 1) → ℂ → Submodule ℝ V)


variable (background : BoundedContinuousFunction ↥d.surface Z) (read : (↥(PolygonW1p S d F p)) →L[ℝ] (BoundedContinuousFunction ↥d.surface Z))
  (window : Lp ℝ p (polygonSurfaceMeasure S d))

/-- Open admissibility of the actual bounded features of a completed polygon state. -/
def polygonSpatialRegion (U : Set (P × Z)) : Set ((↥(PolygonW1p S d F p)) × P) :=
  (fun q : (↥(PolygonW1p S d F p)) × P ↦ relativeJetFeatures (P := P) background read q) ⁻¹'
    boundedCompositionDomain (α := (↥d.surface)) U

theorem isOpen_polygonSpatialRegion {U : Set (P × Z)} (hU : IsOpen U) :
    IsOpen (polygonSpatialRegion S d p F background read U) :=
  (isOpen_boundedCompositionDomain (α := (↥d.surface)) hU).preimage
    (contDiff_relativeJetFeatures (P := P) background read).continuous

variable (A : P × Z → (V × V × V) →L[ℝ] V) (C : P × Z → ℝ →L[ℝ] V)
  (U : Set (P × Z)) (hA : ContinuousOn A U) (hC : ContinuousOn C U)

/-- The completed nonlinear equation on the existing polygon source and target. -/
def polygonSpatialSection (q : (↥(PolygonW1p S d F p)) × P) : PolygonLp (V := V) S p := by
  let f : BoundedContinuousFunction ↥d.surface (P × Z) := relativeJetFeatures (P := P) background read q
  let a : BoundedContinuousFunction ↥d.surface ((V × V × V) →L[ℝ] V) := boundedOpenComposition A U hA f
  let c : BoundedContinuousFunction ↥d.surface (ℝ →L[ℝ] V) := boundedOpenComposition C U hC f
  let sum : Lp V p (polygonSurfaceMeasure S d) := applyWeightedCoefficient (p := p) (μ := (polygonSurfaceMeasure S d))
    (polygonSurfaceJet S d p F q.1) a + applyWeightedCoefficient (p := p) (μ := (polygonSurfaceMeasure S d)) window c
  exact (polygonSurfaceLpEquiv (V := V) S d p).symm sum

/-- The full weighted jets and compact window are the literal coefficient inputs. -/
theorem polygonSpatialSection_surface_ae (q : (↥(PolygonW1p S d F p)) × P)
    (hq : q ∈ polygonSpatialRegion S d p F background read U) :
    polygonSurfaceLpEquiv S d p (polygonSpatialSection S d p F background read window A C U hA hC q)
      =ᵐ[(polygonSurfaceMeasure S d)] fun w ↦ A (q.2, background w + read q.1 w) (q.1.val w.val) +
        C (q.2, background w + read q.1 w) (window w) := by
  let f := relativeJetFeatures background read q
  let j := polygonSurfaceJet S d p F q.1
  let a := boundedOpenComposition A U hA f
  let c := boundedOpenComposition C U hC f
  change polygonSurfaceLpEquiv S d p ((polygonSurfaceLpEquiv S d p).symm
    (applyWeightedCoefficient j a + applyWeightedCoefficient window c)) =ᵐ[(polygonSurfaceMeasure S d)] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [Lp.coeFn_add (applyWeightedCoefficient j a) (applyWeightedCoefficient window c),
    applyWeightedCoefficient_ae j a, applyWeightedCoefficient_ae window c,
    polygonSurfaceJet_ae S d p F q.1] with w hsum h₁ h₂ hj
  rw [hsum, Pi.add_apply, h₁, h₂, hj]
  change a w (q.1.val w.val) + c w (window w) = _
  rw [boundedOpenComposition_apply A U hA hq, boundedOpenComposition_apply C U hC hq,
    relativeJetFeatures_apply]

variable {A C U}

/-- The section is smooth on the actual open neighborhood of completed states. -/
theorem contDiffOn_polygonSpatialSection (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A U) (hC : ContDiffOn ℝ ∞ C U) :
    ContDiffOn ℝ ∞
      (polygonSpatialSection S d p F background read window A C U hA.continuousOn hC.continuousOn)
      (polygonSpatialRegion S d p F background read U) := by
  let Q := polygonSpatialRegion S d p F background read U
  let f := relativeJetFeatures (P := P) background read
  let readJet := (polygonSurfaceJet S d p F).comp (ContinuousLinearMap.fst ℝ (↥(PolygonW1p S d F p)) P)
  have hf : ContDiffOn ℝ ∞ f Q :=
    (contDiff_relativeJetFeatures (P := P) background read).contDiffOn
  have hA' : ContDiffOn ℝ ∞ (fun q ↦ boundedOpenComposition A U hA.continuousOn (f q)) Q :=
    (contDiffOn_boundedOpenComposition hU hA).comp hf (fun _ hq ↦ hq)
  have hC' : ContDiffOn ℝ ∞ (fun q ↦ boundedOpenComposition C U hC.continuousOn (f q)) Q :=
    (contDiffOn_boundedOpenComposition hU hC).comp hf (fun _ hq ↦ hq)
  have hMul := ((Lp.operatorMultiplication (𝕜 := ℝ) (E := (V × V × V)) (F := V) (μ := (polygonSurfaceMeasure S d)) p).contDiff.comp
    (BoundedContinuousFunction.toLpTop (E := (V × V × V) →L[ℝ] V) (polygonSurfaceMeasure S d) ℝ).contDiff).contDiffOn.comp
      hA' (mapsTo_univ _ _)
  have hsum := (hMul.clm_apply readJet.contDiff.contDiffOn).add
    ((applyWeightedCoefficient window).contDiff.contDiffOn.comp hC' (mapsTo_univ _ _))
  exact (polygonSurfaceLpEquiv (V := V) S d p).symm.toContinuousLinearEquiv.contDiff.contDiffOn.comp
    hsum (mapsTo_univ _ _)

end JainFirst.NativeInterface
