module

public import JainFirst.DiscLinearization
public import JainFirst.DiscLinearizationTriangle
import all JainFirst.DiscLinearization
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.DiscSobolev
import all JainFirst.TrineMaslovLoop
import all JainFirst.TriangleDiscRegularity
import all JainFirst.TriangleDiscRegularityShear

/-!
# Sobolev linearization at the three triangle discs, conditional on a boundary chart

The model discs are constructed as actual Sobolev elements, with their prescribed continuous
representatives and zero weak Cauchy–Riemann derivative. Their boundary values lie in the
actual chart expression of the trine. Given a normalized `C¹` Sobolev chart onto this nonlinear
boundary-map space, the Cauchy–Riemann map has the already proved surjective Fredholm derivative
of index five. The local solution set has a `C¹` coordinate model of real dimension five.

Existence and `C¹` regularity of the normalized boundary chart are open hypotheses. No such
chart is postulated as a structure field, and no unconditional moduli-space regularity is
claimed here.
-/

public noncomputable section

open Complex Metric Set TauCeti JainFirst.DiscSobolev
open scoped ENNReal NNReal ContDiff

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

-- Match the real scalar structure used by the generic complex Sobolev operator.
private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

private theorem contDiff_triangleDiscCoordinates (i : Fin 3) :
    ContDiff ℝ 1 (triangleDiscCoordinates i) := by
  have h : ContDiff ℂ 1 (triangleDiscCoordinates i) :=
    (differentiable_triangleDiscCoordinates i).contDiff
  exact h.restrict_scalars ℝ

/-- The coordinate expression of `βᵢ` as an element of the genuine weak-derivative graph. -/
def triangleDiscSobolev (i : Fin 3) : DiscW1p TrineComplexCoordinates p :=
  (exists_of_contDiff (p := (p : ℝ≥0∞)) (contDiff_triangleDiscCoordinates i)).choose

/-- The underlying integrable field of the Sobolev model disc is the prescribed disc. -/
theorem valueL_triangleDiscSobolev (i : Fin 3) :
    valueL (triangleDiscSobolev (p := p) i) =ᵐ[discMeasure] triangleDiscCoordinates i :=
  (exists_of_contDiff (p := (p : ℝ≥0∞)) (contDiff_triangleDiscCoordinates i)).choose_spec.1

/-- The Sobolev model of every rotated triangle disc is weakly holomorphic. -/
theorem dbarL_triangleDiscSobolev (i : Fin 3) :
    dbarL (triangleDiscSobolev (p := p) i) = 0 :=
  dbarL_eq_zero_of_holomorphic (differentiable_triangleDiscCoordinates i).differentiableOn
    (valueL_triangleDiscSobolev i)

/-- The Morrey representative of the Sobolev model is the actual disc, also on the boundary. -/
theorem representativeL_triangleDiscSobolev (hp : 2 < p) (i : Fin 3)
    (z : closedBall (0 : ℂ) 1) :
    representativeL hp (triangleDiscSobolev i) z = triangleDiscCoordinates i z :=
  representativeL_eq_of_ae_eq hp _
    (differentiable_triangleDiscCoordinates i).continuous.continuousOn
    (valueL_triangleDiscSobolev i) z

/-- The actual trine in the product chart of the indicated rotated disc. -/
def triangleChartLagrangian (i : Fin 3) : Set TrineComplexCoordinates :=
  {x | triangleChartMoment i x = 0}

/-- Membership in this chart boundary condition is exactly membership in the round trine. -/
theorem mem_triangleChartLagrangian (i : Fin 3) (x : TrineComplexCoordinates) :
    x ∈ triangleChartLagrangian i ↔
      trineMomentCoordinates (riemannTrineToRound ((triangleProductChart i).symm x)) = 0 :=
  triangleChartMoment_eq_zero_iff i x

/-- The rotated model disc as a Sobolev map with the actual nonlinear trine boundary. -/
def triangleBoundaryDisc (hp : 2 < p) (i : Fin 3) :
    boundaryMapSet hp (triangleChartLagrangian i) :=
  ⟨triangleDiscSobolev i, fun w ↦ by
    change triangleChartMoment i (representativeL hp (triangleDiscSobolev i)
      (circleInclusion w)) = 0
    rw [representativeL_triangleDiscSobolev]
    exact triangleChartMoment_boundary i w⟩

/-- The actual constant-complex-structure Cauchy–Riemann map in a trine boundary-map chart. -/
def triangleDiscNonlinearDbar (hp : 2 < p) (i : Fin 3)
    (e : OpenPartialHomeomorph
      (boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i)))
      (boundaryMapSet hp (triangleChartLagrangian i))) :
    boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i)) →
      DiscLp TrineComplexCoordinates p :=
  chartDbar (hp := hp) (Λ := triangleTangentPlanesOf (triangleFactorRotation i))
    (fun ξ ↦ (e ξ).1)

/-- **Conditional geometric linearization.** In any normalized `C¹` chart of Sobolev maps
with the actual trine boundary, the derivative is the actual chart-tangent operator, onto
and Fredholm of index five. The chart itself remains to be constructed. -/
theorem triangleDisc_linearization_of_chart (hp : 2 < p) (i : Fin 3)
    (e : OpenPartialHomeomorph
      (boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i)))
      (boundaryMapSet hp (triangleChartLagrangian i)))
    (hC : ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source)
    (hlin : HasFDerivAt (fun ξ ↦ (e ξ).1)
      (boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i))).subtypeL 0) :
    ContDiffOn ℝ 1 (triangleDiscNonlinearDbar hp i e) e.source ∧
      HasFDerivAt (triangleDiscNonlinearDbar hp i e)
        (boundaryDbarL hp id (triangleTangentPlanesOf (triangleFactorRotation i))) 0 ∧
      Function.Surjective
        (boundaryDbarL hp id (triangleTangentPlanesOf (triangleFactorRotation i))) ∧
      (boundaryDbarL hp id (triangleTangentPlanesOf (triangleFactorRotation i))).IsFredholm ∧
      (boundaryDbarL hp id (triangleTangentPlanesOf (triangleFactorRotation i))).index = 5 := by
  obtain ⟨hf, hi, hs⟩ :=
    triangleDiscDbarLOf_isFredholm_index_surjective (q := p) hp (triangleFactorRotation i)
  have hD : HasFDerivAt (triangleDiscNonlinearDbar hp i e)
      (boundaryDbarL hp id (triangleTangentPlanesOf (triangleFactorRotation i))) 0 :=
    hasFDerivAt_chartDbar (hp := hp)
      (Λ := triangleTangentPlanesOf (triangleFactorRotation i)) hlin
  refine ⟨contDiffOn_chartDbar (hp := hp)
    (Λ := triangleTangentPlanesOf (triangleFactorRotation i)) hC, hD, ?_⟩
  exact ⟨hs, hf, hi⟩

/-- **Conditional local moduli slice at `βᵢ`.** A normalized `C¹` boundary-map chart taking
the origin to the actual disc yields a slice of the actual weak solution set with
five-dimensional tangent model. -/
theorem triangleDisc_moduliSlice_of_chart (hp : 2 < p) (i : Fin 3)
    (e : OpenPartialHomeomorph
      (boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i)))
      (boundaryMapSet hp (triangleChartLagrangian i)))
    (h0 : 0 ∈ e.source) (hbase : e 0 = triangleBoundaryDisc (p := p) hp i)
    (hC : ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source)
    (hlin : HasFDerivAt (fun ξ ↦ (e ξ).1)
      (boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i))).subtypeL 0) :
    HasBoundaryModuliSlice (hp := hp)
      (Λ := triangleTangentPlanesOf (triangleFactorRotation i))
      (triangleChartLagrangian i) (triangleBoundaryDisc (p := p) hp i) ∧
      Module.finrank ℝ (boundaryDbarL hp id
        (triangleTangentPlanesOf (triangleFactorRotation i))).ker = 5 := by
  obtain ⟨hf, _, hs⟩ :=
    triangleDiscDbarLOf_isFredholm_index_surjective (q := p) hp (triangleFactorRotation i)
  have h : HasBoundaryModuliSlice (hp := hp)
      (Λ := triangleTangentPlanesOf (triangleFactorRotation i)) (triangleChartLagrangian i)
      (e 0) :=
    exists_boundaryMap_moduliSlice (E := TrineComplexCoordinates) (p := p) (hp := hp)
      (Λ := triangleTangentPlanesOf (triangleFactorRotation i))
      (triangleChartLagrangian i) e h0 hC hlin hf hs
  refine ⟨?_, finrank_rotatedTriangleChartDbar_ker hp i⟩
  rwa [hbase] at h

/-- **Conditional local dimension.** In a normalized `C¹` boundary chart at an actual
triangle disc, the parametrized holomorphic-disc zero set has a chart in `ℝ⁵` whose inverse
is `C¹` at the origin. -/
theorem triangleDisc_zeroChart_of_chart (hp : 2 < p) (i : Fin 3)
    (e : OpenPartialHomeomorph
      (boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i)))
      (boundaryMapSet hp (triangleChartLagrangian i)))
    (h0 : 0 ∈ e.source) (hbase : e 0 = triangleBoundaryDisc (p := p) hp i)
    (hC : ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source)
    (hlin : HasFDerivAt (fun ξ ↦ (e ξ).1)
      (boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i))).subtypeL 0) :
    HasDiscZeroChart (hp := hp)
      (Λ := triangleTangentPlanesOf (triangleFactorRotation i)) (fun ξ ↦ (e ξ).1) 5 := by
  have hz : triangleDiscNonlinearDbar hp i e 0 = 0 := by
    change dbarL (e 0).1 = 0
    rw [hbase]
    exact dbarL_triangleDiscSobolev i
  obtain ⟨hf, hi, hs⟩ :=
    triangleDiscDbarLOf_isFredholm_index_surjective (q := p) hp (triangleFactorRotation i)
  exact ⟨hz, exists_chartDbar_zeroChart (E := TrineComplexCoordinates) (p := p) (hp := hp)
    (Λ := triangleTangentPlanesOf (triangleFactorRotation i))
    (Φ := fun ξ ↦ (e ξ).1) (d := 5)
    e.open_source h0 hC hlin hz hf hs hi⟩

end JainFirst
