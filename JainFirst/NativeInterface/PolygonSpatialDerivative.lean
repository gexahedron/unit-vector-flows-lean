module

public import JainFirst.NativeInterface.PolygonSpatialSection
public import JainFirst.Analysis.SpatialJetDerivative
import all JainFirst.Analysis.RelativeJetSection

/-! The derivative of the actual completed polygon section acts on its
literal weighted raw jets and compact residual window. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {n : ℕ} (S : SobolevData) (d : Domain n)
  {V Z P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Fin (n + 1) → ℂ → Submodule ℝ V)
  (background : BoundedContinuousFunction ↥d.surface Z)
  (read : (↥(PolygonW1p S d F p)) →L[ℝ] (BoundedContinuousFunction ↥d.surface Z))
  (window : Lp ℝ p (polygonSurfaceMeasure S d))

local notation "W" => (Subtype (fun w : Lp (V × V × V) p S.measure ↦ w ∈ PolygonW1p S d F p))
local notation "X" => (W × P)
local notation "αₛ" => (Subtype (fun w : ℂ ↦ w ∈ d.surface))
local notation "ν" => polygonSurfaceMeasure S d
local notation "Jet" => (V × V × V)

/-- All-state derivative of the nonlinear completed polygon section.
The two coefficient derivatives are evaluated at its actual pointwise features. -/
theorem fderiv_polygonSpatialSection_surface_ae
    {A : P × Z → Jet →L[ℝ] V} {C : P × Z → ℝ →L[ℝ] V}
    {U : Set (P × Z)} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hC : ContDiffOn ℝ ∞ C U) (q : X)
    (hq : q ∈ polygonSpatialRegion S d p F background read U) (v : X) :
    polygonSurfaceLpEquiv S d p
      (fderiv ℝ (polygonSpatialSection S d p F background read window A C U
        hA.continuousOn hC.continuousOn) q v) =ᵐ[ν] fun w ↦
      A (q.2, background w + read q.1 w) (v.1.val w.val) +
      fderiv ℝ A (q.2, background w + read q.1 w) (v.2, read v.1 w) (q.1.val w.val) +
      fderiv ℝ C (q.2, background w + read q.1 w) (v.2, read v.1 w) (window w) := by
  let f := relativeJetFeatures (P := P) background read
  let R : X →L[ℝ] (αₛ →ᵇ (P × Z)) :=
    constantParameterFeature.comp ((ContinuousLinearMap.snd ℝ W P).prod
      (read.comp (ContinuousLinearMap.fst ℝ W P)))
  let j := (polygonSurfaceJet S d p F).comp (ContinuousLinearMap.fst ℝ W P)
  have hf : HasFDerivAt f R q := by
    have hf' := (constantParameterFeature (α := αₛ) (P := P) (Z := Z)).hasFDerivAt.comp q
      (((ContinuousLinearMap.snd ℝ W P).hasFDerivAt).prodMk
        ((read.comp (ContinuousLinearMap.fst ℝ W P)).hasFDerivAt.const_add background))
    exact hf'
  obtain ⟨Φ, hΦ, hDΦ⟩ := hasFDerivAt_boundedOpenComposition hU hA (f q) hq
  obtain ⟨Ψ, hΨ, hDΨ⟩ := hasFDerivAt_boundedOpenComposition hU hC (f q) hq
  let mulA : (αₛ →ᵇ (Jet →L[ℝ] V)) →L[ℝ] (Lp Jet p ν →L[ℝ] Lp V p ν) :=
    (Lp.operatorMultiplication (𝕜 := ℝ) (μ := ν) p).comp
      (BoundedContinuousFunction.toLpTop ν ℝ)
  let mulC : (αₛ →ᵇ (ℝ →L[ℝ] V)) →L[ℝ] Lp V p ν := applyWeightedCoefficient window
  let A₀ := mulA (boundedOpenComposition A U hA.continuousOn (f q))
  let A₁ := mulA.comp ((BoundedContinuousFunction.applyCLM Φ).comp R)
  let C₁ := mulC.comp ((BoundedContinuousFunction.applyCLM Ψ).comp R)
  have hA₁ : HasFDerivAt (fun u : X ↦ mulA (boundedOpenComposition A U hA.continuousOn (f u)))
      A₁ q := by
    simpa only [A₁, Function.comp_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.hasFDerivAt mulA).comp q (hDΦ.comp q hf)
  have hC₁ : HasFDerivAt (fun u : X ↦ mulC (boundedOpenComposition C U hC.continuousOn (f u)))
      C₁ q := by
    simpa only [C₁, Function.comp_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.hasFDerivAt mulC).comp q (hDΨ.comp q hf)
  let L := A₀.comp j + A₁.flip (j q)
  let E := (polygonSurfaceLpEquiv (V := V) S d p).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hLin : HasFDerivAt (polygonSpatialSection S d p F background read window A C U
      hA.continuousOn hC.continuousOn) (E.comp (L + C₁)) q :=
    E.hasFDerivAt.comp q ((hA₁.clm_apply j.hasFDerivAt).add hC₁)
  rw [hLin.fderiv]
  change (polygonSurfaceLpEquiv S d p) ((polygonSurfaceLpEquiv S d p).symm
      ((L + C₁) v)) =ᵐ[ν] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  let a := boundedOpenComposition A U hA.continuousOn (f q)
  filter_upwards [Lp.coeFn_add (L v) (C₁ v), Lp.coeFn_add (A₀ (j v)) (A₁ v (j q)),
    applyWeightedCoefficient_ae (j v) a,
    applyWeightedCoefficient_ae (j q) (BoundedContinuousFunction.applyCLM Φ (R v)),
    applyWeightedCoefficient_ae window (BoundedContinuousFunction.applyCLM Ψ (R v)),
    polygonSurfaceJet_ae S d p F v.1, polygonSurfaceJet_ae S d p F q.1]
    with w hsum hsum' hv₁ hv₂ hv₃ hjv hjq
  change (L v + C₁ v) w = _
  rw [hsum, Pi.add_apply]
  change (A₀ (j v) + A₁ v (j q)) w + (C₁ v) w = _
  rw [hsum', Pi.add_apply, show A₀ (j v) w = _ from hv₁,
    show A₁ v (j q) w = _ from hv₂, show C₁ v w = _ from hv₃,
    BoundedContinuousFunction.applyCLM_apply, BoundedContinuousFunction.applyCLM_apply, hΦ, hΨ]
  rw [show a w = A (f q w) from boundedOpenComposition_apply A U hA.continuousOn hq w]
  change A (f q w) (polygonSurfaceJet S d p F v.1 w) +
    fderiv ℝ A (f q w) (R v w) (polygonSurfaceJet S d p F q.1 w) +
    fderiv ℝ C (f q w) (R v w) (window w) = _
  rw [hjv, hjq]
  rfl

end JainFirst.NativeInterface
