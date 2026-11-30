module

public import JainFirst.NativeInterface.PolygonSpatialDerivative
public import JainFirst.NativeInterface.PolygonInteriorLinearization
public import JainFirst.NativeInterface.PolygonInteriorTestJet
public import JainFirst.NativeInterface.PolygonWeightedCokernel

/-! Interior distributional tests of the actual centred nonlinear polygon
operator. The lift uses the literal raw-jet completion and is zero in the
source-domain parameter direction. -/

public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The derivative of a window coefficient independent of displacement
vanishes along the vertical fibre increment. -/
theorem fderiv_polygonWindowCoefficient_vertical_zero
    {P Z V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : P × (Z × V) → ℝ →L[ℝ] V} (a : P) (z : Z) (x v : V)
    (hConstant : ∀ y : V, C (a, (z, y)) = C (a, (z, x)))
    (hC : DifferentiableAt ℝ C (a, (z, x))) :
    fderiv ℝ C (a, (z, x)) (0, (0, v)) = 0 := by
  let e (y : V) : P × (Z × V) := (a, (z, y))
  let L : V →L[ℝ] P × (Z × V) :=
    (0 : V →L[ℝ] P).prod ((0 : V →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ V))
  have he : HasFDerivAt e L x :=
    (hasFDerivAt_const a x).prodMk ((hasFDerivAt_const z x).prodMk (hasFDerivAt_id x))
  have hcomp := hC.hasFDerivAt.comp x he
  have hz : fderiv ℝ (C ∘ e) x = 0 := by
    rw [show C ∘ e = Function.const V (C (a, (z, x))) from funext hConstant, fderiv_const]
    rfl
  rw [hcomp.fderiv] at hz
  exact DFunLike.congr_fun hz v

variable {n : ℕ} (S : SobolevData) (d : Domain n)
  {V Z P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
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

omit [FiniteDimensional ℝ V] in
/-- The actual centred derivative on a map direction reads its weighted raw
jet. The compact source-window variation vanishes in this direction. -/
theorem fderiv_polygonSpatialSection_center_map_ae
    {A : P × Z → Jet →L[ℝ] V} {C : P × Z → ℝ →L[ℝ] V}
    {U : Set (P × Z)} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hC : ContDiffOn ℝ ∞ C U) (a : P)
    (hq : (0, a) ∈ polygonSpatialRegion S d p F background read U)
    (hWindow : ∀ (v : W) (w : αₛ), fderiv ℝ C (a, background w) (0, read v w) = 0)
    (v : W) :
    polygonSurfaceLpEquiv S d p
      (fderiv ℝ (polygonSpatialSection S d p F background read window A C U
        hA.continuousOn hC.continuousOn) ((0, a) : X) ((v, 0) : X)) =ᵐ[ν] fun w ↦
      A (a, background w) (v.val w.val) := by
  have hzeroAmbient : (fun w : ℂ ↦ ((0 : W).val) w) =ᵐ[S.measure] (0 : ℂ → Jet) :=
    Lp.coeFn_zero _ _ _
  have hRestrict : S.measure.restrict d.surface ≪ S.measure :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hzeroSurface : (fun w : αₛ ↦ ((0 : W).val) w.val) =ᵐ[ν] (0 : αₛ → Jet) :=
    (ae_restrict_iff_subtype (measurableSet_polygonSurface d)).1 (hRestrict.ae_eq hzeroAmbient)
  filter_upwards [fderiv_polygonSpatialSection_surface_ae S d p F background read window
    hU hA hC (0, a) hq (v, 0), hzeroSurface] with w h₁ h₂
  have h₂' : ((0 : W).val) w.val = 0 := h₂
  simpa only [Prod.fst, Prod.snd, map_zero, zero_apply, add_zero,
    hWindow v w, h₂'] using h₁

/-- Every ordinary interior test is the image of the literal weighted
centred derivative, with its exact invertible left factor. -/
theorem exists_polygonSpatialSection_center_test
    (hS : S.Valid d) {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {A : P × Z → Jet →L[ℝ] V} {C : P × Z → ℝ →L[ℝ] V}
    {U : Set (P × Z)} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hC : ContDiffOn ℝ ∞ C U) (a : P)
    (hq : (0, a) ∈ polygonSpatialRegion S d p F background read U)
    (hWindow : ∀ (v : W) (w : αₛ), fderiv ℝ C (a, background w) (0, read v w) = 0)
    (J B : ℂ → V →L[ℝ] V) (hJ : ∀ w ∈ Floer.openDisc, J w * J w = -1)
    (hCoefficients : ∀ (w : ℂ) (hw : w ∈ Floer.openDisc),
      A (a, background ⟨w, DiscBoundaryExpansion.openDisc_subset_surface d hw⟩) =
        polygonTubePrincipal (polygonPartnerCoordinates S d d τ σ w) (J w) +
          (B w).comp (ContinuousLinearMap.fst ℝ V (V × V)))
    (φ : 𝓓(polygonInteriorOpens, V)) :
    ∃ v : X, fderiv ℝ (polygonSpatialSection S d p F background read window A C U
      hA.continuousOn hC.continuousOn) ((0, a) : X) v =ᵐ[S.measure] fun w ↦
      polygonInteriorPrincipalFactor S J w
        (fderiv ℝ (φ : ℂ → V) w 1 + J w (fderiv ℝ (φ : ℂ → V) w Complex.I) +
          polygonInteriorZeroth S J B w (φ w)) := by
  obtain ⟨v, hv⟩ := exists_polygonW1p_testJet (p := p) F hS polygonInteriorOpens subset_rfl φ
  let av := fderiv ℝ (polygonSpatialSection S d p F background read window A C U
    hA.continuousOn hC.continuousOn) ((0, a) : X) ((v, 0) : X)
  let rhs (w : ℂ) := polygonInteriorPrincipalFactor S J w
    (fderiv ℝ (φ : ℂ → V) w 1 + J w (fderiv ℝ (φ : ℂ → V) w Complex.I) +
      polygonInteriorZeroth S J B w (φ w))
  have hRestrict : S.measure.restrict d.surface ≪ S.measure :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hv' : (fun w : αₛ ↦ v.val w.val) =ᵐ[ν] fun w ↦ weightedJet S d (φ : ℂ → V) w.val :=
    (ae_restrict_iff_subtype (measurableSet_polygonSurface d)).1 (hRestrict.ae_eq hv)
  have ho : ∀ᵐ w : αₛ ∂ν, w.val ∈ Floer.openDisc := by
    have hh := ae_mem_polygonOpenDisc S
    rw [← measure_restrict_polygonSurface S d] at hh
    exact (ae_restrict_iff_subtype (measurableSet_polygonSurface d)).1 hh
  have h : polygonSurfaceLpEquiv S d p av =ᵐ[ν] fun w ↦ rhs w.val := by
    filter_upwards [fderiv_polygonSpatialSection_center_map_ae S d p F background read window
      hU hA hC a hq hWindow v, hv', ho] with w hval hjet hw
    rw [hval, hjet, hCoefficients w.val hw]
    exact polygonTubePrincipal_weightedJet_center hS hτ hσ J B (φ : ℂ → V) hw (hJ w.val hw)
  refine ⟨(v, 0), ?_⟩
  simpa only [LinearIsometryEquiv.symm_apply_apply, av, rhs] using
    polygonSurfaceLpEquiv_symm_ae S d p _ h

end JainFirst.NativeInterface
