module

public import JainFirst.NativeInterface.PolygonAffineZerothCoefficient
public import JainFirst.NativeInterface.PolygonCenteredCokernel
import all JainFirst.NativeInterface.Sobolev

/-! Actual compact interior tests of the original completed polygon
operator at any fixed Banach Hamiltonian parameter. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2700000

variable {n : ℕ} (S : SobolevData) (d : Domain n)
  {V Z P Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Fin (n + 1) → ℂ → Submodule ℝ V)
  (background : BoundedContinuousFunction ↥d.surface (Z × V))
  (read : (↥(PolygonW1p S d F p)) →L[ℝ] BoundedContinuousFunction ↥d.surface (Z × V))
  (window : Lp ℝ p (polygonSurfaceMeasure S d))

local notation "W" => (PolygonW1p S d F p)
local notation "X" => (↥W × P)
local notation "αₛ" => (Subtype (fun w : ℂ ↦ w ∈ d.surface))
local notation "ν" => polygonSurfaceMeasure S d
local notation "Jet" => (V × V × V)

theorem exists_polygonAffineParameterSection_center_test
    (hS : S.Valid d) {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {A : P × (Z × V) → Jet →L[ℝ] V} {C : P × (Z × V) → ℝ →L[ℝ] V}
    {H : P × (Z × V) → Y →L[ℝ] (ℝ →L[ℝ] V)}
    {U : Set (P × (Z × V))} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hC : ContDiffOn ℝ ∞ C U) (hH : ContDiffOn ℝ ∞ H U) (a : P) (param : Y)
    (hCenter : (0,a) ∈ polygonSpatialRegion S d p F background read U)
    (hWindow : ∀ (v : W) (w : αₛ), fderiv ℝ C (a, background w) (0,read v w) = 0)
    (χ : ℂ → ℝ) (hχ : (window : αₛ → ℝ) =ᵐ[ν] fun w ↦ S.weight w.val * χ w.val)
    (J B C₁ : ℂ → V →L[ℝ] V) (hJ : ∀ w ∈ Floer.openDisc, J w * J w = -1)
    (hCoeff : ∀ (w : ℂ) (hw : w ∈ Floer.openDisc),
      A (a,background ⟨w,DiscBoundaryExpansion.openDisc_subset_surface d hw⟩) =
        polygonTubePrincipal (polygonPartnerCoordinates S d d τ σ w) (J w) +
          (B w).comp (ContinuousLinearMap.fst ℝ V (V × V)))
    (hParamCoeff : ∀ (w : ℂ) (hw : w ∈ Floer.openDisc),
      C₁ w = polygonAffineFibreCoefficient H param
        (a,background ⟨w,DiscBoundaryExpansion.openDisc_subset_surface d hw⟩))
    (hRead : ∀ (φ : 𝓓(polygonInteriorOpens, V)) (v : W),
      (v.val : ℂ → Jet) =ᵐ[S.measure] weightedJet S d (φ : ℂ → V) →
      ∀ w : αₛ, read v w = (0, φ w.val))
    (φ : 𝓓(polygonInteriorOpens, V)) :
    ∃ v : X, fderiv ℝ (fun b ↦ polygonAffineParameterSection S d p F background read window
        hH.continuousOn (polygonSpatialSection S d p F background read window
          A C U hA.continuousOn hC.continuousOn) (param,b)) ((0,a) : X) v
      =ᵐ[S.measure] fun w ↦ polygonInteriorPrincipalFactor S J w
        (fderiv ℝ (φ : ℂ → V) w 1 + J w (fderiv ℝ (φ : ℂ → V) w Complex.I) +
          polygonInteriorZeroth S J (fun z ↦ B z + χ z • C₁ z) w (φ w)) := by
  obtain ⟨v, hv⟩ := exists_polygonW1p_testJet (p := p) F hS polygonInteriorOpens subset_rfl φ
  let F₀ := polygonSpatialSection S d p F background read window A C U hA.continuousOn hC.continuousOn
  let K := polygonParameterOperator S d p F background read window H U hH.continuousOn
  let D₀ := fderiv ℝ F₀ ((0,a) : X) ((v,0) : X)
  let DK := fderiv ℝ K ((0,a) : X) ((v,0) : X) param
  have ho' := (isOpen_polygonSpatialRegion S d p F background read hU).mem_nhds hCenter
  have hCD : ContDiffWithinAt ℝ ∞ F₀ (polygonSpatialRegion S d p F background read U) ((0,a) : X) :=
    (contDiffOn_polygonSpatialSection S d p F background read window hU hA hC) _ hCenter
  have hD₀ : DifferentiableAt ℝ F₀ ((0,a) : X) := (hCD.contDiffAt ho').differentiableAt (by simp)
  have h := hasFDerivAt_polygonAffineParameterSection_state S d p F background read window
    hU hH F₀ param (0,a) hCenter hD₀.hasFDerivAt
  have hSum := DFunLike.congr_fun h.fderiv ((v,0) : X)
  change _ = D₀ + DK at hSum
  have hRestrict : S.measure.restrict d.surface ≪ S.measure :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hv' : (fun w : αₛ ↦ v.val w.val) =ᵐ[ν] fun w ↦ weightedJet S d (φ : ℂ → V) w.val :=
    (ae_restrict_iff_subtype (measurableSet_polygonSurface d)).1 (hRestrict.ae_eq hv)
  have ho : ∀ᵐ w : αₛ ∂ν, w.val ∈ Floer.openDisc := by
    have hh := ae_mem_polygonOpenDisc S
    rw [← measure_restrict_polygonSurface S d] at hh
    exact (ae_restrict_iff_subtype (measurableSet_polygonSurface d)).1 hh
  let R (z : ℂ) := B z + χ z • C₁ z
  let g (z : ℂ) := polygonInteriorPrincipalFactor S J z
    (fderiv ℝ (φ : ℂ → V) z 1 + J z (fderiv ℝ (φ : ℂ → V) z Complex.I) +
      polygonInteriorZeroth S J R z (φ z))
  have hm : polygonSurfaceLpEquiv S d p (D₀ + DK) =ᵐ[ν] fun w ↦ g w.val := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (polygonSurfaceLpEquiv S d p D₀) (polygonSurfaceLpEquiv S d p DK),
      fderiv_polygonSpatialSection_center_map_ae S d p F background read window hU hA hC a hCenter hWindow v,
      fderiv_polygonParameterOperator_center_map_ae S d p F background read window χ hχ hU hH a hCenter
        v param (φ : ℂ → V) (hRead φ v hv), hv', ho] with w hadd h₀ hK hwjet hw
    rw [hadd, Pi.add_apply]
    rw [h₀, hK, hwjet, hCoeff w.val hw, ← hParamCoeff w.val hw]
    unfold g
    rw [← polygonTubePrincipal_weightedJet_center hS hτ hσ J R (φ : ℂ → V) hw (hJ w.val hw)]
    have he : (ContinuousLinearMap.fst ℝ V (V × V)) (weightedJet S d (φ : ℂ → V) w.val) =
        S.weight w.val • φ w.val := by
      rw [weightedJet]
      rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, R, smul_apply, he, map_smul]
    rw [smul_add, add_assoc]
  refine ⟨(v,0),?_⟩
  rw [hSum]
  simpa only [LinearIsometryEquiv.symm_apply_apply, g, R] using polygonSurfaceLpEquiv_symm_ae S d p _ hm

end JainFirst.NativeInterface
