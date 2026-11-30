module

public import JainFirst.NativeInterface.PolygonMeasureDensity
public import JainFirst.StripLpCokernel
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! Interior adjoint regularity and continuation for the original weighted
polygon equation. The positive cylinder density and the actual left
principal factor are transferred to the adjoint covector. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

namespace JainFirst.NativeInterface

open JainFirst.UREG

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

@[expose] def polygonInteriorOpens : Opens ℂ := ⟨Floer.openDisc, Metric.isOpen_ball⟩

private def polygonInteriorVolume : Measure ℂ := volume.restrict Floer.openDisc

local notation "Disc" => polygonInteriorOpens
local notation "ν" => polygonInteriorVolume

/-- The covector against ordinary interior area when the actual weighted
operator has the specified left factor. -/
def polygonAdjointDensity (S : SobolevData) (L : ℂ → V →L[ℝ] V)
    (η : ℂ → V →L[ℝ] ℝ) (w : ℂ) : V →L[ℝ] ℝ :=
  (S.density w).toReal • (η w).comp (L w)

/-- A cokernel functional in the literal weighted polygon target has a continuous
representative. Vanishing of this representative on any nonempty open
interior set forces the same actual functional to vanish. -/
theorem exists_polygonContinuousCokernel (hS : S.Valid d)
    (A : X →L[ℝ] PolygonLp (V := V) S p)
    {J T L : ℂ → V →L[ℝ] V}
    (hJ : ContDiffOn ℝ 3 J Floer.openDisc) (hT : ContDiffOn ℝ 2 T Floer.openDisc)
    (hJ2 : ∀ w ∈ Floer.openDisc, J w * J w = -1)
    (hL : ContDiffOn ℝ 1 L Floer.openDisc)
    (hLi : ∀ w ∈ Floer.openDisc, (L w).IsInvertible)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Disc, V), ∃ v : X,
      A v =ᵐ[S.measure] fun w ↦ L w
        (fderiv ℝ (φ : ℂ → V) w 1 + J w (fderiv ℝ (φ : ℂ → V) w Complex.I) + T w (φ w)))
    (ℓ : PolygonLp (V := V) S p →L[ℝ] ℝ) (hℓ : ∀ v, ℓ (A v) = 0) :
    ∃ η : ℂ → V →L[ℝ] ℝ, ContinuousOn η Floer.openDisc ∧ MemLp η q S.measure ∧
      (∀ y : PolygonLp (V := V) S p, ℓ y = ∫ w, η w (y w) ∂S.measure) ∧
      ∀ U : Set ℂ, IsOpen U → U.Nonempty → U ⊆ Floer.openDisc → EqOn η 0 U → ℓ = 0 := by
  let : SigmaFinite S.measure := sigmaFinite_polygonMeasure hS
  obtain ⟨η₀, hη₀, hrep⟩ := exists_memLp_dual_representative (q := q) hp hpt ℓ
  let ζ := polygonAdjointDensity S L η₀
  let D (φ : 𝓓(Disc, V)) (w : ℂ) : V :=
    fderiv ℝ (φ : ℂ → V) w 1 + J w (fderiv ℝ (φ : ℂ → V) w Complex.I) + T w (φ w)
  have hDensity : ContinuousOn (fun w ↦ (S.density w).toReal) Floer.openDisc :=
    hS.2.2.2.1.continuousOn.mono (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hpositive (w : ℂ) (hw : w ∈ Floer.openDisc) : 0 < (S.density w).toReal := by
    have h := (hS.2.2.2.2.2 w (DiscBoundaryExpansion.openDisc_subset_surface d hw)).2
    exact ENNReal.toReal_pos h.1.ne' h.2.1.ne
  have hloc : MemLpLoc q Floer.openDisc ζ :=
    ((memLp_polygonMeasure_memLpLoc hS hη₀).clm_comp_continuousOn hL.continuousOn).continuousOn_smul
      hDensity
  have hWeak (φ : 𝓓(Disc, V)) : ∫ w, ζ w (D φ w) = 0 := by
    obtain ⟨v, htestv⟩ := htest φ
    have hzero (w : ℂ) (hw : w ∉ Floer.openDisc) : D φ w = 0 := by
      have hn : w ∉ tsupport (φ : ℂ → V) := fun h ↦ hw (φ.tsupport_subset h)
      simp [D, fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn]
    calc
      _ = ∫ w in Floer.openDisc, ζ w (D φ w) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
          rw [hzero w hw, map_zero]).symm
      _ = ∫ w, η₀ w (L w (D φ w)) ∂S.measure := by
        rw [integral_polygonMeasure_eq hS]
        apply integral_congr_ae
        exact ae_of_all _ fun w ↦ by
          simp only [ζ, polygonAdjointDensity, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      _ = ℓ (A v) := (integral_congr_ae
        (htestv.mono fun w hw ↦ congrArg (η₀ w) hw.symm)).trans (hrep _).symm
      _ = 0 := hℓ v
  obtain ⟨g, hg, hzg⟩ := exists_continuousOn_covector_annihilator_of_one_lt
    (Ω := Disc) (hJ.of_le (by norm_num)) (hT.of_le (by norm_num)) hJ2 hq hqt hloc hWeak
  let η (w : ℂ) : V →L[ℝ] ℝ := ((S.density w).toReal)⁻¹ • (g w).comp (L w).inverse
  have hη : ContinuousOn η Floer.openDisc :=
    (hDensity.inv₀ (fun w hw ↦ (hpositive w hw).ne')).smul
      (hg.clm_comp (hL.clm_inverse hLi).continuousOn)
  have hηDisc : η₀ =ᵐ[ν] η := by
    filter_upwards [hzg, ae_restrict_mem (Metric.isOpen_ball.measurableSet :
      MeasurableSet Floer.openDisc)] with w hw hwΩ
    change η₀ w = ((S.density w).toReal)⁻¹ • (g w).comp (L w).inverse
    rw [← hw]
    apply ContinuousLinearMap.ext
    intro a
    simp only [ζ, polygonAdjointDensity, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      (hLi w hwΩ).self_apply_inverse]
    rw [← mul_assoc, inv_mul_cancel₀ (hpositive w hwΩ).ne', one_mul]
  have hηMeasure := (polygonMeasure_absolutelyContinuous_disc S).ae_eq hηDisc
  have hrepr (a : PolygonLp (V := V) S p) : ℓ a = ∫ w, η w (a w) ∂S.measure :=
    (hrep a).trans (integral_congr_ae (hηMeasure.mono fun w hw ↦
      congrArg (fun L : V →L[ℝ] ℝ ↦ L (a w)) hw))
  refine ⟨η, hη, hη₀.ae_eq hηMeasure, hrepr, fun U hU hUne hUΩ hZero ↦ ?_⟩
  have hζzero : ζ =ᵐ[volume.restrict U] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUΩ hηDisc,
      ae_restrict_mem hU.measurableSet] with w hηw hw
    have hz : η w = 0 := hZero hw
    simp only [ζ, polygonAdjointDensity, hηw, hz, ContinuousLinearMap.zero_comp, smul_zero, Pi.zero_apply]
  have hΩc : IsPreconnected Floer.openDisc := (convex_ball (0 : ℂ) 1).isPreconnected
  have hζU := ae_zero_of_covector_annihilator_on_open (Ω := Disc) hΩc hJ hT hJ2 hq hqt
    hloc hWeak hU hUne hUΩ hζzero
  have hηzero : η =ᵐ[S.measure] 0 := by
    have hgZero := (polygonMeasure_absolutelyContinuous_disc S).ae_eq (hzg.symm.trans hζU)
    filter_upwards [hgZero] with w hw
    simp only [η, hw, Pi.zero_apply, ContinuousLinearMap.zero_comp, smul_zero]
  ext y
  rw [hrepr y]
  have hpzero : (fun w ↦ η w (y w)) =ᵐ[S.measure] 0 := by
    filter_upwards [hηzero] with w hw
    simp [hw]
  rw [integral_congr_ae hpzero]
  simp

end JainFirst.NativeInterface
