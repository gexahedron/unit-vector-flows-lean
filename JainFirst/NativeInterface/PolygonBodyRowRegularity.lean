module

public import JainFirst.NativeInterface.PolygonBodyJetIntertwining
import all JainFirst.NativeInterface.PolygonBoundaryBodyJets
import all JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Floer.Strip
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Compact-window coefficient regularity for the actual body
commutators and their zero-order parts. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set
open scoped ContDiff

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer V2 StripGluing.Sobolev
open JainFirst.Native.StripAnalysis (stripCRJetCoefficient)
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "End" V:max => (V →L[ℝ] V)
local notation "Jet" V:max => (V × V × V)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {d : Domain n} {S : SobolevData}

theorem contDiffOn_polygonPartnerCoordinates_center (hS : S.Valid d)
    {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface) :
    ContDiffOn ℝ ∞ (polygonPartnerCoordinates S d d τ σ) d.surface := by
  have hInv := (S.contDiffOn_sourceFrame hS).clm_inverse (fun z hz ↦ S.sourceFrame_isInvertible hS hz)
  have h := hInv.clm_apply
    (contDiffOn_const.mul hS.1 : ContDiffOn ℝ ∞ (fun z ↦ Complex.I * S.first z) d.surface)
  apply h.congr
  intro z hz
  rw [← sourceFrame_polygonPartnerCoordinates_center hS hτ hσ hz,
    (S.sourceFrame_isInvertible hS hz).inverse_apply_self]

theorem contDiffOn_nativeBodyJetRow_center (hS : S.Valid d)
    {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {J T : ℂ → End V} (hJ : ContDiffOn ℝ ∞ J d.surface) (hT : ContDiffOn ℝ ∞ T d.surface) :
    ContDiffOn ℝ ∞ (fun z ↦ nativeBodyJetRow (polygonPartnerCoordinates S d d τ σ z) (J z) (T z))
      d.surface := by
  exact (contDiff_polygonTubePrincipal.comp_contDiffOn
    ((contDiffOn_polygonPartnerCoordinates_center hS hτ hσ).prodMk hJ)).add
      (hT.clm_comp contDiffOn_const)

/-- The read error is the full fibre product rule and the two lower-order
coefficients, scaled by the original growing weight. -/
def bodyReadValueError (S : SobolevData) (J : ℂ → End V) (z c : ℂ)
    (A A₁ A₂ : V →L[ℝ] W) (J₀ B₀ : End W) (T : End V) : V →L[ℝ] W :=
  (S.weight z)⁻¹ • (A₁ + J₀.comp A₂ + B₀.comp A) - (bodyTargetReadFactor S J z c A).comp T

theorem contDiffOn_bodyReadValueError [FiniteDimensional ℝ V]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    (hS : S.Valid d) {J T : ℂ → End V}
    (hJ : ContDiffOn ℝ ∞ J d.surface) (hJ₂ : ∀ z ∈ d.surface, J z * J z = -1)
    (hT : ContDiffOn ℝ ∞ T d.surface)
    {g : X → ℂ} (hg : ContDiffOn ℝ ∞ g U) (hgd : MapsTo g U d.surface)
    {c : X → ℂ} (hc : ContDiffOn ℝ ∞ c U)
    {A A₁ A₂ : X → V →L[ℝ] W} (hA : ContDiffOn ℝ ∞ A U)
    (hA₁ : ContDiffOn ℝ ∞ A₁ U) (hA₂ : ContDiffOn ℝ ∞ A₂ U) (J₀ B₀ : End W) :
    ContDiffOn ℝ ∞ (fun q ↦ bodyReadValueError S J (g q) (c q) (A q) (A₁ q) (A₂ q) J₀ B₀ (T (g q))) U :=
  (((hS.2.2.1.comp hg hgd).inv (fun q hq ↦ (hS.2.2.2.2.2 (g q) (hgd hq)).1.ne')).smul
    ((hA₁.add (contDiffOn_const.clm_comp hA₂)).add (contDiffOn_const.clm_comp hA))).sub
      ((contDiffOn_bodyTargetReadFactor hS hJ hJ₂ hg hgd hc hA).clm_comp (hT.comp hg hgd))

theorem bodyReadValueError_zero (S : SobolevData) (J : ℂ → End V) (z c : ℂ)
    (J₀ B₀ : End W) (T : End V) :
    bodyReadValueError S J z c 0 0 0 J₀ B₀ T = (0 : V →L[ℝ] W) := by
  simp [bodyReadValueError,bodyTargetReadFactor]

namespace InteriorPatch

variable (P : InteriorPatch)

theorem targetReadFactor_contDiffOn [FiniteDimensional ℝ V] (hS : S.Valid d)
    {J : ℂ → End V} (hJ : ContDiffOn ℝ ∞ J d.surface)
    (hJ₂ : ∀ z ∈ d.surface, J z * J z = -1)
    (A : Point → V →L[ℝ] W) (hA : ContDiff ℝ ∞ A) :
    ContDiffOn ℝ ∞ (fun q ↦ bodyTargetReadFactor S J (P.chart q) 1 (A q))
      (P.chart.symm '' P.physicalClosure) := by
  apply contDiffOn_bodyTargetReadFactor hS hJ hJ₂ P.chart_contDiff.contDiffOn
    _ contDiffOn_const hA.contDiffOn
  rintro _ ⟨z,hz,rfl⟩
  rw [P.chart.apply_symm_apply]
  exact P.physicalClosure_subset_surface d hz

theorem targetWriteFactor_contDiffOn (hS : S.Valid d)
    {J : ℂ → End V} (hJ : ContDiffOn ℝ ∞ J d.surface)
    (B : Point → W →L[ℝ] V) (hB : ContDiff ℝ ∞ B) :
    ContDiffOn ℝ ∞ (fun z ↦ bodyTargetWriteFactor S J z 1 (B (P.chart.symm z))) P.physicalClosure :=
  contDiffOn_bodyTargetWriteFactor hS hJ contDiffOn_id
    (fun _ hz ↦ P.physicalClosure_subset_surface d hz)
    (contDiffOn_const (c := (1 : ℂ))) (fun _ _ ↦ one_ne_zero)
    (hB.comp P.chart_symm_contDiff).contDiffOn

theorem writeJetCoefficient_continuousOn [FiniteDimensional ℝ V] (hS : S.Valid d)
    (B : Point → W →L[ℝ] V) (hB : ContDiff ℝ ∞ B) :
    ContinuousOn (fun z ↦ (weightedFromModel (V := V) S z).comp
      (stripFibreJetField B (P.chart.symm z))) P.physicalClosure := by
  have h := JainFirst.Native.Slice.Block.continuousOn_stripFibreJetField B
    ((hB.of_le (by simp)).contDiffOn (s := openStrip))
  have hMap : MapsTo P.chart.symm P.physicalClosure openStrip := by
    intro z hz
    have hNorm : ‖z-P.center‖ ≤ P.radius := by
      simpa only [physicalClosure,mem_closedBall,dist_eq_norm] using hz
    have hIm := abs_le.mp ((Complex.abs_im_le_norm (z-P.center)).trans hNorm)
    change (P.chart.symm z).2 ∈ Ioo (0 : ℝ) 1
    rw [P.chart_symm_apply,Prod.snd_add,Complex.equivRealProdCLM_apply]
    change 0 < (z-P.center).im + 1/2 ∧ (z-P.center).im + 1/2 < 1
    exact ⟨by linarith [P.radius_lt_half,hIm.1],by linarith [P.radius_lt_half,hIm.2]⟩
  exact ((continuousOn_weightedFromModel hS).mono (P.physicalClosure_subset_surface d)).clm_comp
    (h.comp P.chart.symm.continuous.continuousOn hMap)

end InteriorPatch

namespace BoundaryPatch

variable {i : Fin (n+1)} (P : BoundaryPatch d i)

theorem targetReadFactor_contDiffOn [FiniteDimensional ℝ V] (hS : S.Valid d)
    {J : ℂ → End V} (hJ : ContDiffOn ℝ ∞ J d.surface)
    (hJ₂ : ∀ z ∈ d.surface, J z * J z = -1)
    (A : Point → V →L[ℝ] W) (hA : ContDiffOn ℝ ∞ A closedStrip) :
    ContDiffOn ℝ ∞ (fun q ↦ bodyTargetReadFactor S J (P.chart q) (P.chartDilation q) (A q))
      P.modelCompact :=
  contDiffOn_bodyTargetReadFactor hS hJ hJ₂ (P.chart_and_derivative_contDiffOn).1
    P.chart_mapsTo_compactSurface P.chartDilation_contDiffOn (hA.mono inter_subset_right)

theorem targetWriteFactor_contDiffOn (hS : S.Valid d)
    {J : ℂ → End V} (hJ : ContDiffOn ℝ ∞ J d.surface)
    (B : Point → W →L[ℝ] V) (hB : ContDiffOn ℝ ∞ B closedStrip) :
    ContDiffOn ℝ ∞ (fun z ↦ bodyTargetWriteFactor S J z (P.chartDilation (P.inverse z)) (B (P.inverse z)))
      P.physicalCompact := by
  have hZ := (P.inverse_and_derivative_contDiffOn).1
  exact contDiffOn_bodyTargetWriteFactor hS hJ contDiffOn_id
    (fun _ hz ↦ P.physicalCompact_subset_surface hz)
    (P.chartDilation_contDiffOn.comp hZ P.inverse_mapsTo_modelCompact)
    (fun z hz ↦ P.chartDilation_ne_zero_on_compact (P.inverse_mapsTo_modelCompact hz))
    (hB.comp hZ P.inverse_mapsTo_closedStrip_compact)

theorem writeJetCoefficient_contDiffOn [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hS : S.Valid d) (B : Point → W →L[ℝ] V) (hB : ContDiffOn ℝ ∞ B closedStrip) :
    ContDiffOn ℝ ∞ (P.writeJetCoefficient (S := S) B) P.physicalCompact := by
  obtain ⟨he,hDe⟩ := P.inverse_and_derivative_contDiffOn
  have hAxes : ContDiffOn ℝ ∞ (fun z ↦ weightedAxes (V := V) S z
      (fderiv ℝ P.inverse z)) P.physicalCompact := by
    apply contDiffOn_clm_apply.2
    intro j
    simp only [weightedAxes_apply]
    exact (hS.2.2.1.mono P.physicalCompact_subset_surface).fun_smul
      (contDiffOn_const.prodMk (((jetDerivativeL j).contDiff.comp_contDiffOn
        (hDe.clm_apply (hS.1.mono P.physicalCompact_subset_surface))).prodMk
        ((jetDerivativeL j).contDiff.comp_contDiffOn
          (hDe.clm_apply (hS.2.1.mono P.physicalCompact_subset_surface)))))
  exact hAxes.clm_comp ((contDiffOn_withinFibreJetField hB).comp he P.inverse_mapsTo_closedStrip_compact)

end BoundaryPatch

end JainFirst.NativeInterface.PolygonBodyLocalization
