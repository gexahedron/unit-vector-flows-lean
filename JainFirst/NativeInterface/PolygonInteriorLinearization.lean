module

public import JainFirst.NativeInterface.PolygonTubeResidual
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! Conversion of the true weighted cylindrical linearization to the
ordinary interior Cauchy–Riemann principal part. -/

@[expose] public noncomputable section

open Complex Filter Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} {d : Domain n} {S : SobolevData}

/-- The exact left factor converting the ordinary CR expression into the
weighted native equation in the first cylindrical source direction. -/
def polygonInteriorPrincipalFactor (S : SobolevData) (J : ℂ → V →L[ℝ] V) (w : ℂ) : V →L[ℝ] V :=
  S.weight w • ((Complex.I * S.first w).re • ContinuousLinearMap.id ℝ V -
    (Complex.I * S.first w).im • J w)

/-- Smooth lower order coefficient after removing the native principal factor. -/
def polygonInteriorZeroth (S : SobolevData) (J B : ℂ → V →L[ℝ] V) (w : ℂ) : V →L[ℝ] V :=
  (polygonInteriorPrincipalFactor S J w).inverse.comp (S.weight w • B w)

omit [FiniteDimensional ℝ V] in
theorem contDiffOn_polygonInteriorPrincipalFactor (hS : S.Valid d)
    {J : ℂ → V →L[ℝ] V} (hJ : ContDiffOn ℝ ∞ J Floer.openDisc) :
    ContDiffOn ℝ ∞ (polygonInteriorPrincipalFactor S J) Floer.openDisc := by
  have hsub := DiscBoundaryExpansion.openDisc_subset_surface d
  have hfirst : ContDiffOn ℝ ∞ S.first Floer.openDisc := hS.1.mono hsub
  have hsource : ContDiffOn ℝ ∞ (fun w ↦ Complex.I * S.first w) Floer.openDisc :=
    contDiffOn_const.mul hfirst
  exact (hS.2.2.1.mono hsub).smul
    (((Complex.reCLM.contDiff.comp_contDiffOn hsource).smul contDiffOn_const).sub
      ((Complex.imCLM.contDiff.comp_contDiffOn hsource).smul hJ))

theorem polygonInteriorPrincipalFactor_isInvertible (hS : S.Valid d)
    {J : ℂ → V →L[ℝ] V} {w : ℂ} (hw : w ∈ d.surface) (hJ : J w * J w = -1) :
    (polygonInteriorPrincipalFactor S J w).IsInvertible := by
  have hJ' (v : V) : J w (J w v) = -v := by
    have h := DFunLike.congr_fun hJ v
    simpa only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] using h
  have hn : Complex.I * S.first w ≠ 0 := mul_ne_zero Complex.I_ne_zero (S.first_ne_zero_of_valid hS hw)
  have hLi := Floer.crDirectionChange_injective (J w).toLinearMap hJ' hn
  have hwt := (hS.2.2.2.2.2 w hw).1.ne'
  let L := polygonInteriorPrincipalFactor S J w
  have hi : Function.Injective L.toLinearMap := by
    intro x y h
    apply hLi
    apply (smul_right_injective V hwt)
    exact h
  let e := LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

theorem contDiffOn_polygonInteriorZeroth (hS : S.Valid d)
    {J B : ℂ → V →L[ℝ] V} (hJ : ContDiffOn ℝ ∞ J Floer.openDisc)
    (hB : ContDiffOn ℝ ∞ B Floer.openDisc) (hJ2 : ∀ w ∈ Floer.openDisc, J w * J w = -1) :
    ContDiffOn ℝ ∞ (polygonInteriorZeroth S J B) Floer.openDisc := by
  have hsub := DiscBoundaryExpansion.openDisc_subset_surface d
  exact ((contDiffOn_polygonInteriorPrincipalFactor hS hJ).clm_inverse fun w hw ↦
    polygonInteriorPrincipalFactor_isInvertible hS (hsub hw) (hJ2 w hw)).clm_comp
    ((hS.2.2.1.mono hsub).smul hB)

omit [FiniteDimensional ℝ V] in
private theorem polygonComplexLine_apply (D : ℂ →L[ℝ] V) (a : ℂ) :
    D a = a.re • D 1 + a.im • D Complex.I := by
  have ha : a.re • (1 : ℂ) + a.im • Complex.I = a := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [← map_smul, ← map_smul, ← map_add, ha]

omit [FiniteDimensional ℝ V] in
/-- The physical central differential keeps the prescribed cylindrical weight,
while its principal part becomes the ordinary real-coordinate CR operator. -/
theorem polygonInteriorPrincipalFactor_apply (S : SobolevData)
    (J : ℂ → V →L[ℝ] V) (w : ℂ) (D : ℂ →L[ℝ] V) (hJ : J w * J w = -1) :
    polygonInteriorPrincipalFactor S J w (D 1 + J w (D Complex.I)) =
      S.weight w • (D (Complex.I * S.first w) - J w (D (S.first w))) := by
  have hJ' (v : V) : J w (J w v) = -v := by
    have h := DFunLike.congr_fun hJ v
    simpa only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] using h
  rw [polygonInteriorPrincipalFactor, smul_apply]
  congr 1
  rw [polygonComplexLine_apply D (Complex.I * S.first w), polygonComplexLine_apply D (S.first w)]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add,
    map_add, map_smul, hJ']
  module

/-- At the marked center both actual source identifications have identity
differential. Their partner is the real-coordinate expression for (I a). -/
theorem sourceFrame_polygonPartnerCoordinates_center (hS : S.Valid d) {τ σ : ℂ → ℂ}
    (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface) {w : ℂ} (hw : w ∈ d.surface) :
    S.sourceFrame w (polygonPartnerCoordinates S d d τ σ w) = Complex.I * S.first w := by
  have hu := d.uniqueDiffOn_surface w hw
  have ht : τ w = w := hτ hw
  rw [sourceFrame_polygonPartnerCoordinates hS τ σ hw, polygonSourceDirection, ht,
    fderivWithin_congr' hτ hw, fderivWithin_congr' hσ hw, fderivWithin_id hu]
  rfl

/-- Exact normalization on any actual smooth test jet at the marked center. -/
theorem polygonTubePrincipal_weightedJet_center (hS : S.Valid d)
    {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    (J B : ℂ → V →L[ℝ] V) (ξ : ℂ → V) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hJ : J w * J w = -1) :
    (polygonTubePrincipal (polygonPartnerCoordinates S d d τ σ w) (J w) +
        (B w).comp (ContinuousLinearMap.fst ℝ V (V × V))) (weightedJet S d ξ w) =
      polygonInteriorPrincipalFactor S J w (fderiv ℝ ξ w 1 + J w (fderiv ℝ ξ w Complex.I) +
        polygonInteriorZeroth S J B w (ξ w)) := by
  let a := polygonPartnerCoordinates S d d τ σ w
  let D := fderiv ℝ ξ w
  have hwd := DiscBoundaryExpansion.openDisc_subset_surface d hw
  have hn := mem_of_superset (Metric.isOpen_ball.mem_nhds hw)
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hp := congrArg D (sourceFrame_polygonPartnerCoordinates_center hS hτ hσ hwd)
  rw [SobolevData.sourceFrame_apply, map_add, map_smul, map_smul] at hp
  have hz : polygonInteriorPrincipalFactor S J w (polygonInteriorZeroth S J B w (ξ w)) =
      S.weight w • B w (ξ w) :=
    (polygonInteriorPrincipalFactor_isInvertible hS hwd hJ).self_apply_inverse _
  rw [weightedJet, fderivWithin_of_mem_nhds hn, map_smul, add_apply, ContinuousLinearMap.comp_apply]
  change S.weight w • (polygonTubePrincipal a (J w) (ξ w, D (S.first w), D (S.second w)) + B w (ξ w)) =
    polygonInteriorPrincipalFactor S J w (D 1 + J w (D Complex.I) + polygonInteriorZeroth S J B w (ξ w))
  rw [map_add, polygonInteriorPrincipalFactor_apply S J w D hJ, hz, polygonTubePrincipal_apply]
  rw [← smul_add, ← hp]
  congr 1
  abel

end JainFirst.NativeInterface
