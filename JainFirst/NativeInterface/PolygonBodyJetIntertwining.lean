module

public import JainFirst.NativeInterface.PolygonBodyPrincipal
public import JainFirst.NativeInterface.PolygonBodyConformalCharts
public import JainFirst.NativeInterface.PolygonInteriorSobolevWrite

/-! The two literal body read and write coefficients intertwine the
actually centered polygon operator with its constant strip model, up to
zeroth-order values. -/

@[expose] public noncomputable section

open Complex Filter Function Set
open scoped ContDiff

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer V2 StripGluing.Sobolev
open JainFirst.Native.StripAnalysis (stripCRJetCoefficient)
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "Point" => (ℝ × ℝ)
local notation "End" V:max => (V →L[ℝ] V)
local notation "Jet" V:max => (V × V × V)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {d : Domain n} {S : SobolevData}

namespace InteriorPatch

variable (P : InteriorPatch)

/-- The full interior read is the actual closed-strip fibre product rule
applied to the Euclidean jet in the translated coordinates. -/
def readJetCoefficient (A : Point → V →L[ℝ] W) (q : Point) : Jet V →L[ℝ] Jet W :=
  (stripFibreJetField A q).comp ((modelAxes (V := V)).comp
    (polygonEuclideanJetCoefficient S (P.chart q)))

theorem readJetCoefficient_row [FiniteDimensional ℝ V] (hS : S.Valid d)
    {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {q : Point} (hq : q ∈ P.model) {J : ℂ → End V}
    (hJ : J (P.chart q) * J (P.chart q) = -1)
    (A : Point → V →L[ℝ] W) (J₀ B₀ : End W) (T : End V)
    (hA : ∀ v, J₀ (A q v) = A q (J (P.chart q) v)) (v : Jet V) :
    let z := P.chart q
    let R := bodyTargetReadFactor S J z 1 (A q)
    let N := nativeBodyJetRow (polygonPartnerCoordinates S d d τ σ z) (J z) T
    stripCRJetCoefficient J₀ B₀ (P.readJetCoefficient (S := S) A q v) =
      R (N v) + ((S.weight z)⁻¹ •
        (fderiv ℝ A q (1,0) + J₀.comp (fderiv ℝ A q (0,1)) + B₀.comp (A q)) - R.comp T) v.1 := by
  have hz : P.chart q ∈ d.surface :=
    P.physicalClosure_subset_surface d (P.physical_subset_closure hq)
  simpa only [readJetCoefficient,ContinuousLinearMap.comp_apply,modelAxes_apply,
    stripFibreJetField_apply,nativeBodyJetRow_apply,mul_one] using
    (bodyTargetReadFactor_row hS hτ hσ hz hJ 1 (A q)
      (fderiv ℝ A q (1,0)) (fderiv ℝ A q (0,1)) J₀ B₀ T hA v)

/-- Insertion in the same translated patch preserves the principal symbol
with reciprocal source dilation one. Its error sees only the model value. -/
theorem writeJetCoefficient_row_difference (hS : S.Valid d)
    {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {z : ℂ} (hz : z ∈ P.physical) {J : ℂ → End V} (hJ : J z * J z = -1)
    (B : Point → W →L[ℝ] V) {J₀ : End W} (hJ₀ : J₀ * J₀ = -1) (B₀ : End W) (T : End V)
    (hB : ∀ v, J z (B (P.chart.symm z) v) = B (P.chart.symm z) (J₀ v)) :
    let q := P.chart.symm z
    let Wjet := (weightedFromModel (V := V) S z).comp (stripFibreJetField B q)
    let N := nativeBodyJetRow (polygonPartnerCoordinates S d d τ σ z) (J z) T
    let R := bodyTargetWriteFactor S J z 1 (B q)
    let E := N.comp Wjet - R.comp (stripCRJetCoefficient J₀ B₀)
    ∀ v, E v = (E.comp bodyJetValueInclusion) v.1 := by
  have hzS := P.physicalClosure_subset_surface d (P.physical_subset_closure hz)
  apply bodyTargetWriteFactor_difference_eq_value hS hτ hσ hzS hJ
    1 (fderiv ℝ P.chart.symm z) (fun a ↦ by simp only [P.inverse_fderiv_apply, inv_one,mul_one])
    (B (P.chart.symm z)) hJ₀ hB B₀ T
  intro s t
  simp only [weightedFromModel_apply,ContinuousLinearMap.comp_apply,stripFibreJetField_apply,
    map_zero,add_zero,P.inverse_fderiv_apply]

end InteriorPatch

namespace BoundaryPatch

variable {i : Fin (n+1)} (P : BoundaryPatch d i)

/-- The same exact two-direction principal transport occurs along the
actual Cayley patch, including its model boundary. -/
theorem readJetCoefficient_row [FiniteDimensional ℝ V] (hS : S.Valid d)
    {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {q : Point} (hq : q ∈ P.modelSurface) {J : ℂ → End V}
    (hJ : J (P.chart q) * J (P.chart q) = -1)
    (A : Point → V →L[ℝ] W) (J₀ B₀ : End W) (T : End V)
    (hA : ∀ v, J₀ (A q v) = A q (J (P.chart q) v)) (v : Jet V) :
    let z := P.chart q
    let R := bodyTargetReadFactor S J z (P.chartDilation q) (A q)
    let N := nativeBodyJetRow (polygonPartnerCoordinates S d d τ σ z) (J z) T
    stripCRJetCoefficient J₀ B₀ (P.readJetCoefficient (S := S) A q v) =
      R (N v) + ((S.weight z)⁻¹ •
        (fderivWithin ℝ A closedStrip q (1,0) + J₀.comp (fderivWithin ℝ A closedStrip q (0,1)) +
          B₀.comp (A q)) - R.comp T) v.1 := by
  have h₁ : Complex.equivRealProdCLM.symm (1,0) = 1 := by simp [Complex.equivRealProdCLM_symm_apply]
  have h₂ : Complex.equivRealProdCLM.symm (0,1) = Complex.I := by simp [Complex.equivRealProdCLM_symm_apply]
  simpa only [P.readJetCoefficient_apply,withinFibreJetField_apply,nativeBodyJetRow_apply,
    P.chart_fderiv_apply hq.1,h₁,h₂,mul_one,mul_comm (P.chartDilation q) Complex.I] using
    (bodyTargetReadFactor_row hS hτ hσ (P.chart_mapsTo_surface hq) hJ (P.chartDilation q) (A q)
      (fderivWithin ℝ A closedStrip q (1,0)) (fderivWithin ℝ A closedStrip q (0,1)) J₀ B₀ T hA v)

theorem writeJetCoefficient_row_difference (hS : S.Valid d)
    {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {q : Point} (hq : q ∈ P.modelSurface) {J : ℂ → End V}
    (hJ : J (P.chart q) * J (P.chart q) = -1)
    (B : Point → W →L[ℝ] V) {J₀ : End W} (hJ₀ : J₀ * J₀ = -1) (B₀ : End W) (T : End V)
    (hB : ∀ v, J (P.chart q) (B q v) = B q (J₀ v)) :
    let z := P.chart q
    let N := nativeBodyJetRow (polygonPartnerCoordinates S d d τ σ z) (J z) T
    let R := bodyTargetWriteFactor S J z (P.chartDilation q) (B q)
    let E := N.comp (P.writeJetCoefficient (S := S) B z) - R.comp (stripCRJetCoefficient J₀ B₀)
    ∀ v, E v = (E.comp bodyJetValueInclusion) v.1 := by
  apply bodyTargetWriteFactor_difference_eq_value hS hτ hσ (P.chart_mapsTo_surface hq) hJ
    (P.chartDilation q) (fderiv ℝ P.inverse (P.chart q))
    (fun a ↦ by simpa only [div_eq_mul_inv] using P.inverse_fderiv_apply hq a) (B q) hJ₀ hB B₀ T
  intro s t
  simp only [P.writeJetCoefficient_apply,P.inverse_chart hq.2.1,withinFibreJetField_apply,map_zero,add_zero]

end BoundaryPatch

end JainFirst.NativeInterface.PolygonBodyLocalization
