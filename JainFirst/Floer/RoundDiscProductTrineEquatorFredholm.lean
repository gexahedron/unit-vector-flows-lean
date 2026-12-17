module

public import JainFirst.Floer.RoundDiscProductSlicedFredholm
public import JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
public import JainFirst.Floer.RoundTrineDiscOffShellChart
public import JainFirst.Floer.RoundTrineDiscAmbientFredholm
import all JainFirst.Floer.RoundDiscProductSlicedFredholm
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundTrineDiscAmbientFredholm
import all JainFirst.Floer.RoundTrineDiscOffShellChart

/-! Native indices six and four for the actual moving trine times a constant
equator, on the literal completed product and its unique moving-mark slice. -/

public noncomputable section

open Complex Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ENNReal NNReal

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 95000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "T" => RoundTrineAmbientModel
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

/-- The actual raw product ambient carrier, with each prescribed factor plane. -/
abbrev RoundTrineEquatorNativeGraph (i : Fin 3) :=
  RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun z ↦ (roundTrineAmbientPlanes i z).prod (roundDiscEquatorNativePlanes z))

/-- Actual product operator with the two exact Cartesian Fredholm blocks. -/
def roundTrineEquatorNativeDerivative (i : Fin 3) :
    RoundTrineEquatorNativeGraph (q := q) i →L[ℝ] Lp (T × V₂) q μ :=
  roundDiscProductDerivative (roundTrineAmbientResidualL i) roundDiscEquatorNativeResidual

/-- The true product derivative retains the moving index five and constant
index one, with no model or comparison supplied. -/
theorem roundTrineEquatorNativeDerivative_regular (hq : 2 < q) (i : Fin 3) :
    (roundTrineEquatorNativeDerivative (q := q) i).IsFredholm ∧
      (roundTrineEquatorNativeDerivative (q := q) i).index = 6 ∧
      Surjective (roundTrineEquatorNativeDerivative (q := q) i) := by
  obtain ⟨hF, hI, hS⟩ := roundTrineAmbientResidualL_regular hq i
  obtain ⟨hG, hJ, hT⟩ := roundDiscEquatorNativeResidual_regular hq
  obtain ⟨hprod, hind, hsurj⟩ := roundDiscProductDerivative_regular
    (roundTrineAmbientResidualL i) roundDiscEquatorNativeResidual hF hG hS hT
  refine ⟨hprod, ?_, hsurj⟩
  change (roundDiscProductDerivative (roundTrineAmbientResidualL i) roundDiscEquatorNativeResidual).index = 6
  rw [hind, hI, hJ]
  norm_num

/-- The genuine marked product cut, inherited solely from the moving trine. -/
def roundTrineEquatorNativeSlice (hq : 2 < q) (i : Fin 3) :
    RoundTrineEquatorNativeGraph (q := q) i →L[ℝ] (ℝ × ℝ) :=
  roundDiscProductSlice (roundTrineDiscAmbientSlice hq i)

/-- The restricted operator on the exact marked native kernel. -/
def roundTrineEquatorNativeSlicedDerivative (hq : 2 < q) (i : Fin 3) :
    (roundTrineEquatorNativeSlice hq i).ker →L[ℝ] Lp (T × V₂) q μ :=
  roundDiscProductSlicedDerivative (roundTrineDiscAmbientSlice hq i)
    (roundTrineAmbientResidualL i) roundDiscEquatorNativeResidual

/-- Taking the single moving-factor slice leaves true product index four. -/
theorem roundTrineEquatorNativeSlicedDerivative_regular (hq : 2 < q) (i : Fin 3) :
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := (roundTrineEquatorNativeSlice hq i).ker)
      (F := Lp (T × V₂) q μ) (roundTrineEquatorNativeSlicedDerivative hq i) ∧
    ContinuousLinearMap.index (𝕜 := ℝ) (E := (roundTrineEquatorNativeSlice hq i).ker)
      (F := Lp (T × V₂) q μ) (roundTrineEquatorNativeSlicedDerivative hq i) = 4 ∧
    Surjective (roundTrineEquatorNativeSlicedDerivative hq i) := by
  obtain ⟨hF, hS, _, hI⟩ := roundTrineDiscAmbientSliced_regular hq i
  obtain ⟨hG, hJ, hT⟩ := roundDiscEquatorNativeResidual_regular hq
  obtain ⟨hprod, hind, hsurj⟩ := roundDiscProductDerivative_sliced_regular
    (roundTrineDiscAmbientSlice hq i) (roundTrineAmbientResidualL i) roundDiscEquatorNativeResidual hF hG hS hT
  refine ⟨hprod, ?_, hsurj⟩
  change ContinuousLinearMap.index (𝕜 := ℝ) (E := (roundTrineEquatorNativeSlice hq i).ker)
    (F := Lp (T × V₂) q μ) (roundDiscProductSlicedDerivative (roundTrineDiscAmbientSlice hq i)
      (roundTrineAmbientResidualL i) roundDiscEquatorNativeResidual) = 4
  rw [hind]
  change ContinuousLinearMap.index (𝕜 := ℝ) (E := (roundTrineDiscAmbientSlice hq i).ker)
    (F := Lp T q μ) (roundTrineDiscAmbientSlicedResidualL hq i) + _ = 4
  rw [hI, hJ]
  norm_num

/-- The actual round product CR section is exactly the product of the
standalone trine residual and the actual round scalar factor residual. -/
theorem roundTrineEquatorNativeResidual_derivative (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (d : RoundTrineDiscOffShellChart hq i g) :
    HasFDerivAt (roundDiscProductResidual (roundTrineDiscAmbientResidual hq i d.e) roundDiscEquatorNativeResidual)
      (roundTrineEquatorNativeDerivative (q := q) i) 0 := by
  let e := roundDiscProductDomainEquiv (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
  have h₀ : e 0 = 0 := e.map_zero
  apply roundDiscProductResidual_hasFDerivAt
  · change HasFDerivAt (roundTrineDiscAmbientResidual hq i d.e) (roundTrineAmbientResidualL i) (e 0).1
    rw [h₀]
    exact d.residual_derivative
  · exact roundDiscEquatorNativeResidual.hasFDerivAt

end JainFirst.NativeInterface.V2
