module

public import JainFirst.Floer.RoundTrineDiscPhysicalGraph
public import JainFirst.Floer.RoundDiscRawLinearCoordinates
public import JainFirst.Native.CompactDiscTrineRegularity
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Native.CompactDiscTrineRegularity
import all JainFirst.Native.CompactDiscTrineKernel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Round ambient real tangent coordinates and the exact native affine readout

The product of the standard orthonormal descriptions of the complex line
is an actual real-linear isometry from the physical Euclidean tangent
model to the affine complex coordinate model. The same change is carried
in every native raw derivative slot, through the full completion.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2350000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- The actual model space of the three smooth round sphere factors. -/
abbrev RoundTrineAmbientModel := EuclideanSpace ℝ (Fin 2) ×
  EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- The three orthonormal `(1,I)` coordinate inverses, in the round
ambient tangent model's precise product order. -/
def roundTrineAmbientLinear : RoundTrineAmbientModel ≃L[ℝ] V :=
  let e := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  e.prodCongr (e.prodCongr e)

theorem norm_roundTrineAmbientLinear (v : RoundTrineAmbientModel) :
    ‖roundTrineAmbientLinear v‖ = ‖v‖ := by
  change ‖(Complex.orthonormalBasisOneI.repr.symm v.1,
    Complex.orthonormalBasisOneI.repr.symm v.2.1, Complex.orthonormalBasisOneI.repr.symm v.2.2)‖ = _
  simp only [Prod.norm_def, LinearIsometryEquiv.norm_map]

/-- The actual moving real planes on the round boundary; the values off the
boundary do not enter the native completion. -/
def roundTrineNativePlanes (i : Fin 3) (z : ℂ) : Submodule ℝ V := by
  classical
  exact if h : z ∈ discBoundary then triangleTangentPlanesOf (triangleFactorRotation i) (⟨z, h⟩ : Circle)
    else ⊥

theorem roundTrineNativePlanes_circle (i : Fin 3) (w : Circle) :
    roundTrineNativePlanes i w = triangleTangentPlanesOf (triangleFactorRotation i) w := by
  have hw : (w : ℂ) ∈ discBoundary := w.property
  unfold roundTrineNativePlanes
  rw [dite_eq_left hw]
  have hw' : (⟨(w : ℂ), hw⟩ : Circle) = w := Subtype.ext rfl
  rw [hw']

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The original round-disc normed carrier from endpoint acceptance. -/
abbrev RoundTrineDiscNativeGraph (i : Fin 3) :=
  CompactDiscW1p (p := (q : ℝ≥0∞)) (roundTrineNativePlanes i)

/-- The actual linear change from Cartesian native slots to the weak graph. -/
def roundTrineDiscNativeWeakEquiv (hq : 2 < q) (i : Fin 3) :
    RoundTrineDiscNativeGraph (q := q) i ≃L[ℝ] RoundTrineDiscWeakGraph hq i :=
  compactTrineWeakEquiv hq (triangleFactorRotation i) (roundTrineNativePlanes i)
    (roundTrineNativePlanes_circle i)

/-- The exact Morrey extension of the native compact-disc slots. -/
def roundTrineDiscNativeValue (hq : 2 < q) (i : Fin 3) :
    RoundTrineDiscNativeGraph (q := q) i →L[ℝ] C(K, V) :=
  (representativeL hq).comp (compactDiscWeakL (roundTrineNativePlanes i))

theorem roundTrineDiscNativeValue_eq_weak (hq : 2 < q) (i : Fin 3)
    (x : RoundTrineDiscNativeGraph (q := q) i) :
    roundTrineDiscNativeValue hq i x = representativeL hq (roundTrineDiscNativeWeakEquiv hq i x).val := by
  rfl


/-- Real moving boundary planes on the prescribed round manifold model. -/
def roundTrineAmbientPlanes (i : Fin 3) (z : ℂ) : Submodule ℝ RoundTrineAmbientModel :=
  (roundTrineNativePlanes i z).comap roundTrineAmbientLinear.toLinearMap

/-- The literal native completion in the prescribed round ambient model. -/
abbrev RoundTrineDiscAmbientGraph (i : Fin 3) :=
  RealCompactDiscW1p (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)

/-- The actual three-slot change from the original real geometric model to
the affine complex model used by the sealed Rev37 completion theorem. -/
def roundTrineDiscAmbientNativeEquiv (i : Fin 3) :
    RoundTrineDiscAmbientGraph (q := q) i ≃L[ℝ] RoundTrineDiscNativeGraph (q := q) i :=
  realCompactDiscJetEquiv roundTrineAmbientLinear (fun _ _ _ ↦ Iff.rfl)

/-- Reading the exact native Cartesian real jets in the true affine weak graph. -/
def roundTrineDiscAmbientWeakEquiv (hq : 2 < q) (i : Fin 3) :
    RoundTrineDiscAmbientGraph (q := q) i ≃L[ℝ] RoundTrineDiscWeakGraph hq i :=
  (roundTrineDiscAmbientNativeEquiv i).trans (roundTrineDiscNativeWeakEquiv hq i)

end JainFirst.NativeInterface.V2
