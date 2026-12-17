module

public import JainFirst.Pairwise.TrineEndpointComplexFrame
public import JainFirst.Native.StripAnalysis.StripUnitaryEndPathExtension
import all JainFirst.Pairwise.TrineNormalizedEndAngle

/-!
# The actual normalized complex frame on each complete trine end face

The transverse frame is the literal differential of the inverse balanced
Hamiltonian flow, read in the actual endpoint Euclidean chart. Its diagonal
unitary formula is smooth and commutes with the frozen native structure.
At the upper edge it reads the already computed transverse end planes; at
the lower edge it is the unchanged real frame.
-/

@[expose] public noncomputable section

open Complex Manifold Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "U" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ

/-- The diagonal inverse-flow phase of the actual critical tangent Hessian. -/
def trineNormalizedEndUnitary (ε : ℝ) (input : Bool) (t : ℝ) : U :=
  unitaryTorusHom (Fin 3) (fun i ↦
    if i = 0 then Circle.exp (-trineConstantPotential ε input * t) else 1)

theorem trineNormalizedEndUnitary_apply (ε : ℝ) (input : Bool) (t : ℝ) (v : H) (i : Fin 3) :
    UnitaryGroup.toLinearIsometryEquiv (trineNormalizedEndUnitary ε input t) v i =
      (if i = 0 then Complex.exp ((-trineConstantPotential ε input * t : ℝ) * Complex.I) else 1) * v i := by
  rw [UnitaryGroup.toLinearIsometryEquiv_apply]
  change ((trineNormalizedEndUnitary ε input t : Mat) *ᵥ v.ofLp) i = _
  rw [trineNormalizedEndUnitary, coe_unitaryTorusHom, Matrix.mulVec_diagonal]
  split_ifs with hi
  · rw [Circle.coe_exp]
  · rfl


/-- This is an actual continuous transverse unitary path, not two unrelated
normalizing matrices at the lower and upper corners. -/
theorem continuous_trineNormalizedEndUnitary (ε : ℝ) (input : Bool) :
    Continuous (trineNormalizedEndUnitary ε input) := by
  apply continuous_unitaryTorusHom.comp
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact Circle.exp.continuous.comp (by fun_prop)
  · simp only [ite_eq_right hi]
    exact continuous_const

/-- The full end-face frame of an actual normalized native chord. -/
def trineNormalizedEndpointEuclideanFrame (ε : ℝ) (other input : Bool) (t : ℝ) :
    TangentSpace I₃ (globalArcEndPoint other input) ≃L[ℝ] H :=
  (trineEndpointEuclideanFrame other input).trans
    ((UnitaryGroup.toLinearIsometryEquiv (trineNormalizedEndUnitary ε input t)).toContinuousLinearEquiv.restrictScalars ℝ)

/-- The normalized frame reads the same frozen native complex structure. -/
theorem trineNormalizedEndpointEuclideanFrame_intertwines (ε : ℝ) (other input : Bool) (t : ℝ)
    (v : TangentSpace I₃ (globalArcEndPoint other input)) :
    trineNormalizedEndpointEuclideanFrame ε other input t
      (globalStructure (globalArcEndPoint other input) v) =
        Complex.I • trineNormalizedEndpointEuclideanFrame ε other input t v := by
  change UnitaryGroup.toLinearIsometryEquiv (trineNormalizedEndUnitary ε input t)
    (trineEndpointEuclideanFrame other input (globalStructure (globalArcEndPoint other input) v)) = _
  rw [trineEndpointEuclideanFrame_intertwines, map_smul]
  rfl

/-- The inverse-flow normalization remains symplectic for the native form. -/
theorem trineNormalizedEndpointEuclideanFrame_area (ε : ℝ) (other input : Bool) (t : ℝ)
    (v w : TangentSpace I₃ (globalArcEndPoint other input)) :
    (inner ℂ (trineNormalizedEndpointEuclideanFrame ε other input t v)
      (trineNormalizedEndpointEuclideanFrame ε other input t w)).im =
      trineProductForm.eval₂ (globalArcEndPoint other input) v w := by
  change (inner ℂ
    (UnitaryGroup.toLinearIsometryEquiv (trineNormalizedEndUnitary ε input t)
      (trineEndpointEuclideanFrame other input v))
    (UnitaryGroup.toLinearIsometryEquiv (trineNormalizedEndUnitary ε input t)
      (trineEndpointEuclideanFrame other input w))).im = _
  rw [(UnitaryGroup.toLinearIsometryEquiv (trineNormalizedEndUnitary ε input t)).inner_map_map]
  exact trineEndpointEuclideanFrame_area other input v w

/-- The displayed unitary frame is the readout of the actual inverse native
Hamiltonian-flow differential at every time. -/
theorem trineNormalizedEndpointEuclideanFrame_eq_inverseFlow
    (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian ε x)
    (other input : Bool) (t : ℝ) (v : TangentSpace I₃ (globalArcEndPoint other input)) :
    trineNormalizedEndpointEuclideanFrame ε other input t v =
      trineEndpointEuclideanFrame other input
        (mfderiv I₃ I₃ (chordFlow D t 0) (globalArcEndPoint other input) v) := by
  obtain ⟨w, rfl⟩ := (trineEndpointDerivative other input).surjective v
  rw [autonomous_chordFlow_eq_trineFlow D ε hH, zero_sub,
    trineInterpolatedFlow_mfderiv_endpoint]
  apply (stripEuclideanProductEquiv 3).injective
  funext i
  change UnitaryGroup.toLinearIsometryEquiv (trineNormalizedEndUnitary ε input t)
    (trineArcSpaceEuclideanCoordinates
      ((trineEndpointDerivative other input).symm (trineEndpointDerivative other input w))) i =
    trineArcSpaceComplexCoordinates ((trineEndpointDerivative other input).symm
      (trineEndpointDerivative other input
        (TrineHeightInterpolation.linearFlow (-ε * Real.cos (endAngle false input)) 0 (-t) w))) i
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
    trineNormalizedEndUnitary_apply, spaceComplex_flow_zero]
  change (if i = 0 then Complex.exp ((-trineConstantPotential ε input * t : ℝ) * Complex.I) else 1) *
      trineArcSpaceComplexCoordinates w i =
    (if i = 0 then Complex.exp ((trineConstantPotential ε input * -t : ℝ) * Complex.I) else 1) *
      trineArcSpaceComplexCoordinates w i
  rw [neg_mul, mul_neg]

/-- The lower transverse endpoint frame is exactly the original real readout. -/
theorem trineNormalizedEndpointEuclideanFrame_zero (ε : ℝ) (other input : Bool) :
    trineNormalizedEndpointEuclideanFrame ε other input 0 = trineEndpointEuclideanFrame other input := by
  apply DFunLike.ext
  intro v
  apply (stripEuclideanProductEquiv 3).injective
  funext i
  change UnitaryGroup.toLinearIsometryEquiv (trineNormalizedEndUnitary ε input 0)
    (trineEndpointEuclideanFrame other input v) i = trineEndpointEuclideanFrame other input v i
  rw [trineNormalizedEndUnitary_apply]
  simp

/-- The upper edge of this complete end-frame path spans the literal
inverse-flow normalized upper plane with its actual spectral gap. -/
theorem trineNormalizedEndpointEuclideanFrame_upper_iff (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian ε x)
    (other input : Bool) (s : ℝ) (v : TangentSpace I₃ (globalArcEndPoint other input)) :
    trineNormalizedEndpointEuclideanFrame ε other input 1 v ∈
        trineNormalizedEuclideanEndPlanes ε input true s ↔
      (trineArcBrane true).TangentAt (globalArcEndPoint other input) v := by
  rw [trineNormalizedEndpointEuclideanFrame_eq_inverseFlow D ε hH]
  exact trineEndpointEuclideanFrame_upper_iff D ε hH other input s v

end JainFirst.Pairwise.TrineAmbient
