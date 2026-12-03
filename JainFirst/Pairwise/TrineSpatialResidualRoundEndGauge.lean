module

public import JainFirst.Pairwise.TrineSpatialResidualPotentialEnd
public import JainFirst.Pairwise.TrineSpatialResidualCompactCenter
public import JainFirst.Pairwise.TrineSpatialResidualChordHessianReadout
public import JainFirst.Pairwise.TrineSpatialSectionRoundPrincipal
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# The true inverse-flow end gauge cancels the limiting zeroth coefficient

The cancellation takes place only after applying the actual inverse
Hamiltonian differential. In the original spatial frame the potential is
the nonzero native Hamiltonian linearization with its complex-structure
factor. The theorem applies to a round-preserving flow at a frozen round
chord, as in the direct height route.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Rot" => (Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "dι" => (mfderiv I₃ Iₐ trineSpatialInclusion)
local notation "side" out => (ite (out = true) chordStart chordFinish)
local notation "J₀" => triangleProductStructure

variable (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))

/-- The original ambient limiting potential reads the genuine native
Hamiltonian Hessian in the original compactified center frame. -/
theorem trineSpatialResidualPotential_nativeHessian
    (D : StripData trineProductForm) (out : Bool) (a : TrineProduct) (m : Rot)
    (ha : ∀ t, f (side out, t) = a) (hm : ∀ t, T.matrixMap (side out, t) = m)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hRest : chordVectorField D t a = 0)
    (hJ : ∀ v : TangentSpace I₃ a, D.complexStructure.tangentEndomorphism (t, a) v = J₀ a v)
    (v : Fibre) :
    let q := (side out, chordParameter t)
    let C : Fibre ≃L[ℝ] Fibre := trineSpatialCenterFrame f T q
    (trineSpatialResidualLinearCoefficients f D (trineSpatialResidualLimitJet f T out t)).2 v =
      -(C.symm (J₀ a (trineSpatialChordHessian D t a (C v)))) := by
  let q := (side out, chordParameter t)
  let C : Fibre ≃L[ℝ] Fibre := trineSpatialCenterFrame f T q
  have hq : f q = a := ha (chordParameter t)
  rw [trineSpatialResidualPotential_at_constantEnd f T D out a m ha hm t ht hRest v]
  change -(trineSpatialResidualRead f (trineSpatialFeatures f T q, 0)
    (trineSpatialAmbientComplex D (t, trineSpatialInclusion a)
      (fderiv ℝ (fun y ↦ trineSpatialAmbientHamiltonian D (t, y)) (trineSpatialInclusion a)
        (fiberDerivative (trineSpatialResidualAmbient f) (trineSpatialFeatures f T q, 0) v)))) = _
  rw [trineSpatialResidualVertical_at_compactCenter f T q v]
  let B (p : TrineProduct) : Fibre →L[ℝ] Ambient :=
    (tangentSpaceCastModel Iₐ (trineSpatialInclusion p)).toContinuousLinearMap.comp
      ((dι p).comp (tangentSpaceCastModel I₃ p).symm.toContinuousLinearMap)
  let L := trineSpatialChordHessian D t a
  let X := fderiv ℝ (fun y ↦ trineSpatialAmbientHamiltonian D (t, y)) (trineSpatialInclusion a)
  let J := trineSpatialAmbientComplex D (t, trineSpatialInclusion a)
  let R := trineSpatialResidualRead f (trineSpatialFeatures f T q, 0)
  have h₁ : B (f q) (C v) = B a (C v) := congrArg (fun p ↦ B p (C v)) hq
  have hX : X (dι (f q) (C v)) = dι a (L (C v)) :=
    (congrArg X h₁).trans (trineSpatialAmbientHamiltonian_derivative_tangent D t a hRest (C v))
  have hJ' : J (dι a (L (C v))) = dι a (J₀ a (L (C v))) :=
    (trineSpatialAmbientComplex_inclusion D t a (L (C v))).trans
      (congrArg (dι a) (hJ (L (C v))))
  have hι : dι a (J₀ a (L (C v))) = dι (f q) (J₀ a (L (C v))) :=
    congrArg (fun p ↦ B p (J₀ a (L (C v)))) hq.symm
  calc
    -R (J (X (dι (f q) (C v)))) = -R (J (dι a (L (C v)))) :=
      congrArg (fun w : Ambient ↦ -R (J w)) hX
    _ = -R (dι a (J₀ a (L (C v)))) := congrArg (fun w : Ambient ↦ -R w) hJ'
    _ = -R (dι (f q) (J₀ a (L (C v)))) := congrArg (fun w : Ambient ↦ -R w) hι
    _ = _ := congrArg Neg.neg
      (trineSpatialResidualRead_at_compactCenter f T q (J₀ a (L (C v))))

/-- The end gauge has the actual inverse time differential, before the
fixed complex identification. Its central frame is held fixed in time. -/
@[expose] def trineSpatialRoundEndGauge (D : StripData trineProductForm) (a : TrineProduct)
    (C : Fibre ≃L[ℝ] Fibre) (E : Fibre ≃L[ℝ] H) (t : ℝ) : Fibre →L[ℝ] H :=
  E.toContinuousLinearMap.comp ((mfderiv I₃ I₃ (chordFlow D t 0) a).comp C.toContinuousLinearMap)

/-- After the genuine inverse-Hamiltonian-flow end gauge, the limiting
zeroth-order term of the true derivative is exactly cancelled by the
transverse derivative of the gauge. -/
theorem trineSpatialResidualPotential_cancel_inverseFlow
    (D : StripData trineProductForm) (out : Bool) (a : TrineProduct) (m : Rot)
    (ha : ∀ t, f (side out, t) = a) (hm : ∀ t, T.matrixMap (side out, t) = m)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hRest : ∀ t, chordVectorField D t a = 0)
    (hJ : ∀ v : TangentSpace I₃ a, D.complexStructure.tangentEndomorphism (t, a) v = J₀ a v)
    (E : Fibre ≃L[ℝ] H) (hE : ∀ v, E (J₀ a v) = Complex.I • E v)
    (hComm : ∀ v : Fibre, (mfderiv I₃ I₃ (chordFlow D t 0) a) (J₀ a v) =
      J₀ a ((mfderiv I₃ I₃ (chordFlow D t 0) a) v)) (v : Fibre) :
    let q := (side out, chordParameter t)
    let C : Fibre ≃L[ℝ] Fibre := trineSpatialCenterFrame f T q
    let A := trineSpatialRoundEndGauge D a C E
    A t ((trineSpatialResidualLinearCoefficients f D (trineSpatialResidualLimitJet f T out t)).2 v) =
      Complex.I • (deriv A t v) := by
  let q := (side out, chordParameter t)
  let C : Fibre ≃L[ℝ] Fibre := trineSpatialCenterFrame f T q
  let A := trineSpatialRoundEndGauge D a C E
  let B (s : ℝ) : Fibre →L[ℝ] Fibre := mfderiv I₃ I₃ (chordFlow D s 0) a
  let L := trineSpatialChordHessian D t a
  have hB := trineSpatial_chordFlow_inverse_deriv D a hRest t
  have hA : HasDerivAt A (-(E.toContinuousLinearMap.comp ((B t).comp (L.comp C.toContinuousLinearMap)))) t := by
    have H₁ := hB.clm_comp (hasDerivAt_const t C.toContinuousLinearMap)
    have H₂ := (hasDerivAt_const t E.toContinuousLinearMap).clm_comp H₁
    change HasDerivAt (fun r : ℝ ↦ E.toContinuousLinearMap.comp ((B r).comp C.toContinuousLinearMap)) _ t
    simpa only [B, L, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add,
      ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc] using H₂
  change A t _ = Complex.I • (deriv A t v)
  rw [trineSpatialResidualPotential_nativeHessian f T D out a m ha hm t ht (hRest t) hJ v, hA.deriv]
  simp only [A, trineSpatialRoundEndGauge, map_neg, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, neg_apply, smul_neg]
  change -(E (B t (C (C.symm (J₀ a (L (C v))))))) = -(Complex.I • E (B t (L (C v))))
  rw [C.apply_symm_apply]
  exact congrArg Neg.neg ((congrArg E (hComm (L (C v)))).trans (hE _))

end JainFirst.Pairwise.TrineAmbient
