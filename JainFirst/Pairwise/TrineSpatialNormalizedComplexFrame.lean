module

public import JainFirst.Pairwise.TrineSpatialNormalizedEndReadout
public import JainFirst.Native.StripAnalysis.StripCanonicalCompatibleFrame

/-!
# Constructed extending normalized complex frames for actual same-circle strips

The frame is derived from the actual original spatial chart, actual variable
compatible datum, and actual inverse-flow endpoint readouts. Its continuation
through the compact strip is constructed explicitly by canonical compatible
metric normalization and a unitary end-face extension. No Fredholm property,
relative-index equality, or Maslov-index equality is assumed.
-/

@[expose] public noncomputable section

open Bundle Complex Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Square" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" d:max => (ite (d = true) chordFinish chordStart : ChordInterval)

variable (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
  (D : StripData trineProductForm)

/-- The normalized complex Euclidean model frame extends over the whole
compactified square and agrees on both complete actual end faces. -/
theorem exists_trineSpatial_normalizedComplexFrame (ε : ℝ) (other : Bool) (input : Bool → Bool)
    (hEnds : ∀ (d : Bool) t, f (edge d, t) = globalArcEndPoint other (input d))
    (U : Set TrineProduct) (hU : globalTrine ∩ globalEquators ⊆ U)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v = globalStructure p v) :
    ∃ F : Square → H ≃L[ℝ] H,
      Continuous (fun q ↦ (F q : H →L[ℝ] H)) ∧
      (∀ q v, F q (trineSpatialEuclideanPrincipal f T D q v) = Complex.I • F q v) ∧
      (∀ q v w, (inner ℂ (F q v) (F q w)).im = trineSpatialEuclideanForm f T D v w) ∧
      ∀ (d : Bool) t, F (edge d, t) = trineSpatialNormalizedEndReadout f T D ε other input d t := by
  exact exists_stripCompatible_endFrame_extension
    (trineSpatialEuclideanForm f T D) (trineSpatialEuclideanForm_apply f T D)
    (trineSpatialEuclideanPrincipal f T D) (continuous_trineSpatialEuclideanPrincipal f T D)
    (trineSpatialEuclideanPrincipal_compatible f T D)
    (trineSpatialNormalizedEndReadout f T D ε other input)
    (continuous_trineSpatialNormalizedEndReadout f T D ε other input hEnds)
    (trineSpatialNormalizedEndReadout_intertwines f T D ε other input hEnds U hU hJ)
    (trineSpatialNormalizedEndReadout_area f T D ε other input hEnds)

/-- In the actual target tangent spaces the resulting frame reads the actual
variable structure and form, while its end faces are literally the normalized
inverse-flow readouts. Continuity is measured in the already constructed
original spatial frame, not an arbitrarily postulated bundle trivialization. -/
theorem exists_trineSpatial_normalizedTangentReadout (ε : ℝ) (other : Bool) (input : Bool → Bool)
    (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian ε x)
    (hEnds : ∀ (d : Bool) t, f (edge d, t) = globalArcEndPoint other (input d))
    (U : Set TrineProduct) (hU : globalTrine ∩ globalEquators ⊆ U)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v = globalStructure p v) :
    ∃ F : ∀ q : Square, TangentSpace I₃ (f q) ≃L[ℝ] H,
      Continuous (fun q ↦ (F q).toContinuousLinearMap.comp (trineSpatialCenterFrame f T q).toContinuousLinearMap) ∧
      (∀ q v, F q (D.complexStructure.tangentEndomorphism ((q.2 : ℝ), f q) v) = Complex.I • F q v) ∧
      (∀ q v w, (inner ℂ (F q v) (F q w)).im = trineProductForm.eval₂ (f q) v w) ∧
      ∀ (d : Bool) t v, F (edge d, t) v =
        trineEndpointEuclideanFrame other (input d)
          (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0) (globalArcEndPoint other (input d))
            (tangentSpaceCast I₃ (f (edge d, t)) (globalArcEndPoint other (input d)) v)) := by
  obtain ⟨G, hG, hGI, hGσ, hGEnd⟩ :=
    exists_trineSpatial_normalizedComplexFrame f T D ε other input hEnds U hU hJ
  let e := trineSpatialReferenceCoordinates f T D
  let F (q : Square) := (trineSpatialCenterFrame f T q).symm.trans (e.trans (G q))
  have hFG (q : Square) (v : Fibre) : F q (trineSpatialCenterFrame f T q v) = G q (e v) := by
    change G q (e ((trineSpatialCenterFrame f T q).symm (trineSpatialCenterFrame f T q v))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous fun q ↦ (G q).toContinuousLinearMap.comp e.toContinuousLinearMap :=
      hG.clm_comp continuous_const
    refine hc.congr fun q ↦ ?_
    apply ContinuousLinearMap.ext
    intro v
    exact (hFG q v).symm
  · intro q v
    obtain ⟨a, rfl⟩ := (trineSpatialCenterFrame f T q).surjective v
    have hJq : D.complexStructure.tangentEndomorphism ((q.2 : ℝ), f q)
        (trineSpatialCenterFrame f T q a) =
      trineSpatialCenterFrame f T q (trineSpatialCompactPrincipal f T D q a) := by
      rw [trineSpatialCompactPrincipal_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [hJq, hFG, hFG]
    have he : e (trineSpatialCompactPrincipal f T D q a) =
        trineSpatialEuclideanPrincipal f T D q (e a) := by
      change e (trineSpatialCompactPrincipal f T D q a) =
        e (trineSpatialCompactPrincipal f T D q (e.symm (e a)))
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [he]
    exact hGI q (e a)
  · intro q v w
    obtain ⟨a, rfl⟩ := (trineSpatialCenterFrame f T q).surjective v
    obtain ⟨b, rfl⟩ := (trineSpatialCenterFrame f T q).surjective w
    rw [hFG, hFG, hGσ, trineSpatialCenterFrame_symplectic]
    change trineSpatialModelSymplecticForm f (e.symm (e a)) (e.symm (e b)) =
      trineSpatialModelSymplecticForm f a b
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  · intro d t v
    change G (edge d, t) (e ((trineSpatialCenterFrame f T (edge d, t)).symm v)) = _
    rw [hGEnd, trineSpatialNormalizedEndReadout_apply]
    change trineNormalizedEndpointEuclideanFrame ε other (input d) (t : ℝ)
      (tangentSpaceCast I₃ _ _ (trineSpatialCenterFrame f T (edge d, t)
        (e.symm (e ((trineSpatialCenterFrame f T (edge d, t)).symm v))))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact trineNormalizedEndpointEuclideanFrame_eq_inverseFlow D ε hH other (input d) t _

end JainFirst.Pairwise.TrineAmbient
