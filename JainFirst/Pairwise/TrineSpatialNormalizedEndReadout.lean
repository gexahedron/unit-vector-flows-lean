module

public import JainFirst.Pairwise.TrineSpatialCompatiblePrincipal
public import JainFirst.Pairwise.TrineNormalizedEndComplexFrame

/-!
# Actual normalized Euclidean end readouts of the original spatial strip

The complete prescribed end-face readouts are constructed by composing the
actual spatial chart, its fixed Euclidean reference coordinates, and the
actual inverse-flow endpoint frames. Their complex, symplectic and continuous
properties follow from the frozen datum and the literal endpoint equalities.
-/

@[expose] public noncomputable section

open Bundle Complex Function Manifold Matrix Matrix.UnitaryGroup Set TauCeti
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

/-- The actual normalized readout on a whole prescribed endpoint face. -/
def trineSpatialNormalizedEndReadout (ε : ℝ) (other : Bool) (input : Bool → Bool)
    (d : Bool) (t : ChordInterval) : H ≃L[ℝ] H :=
  (trineSpatialReferenceCoordinates f T D).symm.trans
    ((trineSpatialCenterFrame f T (edge d, t)).trans
      ((tangentSpaceCast I₃ (f (edge d, t)) (globalArcEndPoint other (input d))).trans
        (trineNormalizedEndpointEuclideanFrame ε other (input d) (t : ℝ))))

theorem trineSpatialNormalizedEndReadout_apply (ε : ℝ) (other : Bool) (input : Bool → Bool)
    (d : Bool) (t : ChordInterval) (v : H) :
    trineSpatialNormalizedEndReadout f T D ε other input d t v =
      trineNormalizedEndpointEuclideanFrame ε other (input d) (t : ℝ)
        (tangentSpaceCast I₃ (f (edge d, t)) (globalArcEndPoint other (input d))
          (trineSpatialCenterFrame f T (edge d, t) ((trineSpatialReferenceCoordinates f T D).symm v))) := rfl

/-- The literal endpoint readout intertwines the actual Euclidean principal,
using only that the datum is frozen on a neighbourhood of the common locus. -/
theorem trineSpatialNormalizedEndReadout_intertwines (ε : ℝ) (other : Bool) (input : Bool → Bool)
    (hEnds : ∀ (d : Bool) t, f (edge d, t) = globalArcEndPoint other (input d))
    (U : Set TrineProduct) (hU : globalTrine ∩ globalEquators ⊆ U)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v = globalStructure p v)
    (d : Bool) (t : ChordInterval) (v : H) :
    trineSpatialNormalizedEndReadout f T D ε other input d t
      (trineSpatialEuclideanPrincipal f T D (edge d, t) v) =
        Complex.I • trineSpatialNormalizedEndReadout f T D ε other input d t v := by
  let e := trineSpatialReferenceCoordinates f T D
  let A := trineSpatialCenterFrame f T (edge d, t)
  have he (v : H) : A (e.symm (trineSpatialEuclideanPrincipal f T D (edge d, t) v)) =
      D.complexStructure.tangentEndomorphism ((t : ℝ), f (edge d, t)) (A (e.symm v)) := by
    change A (e.symm (e (trineSpatialCompactPrincipal f T D (edge d, t) (e.symm v)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, trineSpatialCompactPrincipal_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hFrozen (w : Fibre) :
      (D.complexStructure.tangentEndomorphism ((t : ℝ), f (edge d, t)) w : Fibre) =
        globalStructure (globalArcEndPoint other (input d)) w := by
    rw [hEnds d t]
    exact hJ t t.property _ (hU (globalArcEndPoint_boundaries other (input d))) w
  change trineNormalizedEndpointEuclideanFrame ε other (input d) (t : ℝ)
    (show Fibre from A (e.symm (trineSpatialEuclideanPrincipal f T D (edge d, t) v))) =
      Complex.I • trineNormalizedEndpointEuclideanFrame ε other (input d) (t : ℝ)
        (show Fibre from A (e.symm v))
  rw [he, hFrozen]
  exact trineNormalizedEndpointEuclideanFrame_intertwines ε other (input d) t _

/-- The complete end-face readouts preserve the same actual fixed form as
the global spatial principal. -/
theorem trineSpatialNormalizedEndReadout_area (ε : ℝ) (other : Bool) (input : Bool → Bool)
    (hEnds : ∀ (d : Bool) t, f (edge d, t) = globalArcEndPoint other (input d))
    (d : Bool) (t : ChordInterval) (v w : H) :
    (inner ℂ (trineSpatialNormalizedEndReadout f T D ε other input d t v)
      (trineSpatialNormalizedEndReadout f T D ε other input d t w)).im =
        trineSpatialEuclideanForm f T D v w := by
  rw [trineSpatialNormalizedEndReadout_apply, trineSpatialNormalizedEndReadout_apply,
    trineNormalizedEndpointEuclideanFrame_area]
  change trineProductForm.eval₂ (globalArcEndPoint other (input d))
    (show Fibre from trineSpatialCenterFrame f T (edge d, t) ((trineSpatialReferenceCoordinates f T D).symm v))
    (show Fibre from trineSpatialCenterFrame f T (edge d, t) ((trineSpatialReferenceCoordinates f T D).symm w)) = _
  rw [← hEnds d t, trineSpatialCenterFrame_symplectic]
  rfl

/-- No continuity premise on the desired end readouts is needed. It follows
from the actual continuous chart frame, the constant native endpoint values,
and the explicit inverse-flow unitary path. -/
theorem continuous_trineSpatialNormalizedEndReadout (ε : ℝ) (other : Bool) (input : Bool → Bool)
    (hEnds : ∀ (d : Bool) t, f (edge d, t) = globalArcEndPoint other (input d)) (d : Bool) :
    Continuous fun t ↦ (trineSpatialNormalizedEndReadout f T D ε other input d t : H →L[ℝ] H) := by
  apply continuous_clm_apply.2
  intro v
  let p := globalArcEndPoint other (input d)
  let V (t : ChordInterval) : TangentSpace I₃ p :=
    tangentSpaceCast I₃ (f (edge d, t)) p
      (trineSpatialCenterFrame f T (edge d, t) ((trineSpatialReferenceCoordinates f T D).symm v))
  have hQ : Continuous (fun t : ChordInterval ↦
      ((edge d, t), (trineSpatialReferenceCoordinates f T D).symm v)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hT := (continuous_trineSpatialCenterFrame_totalSpace f T).comp hQ
  have hVt : Continuous (fun t : ChordInterval ↦ (⟨p, V t⟩ : TangentBundle I₃ TrineProduct)) := by
    refine hT.congr fun t ↦ ?_
    apply TotalSpace.ext
    · exact hEnds d t
    · apply heq_of_eq
      rfl
  have hV : Continuous V :=
    (FiberBundle.totalSpaceMk_isInducing Fibre (TangentSpace I₃) p).continuous_iff.mpr hVt
  have hUnitary : Continuous (fun t : ChordInterval ↦
      ((UnitaryGroup.toLinearIsometryEquiv (trineNormalizedEndUnitary ε (input d) (t : ℝ))).toContinuousLinearEquiv : H →L[ℂ] H)) :=
    UnitaryGroup.continuous_toLinearIsometryEquiv.comp
      ((continuous_trineNormalizedEndUnitary ε (input d)).comp continuous_subtype_val)
  have hc : Continuous (fun t : ChordInterval ↦
      UnitaryGroup.toLinearIsometryEquiv (trineNormalizedEndUnitary ε (input d) (t : ℝ))
        (trineEndpointEuclideanFrame other (input d) (V t))) :=
    hUnitary.clm_apply ((trineEndpointEuclideanFrame other (input d)).continuous.comp hV)
  refine hc.congr fun t ↦ ?_
  exact (trineSpatialNormalizedEndReadout_apply f T D ε other input d t v).symm

end JainFirst.Pairwise.TrineAmbient
