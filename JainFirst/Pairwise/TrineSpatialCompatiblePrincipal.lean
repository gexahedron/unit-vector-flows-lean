module

public import JainFirst.Pairwise.TrineSpatialCompactTubeCentralFrame
public import JainFirst.Pairwise.TrineEndpointComplexFrame
public import JainFirst.Native.StripAnalysis.StripCompatibleComplexCoordinates
public import JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity
public import TauCeti.Topology.VectorBundle.Hom
public import JainFirst.Native.StripAnalysis.StripContinuousPrincipalReadout
import all JainFirst.Pairwise.TrineSpatialCompactTubeChart
import all JainFirst.Pairwise.TrineProductReindex
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The actual compatible principal family of the original trine spatial chart

The given time-dependent structure is pulled back by the actual central
chart derivative. It is compatible with one fixed native model form on the
whole compactified square. The structure is not assumed to be round away
from its frozen endpoint neighbourhoods.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "P" => Fin 3 → UnitSphere
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Indexed" => Fin 3 → EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)

variable (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))

/-- The nondegenerate native form at the fixed midpoint, in its actual model. -/
def trineSpatialModelSymplecticForm : SymplecticForm Fibre :=
  (ambientForm_nondegenerate.symplecticFormAt (f (stripTransportMidpoint, stripTransportMidpoint))).transport
    (tangentSpaceCastModel I₃ (f (stripTransportMidpoint, stripTransportMidpoint))).toLinearEquiv

/-- Its pairing is precisely the fixed form already preserved by the central derivative. -/
theorem trineSpatialModelSymplecticForm_apply (v w : Fibre) :
    trineSpatialModelSymplecticForm f v w = trineSpatialFibreForm f v w := by
  rw [trineSpatialModelSymplecticForm, SymplecticForm.transport_apply,
    SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  rfl

/-- The actual central frame preserves this genuine symplectic form. -/
theorem trineSpatialCenterFrame_symplectic (q : Square) (v w : Fibre) :
    trineProductForm.eval₂ (f q) (trineSpatialCenterFrame f T q v) (trineSpatialCenterFrame f T q w) =
      trineSpatialModelSymplecticForm f v w :=
  (trineSpatialCenterFrame_area f T q v w).trans (trineSpatialModelSymplecticForm_apply f v w).symm

/-- The original actual time-dependent structure in the native spatial model,
including its two compactified endpoint faces. -/
def trineSpatialCompactPrincipal (D : StripData trineProductForm) (q : Square) :
    AlmostComplexStructure Fibre :=
  (D.complexStructure.almostComplexStructureAt ((q.2 : ℝ), f q)).transport
    (trineSpatialCenterFrame f T q).symm.toLinearEquiv

theorem trineSpatialCompactPrincipal_apply (D : StripData trineProductForm) (q : Square) (v : Fibre) :
    trineSpatialCompactPrincipal f T D q v = (trineSpatialCenterFrame f T q).symm
      (D.complexStructure.tangentEndomorphism ((q.2 : ℝ), f q) (trineSpatialCenterFrame f T q v)) := by
  rw [trineSpatialCompactPrincipal, AlmostComplexStructure.transport_apply]
  rfl

/-- Principal compatibility is derived from the actual datum and chart; it is
not a premise saying the operator has already been normalized. -/
theorem trineSpatialCompactPrincipal_compatible (D : StripData trineProductForm) (q : Square) :
    (trineSpatialModelSymplecticForm f).Compatible (trineSpatialCompactPrincipal f T D q) := by
  let B := trineSpatialCompactPrincipal f T D q
  let E := trineSpatialCenterFrame f T q
  let J := D.complexStructure.tangentEndomorphism ((q.2 : ℝ), f q)
  have he (v : Fibre) : E (B v) = J (E v) := by
    change E (E.symm (J (E v))) = J (E v)
    exact E.apply_symm_apply _
  apply SymplecticForm.Compatible.of_tames
  · apply ((trineSpatialModelSymplecticForm f).invariant_iff B).2
    intro v w
    rw [← trineSpatialCenterFrame_symplectic f T q (B v) (B w),
      ← trineSpatialCenterFrame_symplectic f T q v w, he, he]
    exact D.invariant _ _ _ _
  · intro v hv
    change 0 < trineSpatialModelSymplecticForm f v (B v)
    rw [← trineSpatialCenterFrame_symplectic f T q v (B v), he]
    apply D.tame
    intro hz
    exact hv (E.injective (hz.trans (map_zero E).symm))

/-- The actual central frame is jointly continuous into the native tangent
bundle on the entire compact square. -/
theorem continuous_trineSpatialCenterFrame_totalSpace :
    Continuous (fun z : Square × Fibre ↦
      (⟨f z.1, trineSpatialCenterFrame f T z.1 z.2⟩ : TangentBundle I₃ TrineProduct)) := by
  have hT := T.continuous_tangentFromModel_totalSpace.comp
    (continuous_fst.prodMk (trineSpatialFibreEquiv.continuous.comp continuous_snd))
  have h := (contMDiff_toTuple.continuous_tangentMap (by simp)).comp hT
  refine h.congr fun z ↦ ?_
  apply TotalSpace.ext
  · exact toTuple_toPi (f z.1)
  · apply heq_of_eq
    change (mfderiv Iπ I₃ toTuple (trineSpatialIndexedMap f z.1)
      (T.tangentFromModel z.1 (trineSpatialFibreEquiv z.2)) : Fibre) =
        trineSpatialCenterFrame f T z.1 z.2
    exact (toTuple_derivative _ _).trans (trineSpatialTupleDerivative_apply _ _).symm

/-- The actual compatible principal extends continuously through both
compactified ends; this is derived from the native smooth datum and frame. -/
theorem continuous_trineSpatialCompactPrincipal (D : StripData trineProductForm) :
    Continuous fun q ↦ (trineSpatialCompactPrincipal f T D q).toLinearMap.toContinuousLinearMap := by
  have hD : Continuous (fun q : Square ↦ TotalSpace.mk' (Fibre →L[ℝ] Fibre)
      (E := fun p : TrineProduct ↦ TangentSpace I₃ p →L[ℝ] TangentSpace I₃ p)
      (f q) (D.complexStructure.tangentEndomorphism ((q.2 : ℝ), f q))) :=
    D.complexStructure.contMDiff_tangentEndomorphism.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk f.continuous)
  have hc := continuous_stripPrincipal_in_frame f (trineSpatialCenterFrame f T)
    (continuous_trineSpatialCenterFrame_totalSpace f T)
    (fun q ↦ D.complexStructure.tangentEndomorphism ((q.2 : ℝ), f q)) hD
  refine hc.congr fun q ↦ ?_
  apply ContinuousLinearMap.ext
  intro v
  exact (trineSpatialCompactPrincipal_apply f T D q v).symm

/-- One fixed Euclidean complex identification of the genuine model fibre.
Only the reference structure at its midpoint is used to choose this map. -/
theorem exists_trineSpatialReferenceCoordinates (D : StripData trineProductForm) :
    ∃ e : Fibre ≃L[ℝ] H,
      (∀ v, e (trineSpatialCompactPrincipal f T D (stripTransportMidpoint, stripTransportMidpoint) v) =
        Complex.I • e v) ∧
      (∀ v w, (inner ℂ (e v) (e w)).im = trineSpatialModelSymplecticForm f v w) := by
  apply exists_compatible_euclidean_complex_equiv
    (trineSpatialCompactPrincipal_compatible f T D (stripTransportMidpoint, stripTransportMidpoint))
  simp [TrineArcFibre]

/-- The fixed physical-to-Euclidean reference readout. -/
def trineSpatialReferenceCoordinates (D : StripData trineProductForm) : Fibre ≃L[ℝ] H :=
  Classical.choose (exists_trineSpatialReferenceCoordinates f T D)

theorem trineSpatialReferenceCoordinates_area (D : StripData trineProductForm) (v w : Fibre) :
    (inner ℂ (trineSpatialReferenceCoordinates f T D v)
      (trineSpatialReferenceCoordinates f T D w)).im = trineSpatialModelSymplecticForm f v w :=
  (Classical.choose_spec (exists_trineSpatialReferenceCoordinates f T D)).2 v w

/-- The fixed Euclidean symplectic form is the transported actual native one. -/
def trineSpatialEuclideanForm (D : StripData trineProductForm) : SymplecticForm H :=
  (trineSpatialModelSymplecticForm f).transport (trineSpatialReferenceCoordinates f T D).toLinearEquiv

theorem trineSpatialEuclideanForm_apply (D : StripData trineProductForm) (v w : H) :
    (inner ℂ v w).im = trineSpatialEuclideanForm f T D v w := by
  change (inner ℂ v w).im = trineSpatialModelSymplecticForm f
    ((trineSpatialReferenceCoordinates f T D).symm v) ((trineSpatialReferenceCoordinates f T D).symm w)
  rw [← trineSpatialReferenceCoordinates_area f T D,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]


/-- The actual principal in the fixed Euclidean fibre. It is still variable. -/
def trineSpatialEuclideanPrincipal (D : StripData trineProductForm) (q : Square) :
    AlmostComplexStructure H :=
  (trineSpatialCompactPrincipal f T D q).transport (trineSpatialReferenceCoordinates f T D).toLinearEquiv

theorem trineSpatialEuclideanPrincipal_compatible (D : StripData trineProductForm) (q : Square) :
    (trineSpatialEuclideanForm f T D).Compatible (trineSpatialEuclideanPrincipal f T D q) :=
  (trineSpatialCompactPrincipal_compatible f T D q).transport
    (trineSpatialReferenceCoordinates f T D).toLinearEquiv

theorem continuous_trineSpatialEuclideanPrincipal (D : StripData trineProductForm) :
    Continuous fun q ↦ (trineSpatialEuclideanPrincipal f T D q).toLinearMap.toContinuousLinearMap := by
  let e := trineSpatialReferenceCoordinates f T D
  have hc : Continuous (fun q ↦ e.toContinuousLinearMap.comp
      ((trineSpatialCompactPrincipal f T D q).toLinearMap.toContinuousLinearMap.comp
        e.symm.toContinuousLinearMap)) :=
    continuous_const.clm_comp ((continuous_trineSpatialCompactPrincipal f T D).clm_comp continuous_const)
  refine hc.congr fun q ↦ ?_
  apply ContinuousLinearMap.ext
  intro v
  change e (trineSpatialCompactPrincipal f T D q (e.symm v)) =
    trineSpatialEuclideanPrincipal f T D q v
  rw [trineSpatialEuclideanPrincipal, AlmostComplexStructure.transport_apply]
  rfl

end JainFirst.Pairwise.TrineAmbient
