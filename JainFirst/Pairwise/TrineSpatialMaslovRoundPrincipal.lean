module

public import JainFirst.Pairwise.TrineSpatialMaslovBoundary
public import JainFirst.Pairwise.TrineSpatialCompatiblePrincipal
public import JainFirst.Pairwise.TrineSpatialMaslovCompatibleGauge
public import JainFirst.Native.SliceBlockGeometry
public import JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-!
# The genuine round structure in the normalized native strip frame

Reading the round structure through the actual normalized tangent frame and
the literal derivative of tuple regrouping produces a continuous compatible
family on the same Euclidean fibre. The original and round structures are
not identified. This family is the target of their compatible gauge homotopy.
-/

@[expose] public noncomputable section

open Bundle Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "P" => Fin 3 → UnitSphere
local notation "V" => Fin 3 → EuclideanSpace ℝ (Fin 2)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "Jround" => potentialProductStructure (Fin 3)

/-- Continuity of the actual inverse of a family of bounded equivalences. -/
theorem continuous_trineMaslov_equiv_symm {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : X → E ≃L[ℝ] F) (he : Continuous fun x ↦ (e x : E →L[ℝ] F)) :
    Continuous fun x ↦ ((e x).symm : F →L[ℝ] E) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hinv : ContinuousAt (fun m : E →L[ℝ] F ↦ m.inverse) (e x : E →L[ℝ] F) := by
    have h : (e x : E →L[ℝ] F).IsInvertible := ContinuousLinearMap.isInvertible_equiv
    exact ((contDiffAt_id : ContDiffAt ℝ 1 id (e x : E →L[ℝ] F)).clm_inverse h).continuousAt
  simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
    hinv.comp (f := fun q : X ↦ (e q : E →L[ℝ] F)) (x := x) (he.continuousAt (x := x))

variable (f : C(Q, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
  (A : ∀ q : Q, TangentSpace I₃ (f q) ≃L[ℝ] H)

/-- The normalized tangent frame, in the original spatial model fibres. -/
def trineMaslovSpatialReadout (q : Q) : Fibre ≃L[ℝ] H :=
  (trineSpatialCenterFrame f T q).trans (A q)

/-- The actual inverse normalized frame into the indexed sphere tangent. -/
def trineMaslovIndexedFrame (q : Q) : H ≃L[ℝ] TangentSpace Iπ (trineSpatialIndexedMap f q) :=
  (A q).symm.trans (trineMaslovToIndexed (f q))

/-- The inverse normalized Euclidean frame is continuous in the actual indexed
tangent bundle. No continuity of coordinate charts across sphere poles is assumed. -/
theorem continuous_trineMaslovIndexedFrame_totalSpace
    (hA : Continuous fun q ↦ (A q).toContinuousLinearMap.comp (trineSpatialCenterFrame f T q).toContinuousLinearMap) :
    Continuous fun z : Q × H ↦
      (⟨trineSpatialIndexedMap f z.1, trineMaslovIndexedFrame f A z.1 z.2⟩ : TangentBundle Iπ P) := by
  have hC : Continuous fun q ↦ (trineMaslovSpatialReadout f T A q : Fibre →L[ℝ] H) := hA
  have hI := continuous_trineMaslov_equiv_symm (trineMaslovSpatialReadout f T A) hC
  have hX : Continuous (fun z : Q × H ↦
      (z.1, (trineMaslovSpatialReadout f T A z.1).symm z.2)) :=
    continuous_fst.prodMk ((hI.comp continuous_fst).clm_apply continuous_snd)
  have h := (contMDiff_toPi.continuous_tangentMap (by simp)).comp
    ((continuous_trineSpatialCenterFrame_totalSpace f T).comp hX)
  refine h.congr fun z ↦ ?_
  apply TotalSpace.ext
  · rfl
  · apply heq_of_eq
    change (mfderiv I₃ Iπ toPi (f z.1) (trineSpatialCenterFrame f T z.1
      ((trineMaslovSpatialReadout f T A z.1).symm z.2)) : V) = trineMaslovIndexedFrame f A z.1 z.2
    rw [trineMaslovIndexedFrame, ContinuousLinearEquiv.trans_apply]
    change (mfderiv I₃ Iπ toPi (f z.1) (trineSpatialCenterFrame f T z.1
      ((trineMaslovSpatialReadout f T A z.1).symm z.2)) : V) =
      (trineMaslovToIndexed (f z.1) ((A z.1).symm z.2) : V)
    rw [trineMaslovToIndexed_apply]
    congr 1
    let e := trineSpatialCenterFrame f T z.1
    change e (e.symm ((A z.1).symm z.2)) = (A z.1).symm z.2
    exact e.apply_symm_apply _

/-- The actual indexed frame carries the same native symplectic form. -/
theorem trineMaslovIndexedFrame_area (form : SymplecticForm H)
    (hA : ∀ q v w, form (A q v) (A q w) = trineProductForm.eval₂ (f q) v w)
    (q : Q) (v w : H) :
    (sphereProductForm (Fin 3)).eval₂ (trineSpatialIndexedMap f q)
      (trineMaslovIndexedFrame f A q v) (trineMaslovIndexedFrame f A q w) = form v w := by
  change (sphereProductForm (Fin 3)).eval₂ (toPi (f q))
    (trineMaslovToIndexed (f q) ((A q).symm v)) (trineMaslovToIndexed (f q) ((A q).symm w)) = _
  rw [trineMaslovToIndexed_area, ← hA q, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The genuine round structure read in the actual normalized Euclidean fibre. -/
def trineMaslovRoundPrincipal (q : Q) : AlmostComplexStructure H :=
  ((Jround).almostComplexStructureAt (trineSpatialIndexedMap f q)).transport
    (trineMaslovIndexedFrame f A q).symm.toLinearEquiv

theorem trineMaslovRoundPrincipal_apply (q : Q) (v : H) :
    trineMaslovRoundPrincipal f A q v = (trineMaslovIndexedFrame f A q).symm
      (Jround (trineSpatialIndexedMap f q) (trineMaslovIndexedFrame f A q v)) := by
  rw [trineMaslovRoundPrincipal, AlmostComplexStructure.transport_apply]
  rfl

/-- It is compatible with the same actual symplectic form as the variable
principal; this follows from round geometry plus the actual symplectic frame. -/
theorem trineMaslovRoundPrincipal_compatible (form : SymplecticForm H)
    (hA : ∀ q v w, form (A q v) (A q w) = trineProductForm.eval₂ (f q) v w) (q : Q) :
    form.Compatible (trineMaslovRoundPrincipal f A q) := by
  let J := trineMaslovRoundPrincipal f A q
  let e := trineMaslovIndexedFrame f A q
  let p := trineSpatialIndexedMap f q
  have he (v : H) : e (J v) = Jround p (e v) := by
    rw [show J v = e.symm (Jround p (e v)) from trineMaslovRoundPrincipal_apply f A q v,
      ContinuousLinearEquiv.apply_symm_apply]
  have hω := trineMaslovIndexedFrame_area f A form hA q
  have hr := productStructure_compatible (Fin 3)
  apply SymplecticForm.Compatible.of_tames
  · apply (form.invariant_iff J).mpr
    intro v w
    rw [← hω (J v) (J w), ← hω v w, he, he]
    exact SmoothTwoForm.invariant_iff.mp hr.invariant p (e v) (e w)
  · intro v hv
    change 0 < form v (J v)
    rw [← hω v (J v), he]
    apply SmoothTwoForm.tames_iff.mp hr.tames p
    exact fun h ↦ hv (e.injective (h.trans (map_zero e).symm))

/-- Joint continuity is inherited from the real smooth round tangent structure
and the actual continuous indexed frame, not from arbitrary choices of bases. -/
theorem continuous_trineMaslovRoundPrincipal
    (hA : Continuous fun q ↦ (A q).toContinuousLinearMap.comp (trineSpatialCenterFrame f T q).toContinuousLinearMap) :
    Continuous (trineMaslovRoundPrincipal f A) := by
  rw [AlmostComplexStructure.continuous_iff]
  let u := trineSpatialIndexedMap f
  have hJ : Continuous (fun q : Q ↦ TotalSpace.mk' (V →L[ℝ] V)
      (E := fun p : P ↦ TangentSpace Iπ p →L[ℝ] TangentSpace Iπ p)
      (u q) ((Jround).toEndomorphism (u q))) :=
    (Jround).toEndomorphism.contMDiff.continuous.comp u.continuous
  have hc := continuous_stripPrincipal_in_frame u (trineMaslovIndexedFrame f A)
    (continuous_trineMaslovIndexedFrame_totalSpace f T A hA)
    (fun q ↦ (Jround).toEndomorphism (u q)) hJ
  refine hc.congr fun q ↦ ?_
  apply ContinuousLinearMap.ext
  intro v
  exact (trineMaslovRoundPrincipal_apply f A q v).symm

/-- This actual round principal is a continuous family on the full square. -/
def trineMaslovRoundPrincipalMap
    (hA : Continuous fun q ↦ (A q).toContinuousLinearMap.comp (trineSpatialCenterFrame f T q).toContinuousLinearMap) :
    C(Q, AlmostComplexStructure H) :=
  ⟨trineMaslovRoundPrincipal f A, continuous_trineMaslovRoundPrincipal f T A hA⟩

end JainFirst.Pairwise.TrineAmbient
