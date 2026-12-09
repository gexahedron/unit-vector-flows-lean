module

public import JainFirst.Pairwise.TrineSpatialIndexProjectionDecay
import all JainFirst.Pairwise.TrineSpatialMaslovBoundary

/-!
# Exact physical identification of the normalized limiting trace planes

At both end corners the actual trace plane is the physical brane tangent
read through the literal normalized frame. Thus common physical chord
readouts give the same actual limiting planes for two strips. These are
Lagrangian in the common Euclidean form, not merely limiting index data.
-/

public noncomputable section

open Bundle Complex Function Manifold Module Set TauCeti
open scoped ContDiff Manifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 Native.Slice.Block Native.StripAnalysis TiltedTorus TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "B" => trineArcBrane

variable (f : C(Q, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
  (A : ∀ q : Q, TangentSpace I₃ (f q) ≃L[ℝ] H)
  (hEdge : ∀ (j : Bool) (t : I), f (t, edge j) ∈ (B j).support)

local notation "Qend" => trineSpatialIndexNormalizedLimitPlanes f T A hEdge

/-- The measured actual limit is exactly the original tangent at the
literal corner in the actual inverse normalized frame. -/
theorem trineSpatialIndexNormalizedLimitPlanes_mem (out j : Bool) (v : H) :
    v ∈ Qend out j ↔ (B j).TangentAt (f (side out, edge j)) ((A (side out, edge j)).symm v) := by
  let q : Q := (side out, edge j)
  let E := trineMaslovSpatialReadout f T A q
  let P := trineSpatialIndexCompactTracePlane f T hEdge j (side out)
  have he := Submodule.mem_map_equiv P (e := E.toLinearEquiv) (x := v)
  change v ∈ Qend out j ↔ E.symm v ∈ P at he
  rw [show P = trineSpatialIndexCompactTracePlane f T hEdge j (side out) from rfl,
    trineSpatialIndexCompactTracePlane_mem] at he
  have hC : trineSpatialCenterFrame f T q (E.symm v) = (A q).symm v := by
    change trineSpatialCenterFrame f T q ((trineSpatialCenterFrame f T q).symm ((A q).symm v)) = _
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  change _ ↔ (B j).TangentAt (f q) (trineSpatialCenterFrame f T q (E.symm v)) at he
  rwa [hC] at he

/-- Both exact endpoint planes are Lagrangian because the actual
compactified corners lie on the literal embedded brane supports. -/
theorem trineSpatialIndexNormalizedLimitPlanes_lagrangian (form : SymplecticForm H)
    (hAω : ∀ q v w, form (A q v) (A q w) = trineProductForm.eval₂ (f q) v w)
    (out j : Bool) : form.IsLagrangian (Qend out j) := by
  let q : Q := (side out, edge j)
  let E := trineMaslovSpatialReadout f T A q
  let P := trineSpatialIndexCompactTracePlane f T hEdge j (side out)
  have hIso : form.IsIsotropic (Qend out j) := by
    apply SymplecticForm.isIsotropic_iff.mpr
    intro v hv w hw
    have hv' := (trineSpatialIndexNormalizedLimitPlanes_mem f T A hEdge out j v).mp hv
    have hw' := (trineSpatialIndexNormalizedLimitPlanes_mem f T A hEdge out j w).mp hw
    have hv₀ := (trineMaslovToIndexed_tangentAt_iff j (f q) (hEdge j (side out)) ((A q).symm v)).mpr hv'
    have hw₀ := (trineMaslovToIndexed_tangentAt_iff j (f q) (hEdge j (side out)) ((A q).symm w)).mpr hw'
    exact (trineMaslovIndexedFrame_area f A form hAω q v w).symm.trans
      (trineMaslovBlockTangent_isotropic _ _ _ hv₀ _ hw₀)
  apply hIso.isLagrangian_of_finrank
  have hDim : finrank ℝ (Qend out j) = 3 :=
    (P.equivMapOfInjective E.toLinearMap E.injective).finrank_eq.symm.trans
      (trineSpatialIndexCompactTracePlane_finrank f T hEdge j (side out))
  rw [hDim, finrank_real_eq_two_mul_finrank_complex]
  simp

/-- Two actual strips with identical prescribed chords and equal actual
physical normalized readouts along them have literally the same limiting
normalized tangent planes. -/
theorem trineSpatialIndexNormalizedLimitPlanes_eq_of_commonReadout
    {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
    (u v : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (S : StripProductTransport (trineSpatialIndexedMap v.map))
    (A : ∀ q : Q, TangentSpace I₃ (u.map q) ≃L[ℝ] H)
    (C : ∀ q : Q, TangentSpace I₃ (v.map q) ≃L[ℝ] H)
    (hAC : ∀ (out : Bool) (t : I) (w : Fibre), A (side out, t) w = C (side out, t) w)
    (out j : Bool) :
    trineSpatialIndexNormalizedLimitPlanes u.map T A (trineMaslovStripSupport u) out j =
      trineSpatialIndexNormalizedLimitPlanes v.map S C (trineMaslovStripSupport v) out j := by
  let q : Q := (side out, edge j)
  have hp : u.map q = v.map q := by
    cases out
    · exact (u.atInput (edge j)).trans (v.atInput (edge j)).symm
    · exact (u.atOutput (edge j)).trans (v.atOutput (edge j)).symm
  have hC (x : H) : ((A q).symm x : Fibre) = (C q).symm x := by
    apply (A q).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hAC out (edge j), ContinuousLinearEquiv.apply_symm_apply]
  ext x
  rw [trineSpatialIndexNormalizedLimitPlanes_mem, trineSpatialIndexNormalizedLimitPlanes_mem]
  let P (p : TrineProduct) (w : Fibre) : Prop := (B j).TangentAt p w
  change P (u.map q) ((A q).symm x) ↔ P (v.map q) ((C q).symm x)
  exact iff_of_eq ((congrArg (fun p ↦ P p ((A q).symm x)) hp).trans (congrArg (P (v.map q)) (hC x)))

end JainFirst.Pairwise.TrineAmbient
