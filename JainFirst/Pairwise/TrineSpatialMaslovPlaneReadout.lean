module

public import JainFirst.Pairwise.TrineSpatialMaslovRoundFrame
public import JainFirst.Pairwise.TrineSpatialMaslovFrameHomotopy
import all JainFirst.Pairwise.TrineSpatialCompactTubeChart
import all JainFirst.Pairwise.TrineSpatialMaslovBoundary
import all JainFirst.Pairwise.TrineSpatialMaslovRoundFrame

/-!
# Identification of each actual normalized trace with its block tangent plane

The normalized analytic trace is precisely the image of the original spatial
trace in the actual Euclidean readout. Reading it through the constructed
round frame recovers the literal indexed block support tangent. The
transverse compatible gauge cancels with its actual inverse, not merely on
a hypothetical comparison of index classes.
-/

@[expose] public noncomputable section

open Bundle Complex Function Manifold Module Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 Native.Slice.Block Native.StripAnalysis TiltedTorus TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "P" => Fin 3 → UnitSphere
local notation "V" => Fin 3 → EuclideanSpace ℝ (Fin 2)
local notation "F" => Fin 3 → ℂ
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "K" => stripLabels (vertexTorus 0) trine
local notation "edge" b:max => (ite (b = true) chordFinish chordStart : ChordInterval)

variable (f : C(Q, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
  (A : ∀ q : Q, TangentSpace I₃ (f q) ≃L[ℝ] H)
  (hEdge : ∀ (b : Bool) t, f (t, edge b) ∈ (trineArcBrane b).support)

/-- The actual boundary plane in the normalized Euclidean frame, on the
exact finite strip trace domain. -/
def trineMaslovNormalizedPlanes (b : Bool) (s : ℝ) : Submodule ℝ H :=
  (trineSpatialPlanes f T (fun b s ↦ hEdge b (stripParameter s)) b s).map
    (trineMaslovSpatialReadout f T A (trineSpatialEdge b s)).toLinearMap

/-- The projected trace plane reads exactly the tangent of the original native
label at the actual finite edge point. -/
theorem trineMaslovNormalizedPlanes_mem (b : Bool) (s : ℝ) (v : H) :
    v ∈ trineMaslovNormalizedPlanes f T A hEdge b s ↔
      (trineArcBrane b).TangentAt (f (trineSpatialEdge b s)) ((A (trineSpatialEdge b s)).symm v) := by
  let q := trineSpatialEdge b s
  let e := trineMaslovSpatialReadout f T A q
  have h := Submodule.mem_map_equiv (trineSpatialPlanes f T (fun b s ↦ hEdge b (stripParameter s)) b s)
    (e := e.toLinearEquiv) (x := v)
  change v ∈ trineMaslovNormalizedPlanes f T A hEdge b s ↔
      (e.symm v) ∈ trineSpatialPlanes f T (fun b s ↦ hEdge b (stripParameter s)) b s at h
  rw [trineSpatialPlanes_mem] at h
  have he : trineSpatialCenterFrame f T q (e.symm v) = (A q).symm v := by
    change trineSpatialCenterFrame f T q ((trineSpatialCenterFrame f T q).symm ((A q).symm v)) = _
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  change _ ↔ (trineArcBrane b).TangentAt (f q) (trineSpatialCenterFrame f T q (e.symm v)) at h
  rwa [he] at h

/-- Reading the normalized Euclidean trace in its actual indexed tangent
recovers the exact block support tangent, including the swapped label. -/
theorem trineMaslovNormalizedPlanes_map_indexed (b : Bool) (s : ℝ) :
    (trineMaslovNormalizedPlanes f T A hEdge b s).map
      (trineMaslovIndexedFrame f A (trineSpatialEdge b s)).toLinearMap =
      trineMaslovBlockTangent (!b) ⟨trineSpatialIndexedMap f (trineSpatialEdge b s),
        (trineMaslovToIndexed_mem b _).mpr (hEdge b (stripParameter s))⟩ := by
  let q := trineSpatialEdge b s
  let e := trineMaslovIndexedFrame f A q
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  have hv : e v ∈ (trineMaslovNormalizedPlanes f T A hEdge b s).map e.toLinearMap ↔
      v ∈ trineMaslovNormalizedPlanes f T A hEdge b s := by
    constructor
    · rintro ⟨x, hx, hr⟩
      exact e.injective hr ▸ hx
    · exact fun hz ↦ ⟨v, hz, rfl⟩
  change e v ∈ (trineMaslovNormalizedPlanes f T A hEdge b s).map e.toLinearMap ↔ _
  rw [hv, trineMaslovNormalizedPlanes_mem]
  change (trineArcBrane b).TangentAt (f q) ((A q).symm v) ↔
    trineMaslovToIndexed (f q) ((A q).symm v) ∈ _
  exact (trineMaslovToIndexed_tangentAt_iff b (f q) (hEdge b (stripParameter s)) ((A q).symm v)).symm

/-- The finite normalized trace is Lagrangian in the fixed Euclidean form,
using the literal native Lagrangian tangents. -/
theorem trineMaslovNormalizedPlanes_lagrangian (form : SymplecticForm H)
    (hAω : ∀ q v w, form (A q v) (A q w) = trineProductForm.eval₂ (f q) v w)
    (b : Bool) (s : ℝ) : form.IsLagrangian (trineMaslovNormalizedPlanes f T A hEdge b s) := by
  let q := trineSpatialEdge b s
  let e := trineMaslovIndexedFrame f A q
  let PL := trineMaslovNormalizedPlanes f T A hEdge b s
  have hIso : form.IsIsotropic PL := by
    apply SymplecticForm.isIsotropic_iff.mpr
    intro v hv w hw
    have hV : e v ∈ PL.map e.toLinearMap := ⟨v, hv, rfl⟩
    have hW : e w ∈ PL.map e.toLinearMap := ⟨w, hw, rfl⟩
    change e v ∈ (trineMaslovNormalizedPlanes f T A hEdge b s).map
      (trineMaslovIndexedFrame f A (trineSpatialEdge b s)).toLinearMap at hV
    change e w ∈ (trineMaslovNormalizedPlanes f T A hEdge b s).map
      (trineMaslovIndexedFrame f A (trineSpatialEdge b s)).toLinearMap at hW
    rw [trineMaslovNormalizedPlanes_map_indexed] at hV hW
    exact (trineMaslovIndexedFrame_area f A form hAω q v w).symm.trans
      (trineMaslovBlockTangent_isotropic _ _ _ hV _ hW)
  apply hIso.isLagrangian_of_finrank
  let R := trineSpatialPlanes f T (fun b s ↦ hEdge b (stripParameter s)) b s
  let E := trineMaslovSpatialReadout f T A q
  have hdim : finrank ℝ PL = 3 :=
    (R.equivMapOfInjective E.toLinearMap E.injective).finrank_eq.symm.trans
      (trineSpatialPlanes_finrank f T _ b s)
  rw [hdim, finrank_real_eq_two_mul_finrank_complex]
  simp

variable (hAc : Continuous fun q ↦ (A q).toContinuousLinearMap.comp (trineSpatialCenterFrame f T q).toContinuousLinearMap)
  (form : SymplecticForm H) (hform : ∀ v w, (inner ℂ v w).im = form v w)
  (hAω : ∀ q v w, form (A q v) (A q w) = trineProductForm.eval₂ (f q) v w)

/-- The transformed finite trace gives precisely the block determinant plane
when read through the constructed round frame. Both gauge and complex-model
changes are exact at the level of the actual real submodules. -/
theorem trineMaslovRoundComplexFrame_map_plane (b : Bool) (s : ℝ) :
    let q := trineSpatialEdge b s
    let C₁ := trineMaslovRoundGauge f T A hAc form hform hAω (1, q)
    let Φ := trineMaslovRoundComplexFrame f T A hAc form hform hAω q
    (((trineMaslovNormalizedPlanes f T A hEdge b s).map C₁.toLinearMap).map
      (trineMaslovComplexModel.toLinearMap.restrictScalars ℝ)).map
        (Φ.toLinearMap.restrictScalars ℝ) =
      trineMaslovBlockComplexPlane (!b) ⟨trineSpatialIndexedMap f q,
        (trineMaslovToIndexed_mem b _).mpr (hEdge b (stripParameter s))⟩ := by
  let q := trineSpatialEdge b s
  let C₁ := trineMaslovRoundGauge f T A hAc form hform hAω (1, q)
  let Φ := trineMaslovRoundComplexFrame f T A hAc form hform hAω q
  let p : K (!b) := ⟨trineSpatialIndexedMap f q, (trineMaslovToIndexed_mem b _).mpr (hEdge b (stripParameter s))⟩
  let PL := trineMaslovNormalizedPlanes f T A hEdge b s
  let M := sphereProductComplexCoordinateFrame (Fin 3) p.val
  let E := trineMaslovIndexedFrame f A q
  change (((PL.map C₁.toLinearMap).map (trineMaslovComplexModel.toLinearMap.restrictScalars ℝ)).map
    (Φ.toLinearMap.restrictScalars ℝ)) = trineMaslovBlockComplexPlane (!b) p
  rw [trineMaslovBlockComplexPlane_coordinate_map]
  have he : PL.map E.toLinearMap = trineMaslovBlockTangent (!b) p :=
    trineMaslovNormalizedPlanes_map_indexed f T A hEdge b s
  rw [← he, ← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change Φ (trineMaslovComplexModel (C₁ x)) = M (E x)
  rw [trineMaslovRoundComplexFrame_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

end JainFirst.Pairwise.TrineAmbient
