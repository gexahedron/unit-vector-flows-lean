module

public import JainFirst.Pairwise.TrineSpatialCompactTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Pairwise.TrineSpatialCompactTubeGeometry
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Central derivative and symplectic form of the exact native spatial chart. -/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator ZeroAtInfty

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "P" => (Fin 3 → UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Indexed" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Fibre" => TrineArcFibre
local notation "Square" => (ChordInterval × ChordInterval)

variable (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))

/-- The central differential in the indexed sphere chart is the actual
rotation transport, not an arbitrary frame with the same target. -/
theorem trineSpatialCompactIndexedTube_mfderiv_zero (q : Square) (v : Indexed) :
    (mfderiv 𝓘(ℝ, Indexed) Iπ (fun w : Indexed ↦ trineSpatialCompactIndexedTube f T (q, w)) 0 v : Indexed) =
      T.tangentFromModel q v := by
  let K (w : Indexed) := trineSpatialCompactIndexedTube f T (q, w)
  let p := trineSpatialFeatures f T q
  let F := trineSpatialAmbientFeature f
  let A := fiberDerivative F (p, 0)
  let W : Indexed := mfderiv 𝓘(ℝ, Indexed) Iπ K (0 : Indexed) v
  have hK : MDifferentiableAt 𝓘(ℝ, Indexed) Iπ K 0 :=
    (contMDiff_trineSpatialCompactIndexedTube_fibre f T q).mdifferentiableAt (by simp)
  funext i
  let C : (Fin 3 → Vec3) →L[ℝ] (Fin 3 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Vec3) i)
  have he : (fun a : Indexed ↦ C (F (p, a))) = (fun a : Indexed ↦ ofLp (K a i : Vec3)) := by
    funext w
    exact congrArg ofLp (congrFun (congrFun (trineSpatialAmbientFeature_eq_tube f T q) w) i)
  have hA : HasFDerivAt (fun a : Indexed ↦ F (p, a)) A 0 :=
    hasFDerivAt_fiberDerivative F (p := (p, (0 : Indexed)))
      ((contDiff_trineSpatialAmbientFeature f).differentiable (by simp) _)
  have h := C.hasFDerivAt.comp (0 : Indexed) hA
  change HasFDerivAt (fun a : Indexed ↦ C (F (p, a))) (C.comp A) 0 at h
  rw [he] at h
  have hD : trineSpatialIndexedRawTangent (K 0) W i = C (A v) := by
    change trineSpatialIndexedRawTangent (K 0) (mfderiv 𝓘(ℝ, Indexed) Iπ K 0 v) i = _
    rw [trineSpatialIndexedRawTangent_mfderiv _ _ hK,
      mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv]
    exact DFunLike.congr_fun h.fderiv v
  have hq : K 0 = trineSpatialIndexedMap f q := trineSpatialCompactIndexedTube_zero f T q
  apply sphereRawTangent_injective' (trineSpatialIndexedMap f q i)
  change trineSpatialIndexedRawTangent (trineSpatialIndexedMap f q) W i =
    trineSpatialIndexedRawTangent (trineSpatialIndexedMap f q) (T.tangentFromModel q v) i
  exact ((congrArg (fun x : P ↦ trineSpatialIndexedRawTangent x W i) hq).symm.trans hD).trans
    (trineSpatialFiberDerivative_zero f T q v i)

/-- The original round symplectic form on the fixed native tuple model. -/
@[expose] def trineSpatialFibreForm (v w : Fibre) : ℝ :=
  trineProductForm.eval₂ (f (stripTransportMidpoint, stripTransportMidpoint)) v w

/-- The actual central rotation frame preserves the native symplectic form.
This does not identify the varying frozen complex structure with the round one. -/
theorem trineSpatialCenterFrame_area (q : Square) (v w : Fibre) :
    trineProductForm.eval₂ (f q) (trineSpatialCenterFrame f T q v) (trineSpatialCenterFrame f T q w) =
      trineSpatialFibreForm f v w := by
  let p := trineSpatialIndexedMap f (stripTransportMidpoint, stripTransportMidpoint)
  let g := T.rotations q
  let R := TiltedTorus.productRotation g
  let v₀ : TangentSpace Iπ p := (tangentSpaceCastModel Iπ p).symm (trineSpatialFibreEquiv v)
  let w₀ : TangentSpace Iπ p := (tangentSpaceCastModel Iπ p).symm (trineSpatialFibreEquiv w)
  let kv : Indexed := mfderiv Iπ Iπ R p v₀
  let kw : Indexed := mfderiv Iπ Iπ R p w₀
  have hR : R p = trineSpatialIndexedMap f q := T.rotation_base_eq q
  have hV : (T.tangentFromModel q (trineSpatialFibreEquiv v) : Indexed) = kv :=
    T.tangentFromModel_apply q _
  have hW : (T.tangentFromModel q (trineSpatialFibreEquiv w) : Indexed) = kw :=
    T.tangentFromModel_apply q _
  have hform := congrArg (fun σ : SmoothTwoForm Iπ P ↦ σ.eval₂ p v₀ w₀)
    (TiltedTorus.mpullback_productRotation_form g)
  change (SmoothForm.mpullback R R.contMDiff (sphereProductForm (Fin 3))).eval₂ p v₀ w₀ =
    (sphereProductForm (Fin 3)).eval₂ p v₀ w₀ at hform
  rw [SmoothForm.eval₂_mpullback] at hform
  have hs : (sphereProductForm (Fin 3)).eval₂ (trineSpatialIndexedMap f q) kv kw =
      (sphereProductForm (Fin 3)).eval₂ p v₀ w₀ :=
    (congrArg (fun x : P ↦ (sphereProductForm (Fin 3)).eval₂ x kv kw) hR).symm.trans hform
  have hb (a : Fibre) : mfderiv Iπ I₃ toTuple p (trineSpatialFibreEquiv a) = a := by
    rw [toTuple_derivative]
    rfl
  have hcenter (a : Fibre) : (trineSpatialCenterFrame f T q a : Fibre) =
      mfderiv Iπ I₃ toTuple (trineSpatialIndexedMap f q) (T.tangentFromModel q (trineSpatialFibreEquiv a)) :=
    DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe coordinateDiffeomorph
      (by simp) (x := trineSpatialIndexedMap f q)) _
  rw [hcenter, hcenter, hV, hW]
  change trineProductForm.eval₂ (toTuple (trineSpatialIndexedMap f q))
    (mfderiv Iπ I₃ toTuple (trineSpatialIndexedMap f q) kv)
    (mfderiv Iπ I₃ toTuple (trineSpatialIndexedMap f q) kw) = trineSpatialFibreForm f v w
  rw [toTuple_area, hs, ← toTuple_area]
  change trineProductForm.eval₂ (f (stripTransportMidpoint, stripTransportMidpoint))
    (mfderiv Iπ I₃ toTuple p (trineSpatialFibreEquiv v))
    (mfderiv Iπ I₃ toTuple p (trineSpatialFibreEquiv w)) = trineSpatialFibreForm f v w
  rw [hb, hb]
  rfl

/-- The actual native fibre derivative at zero is the declared original center frame. -/
theorem trineSpatialCompactTube_mfderiv_zero (q : Square) (v : Fibre) :
    (mfderiv 𝓘(ℝ, Fibre) I₃ (fun w : Fibre ↦ trineSpatialCompactTube f T (q, w)) 0 v : Fibre) =
      trineSpatialCenterFrame f T q v := by
  let K (a : Indexed) := trineSpatialCompactIndexedTube f T (q, a)
  let L := trineSpatialFibreEquiv
  have hK := (contMDiff_trineSpatialCompactIndexedTube_fibre f T q).mdifferentiableAt
    (by simp) (x := L 0)
  have hL : MDifferentiableAt 𝓘(ℝ, Fibre) 𝓘(ℝ, Indexed) (L : Fibre → Indexed) 0 :=
    L.toContinuousLinearMap.differentiableAt.mdifferentiableAt
  have hKL : MDifferentiableAt 𝓘(ℝ, Fibre) Iπ (K ∘ L) 0 := hK.comp 0 hL
  have hdL : mfderiv 𝓘(ℝ, Fibre) 𝓘(ℝ, Indexed) (L : Fibre → Indexed) 0 = L.toContinuousLinearMap :=
    L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv
  change (mfderiv 𝓘(ℝ, Fibre) I₃ (toTuple ∘ K ∘ L) 0 v : Fibre) = _
  rw [mfderiv_comp_apply _ (contMDiff_toTuple.mdifferentiableAt (by simp)) hKL,
    mfderiv_comp_apply _ hK hL, hdL]
  let a : Indexed := mfderiv 𝓘(ℝ, Indexed) Iπ K (L 0) (L v)
  have hA : a = T.tangentFromModel q (L v) := by
    change (mfderiv 𝓘(ℝ, Indexed) Iπ K (L 0) (L v) : Indexed) = _
    rw [map_zero]
    exact trineSpatialCompactIndexedTube_mfderiv_zero f T q (L v)
  have hQ : K (L 0) = trineSpatialIndexedMap f q := by
    rw [map_zero]
    exact trineSpatialCompactIndexedTube_zero f T q
  change (mfderiv Iπ I₃ toTuple (K (L 0)) a : Fibre) = _
  have h := congrArg (fun x : P ↦ (mfderiv Iπ I₃ toTuple x a : Fibre)) hQ
  refine h.trans ?_
  rw [hA]
  exact (DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe coordinateDiffeomorph
    (by simp) (x := trineSpatialIndexedMap f q)) _).symm

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Every realization of this compact spatial chart has the same exact
original tangent transport at the central strip. -/
theorem trineSpatialStripTube_frame_zero {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators} (u : Strip D input output)
    (T₀ : StripProductTransport (trineSpatialIndexedMap u.map)) (δ : ℝ)
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes u.map T₀ (trineSpatialStripEdges u)))
    (hS : S.compactTube = trineSpatialCompactTube u.map T₀) (w : ℝ × ℝ) (hw : w ∈ closedStrip)
    (v : Fibre) : (S.frame 0 w).symm v =
      (trineSpatialCenterFrame u.map T₀ (stripParameter w.1, chordParameter w.2) v : Fibre) := by
  classical
  let q := (stripParameter w.1, chordParameter w.2)
  have hb : (0 : Fibre) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  have hv : S.value 0 ⟨w, hw⟩ = 0 := by simp
  have hFrame : (S.frame 0 w : Fibre ≃L[ℝ] Fibre) = S.tube_frame w 0 hb := by
    have h := S.frame_eq_tubeFrame S.zero_mem_region hw
    let F (z : Fibre) : Fibre ≃L[ℝ] Fibre :=
      if hz : z ∈ ball 0 S.radius then S.tube_frame w z hz else ContinuousLinearEquiv.refl ℝ Fibre
    have he (z : Fibre) (hz : z ∈ ball 0 S.radius) : F z = S.tube_frame w z hz := by simp only [F, dite_eq_left hz]
    refine h.trans ((he _ _).symm.trans ?_)
    rw [hv, he 0 hb]
  have hTube : (fun a : Fibre ↦ S.tube (w, a)) =
      fun a : Fibre ↦ trineSpatialCompactTube u.map T₀ (q, a) := by
    funext a
    rw [← S.compactTube_pullback, hS]
  have hd : (S.tube_frame w 0 hb).symm v =
      mfderiv 𝓘(ℝ, Fibre) I₃ (fun a ↦ S.tube (w, a)) 0 v := S.tube_frame_symm _ _ _ _
  change (S.frame 0 w : Fibre ≃L[ℝ] Fibre).symm v = _
  rw [hFrame]
  refine hd.trans ?_
  change (mfderiv 𝓘(ℝ, Fibre) I₃ (fun a : Fibre ↦ S.tube (w, a)) 0 v : Fibre) = _
  rw [hTube]
  exact trineSpatialCompactTube_mfderiv_zero u.map T₀ q v

end JainFirst.Pairwise.TrineAmbient
