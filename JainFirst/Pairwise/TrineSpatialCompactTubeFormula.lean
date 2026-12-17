module

public import JainFirst.Pairwise.TrineSpatialCompactTubeGeometry
public import JainFirst.Floer.V4.PairExistence.StripProductTransport
public import JainFirst.Floer.V4.PairExistence.CompactRoundProductFiber
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.TiltedTorusRotations
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Compactified physical features of an original-frame trine strip

The actual sphere coordinates, rotation matrices and transverse coordinate
form a compact parameter space for the common finite-dimensional fibre
formula. Its central derivative is the original transport, not a pulled-back
Hamiltonian datum. One uniform positive fibre radius follows.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "R³" => (Fin 3 → ℝ)
local notation "P" => (Fin 3 → UnitSphere)
local notation "Raw" => (Fin 3 → R³)
local notation "Rot" => (Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Features" => (ℝ × (Raw × Rot))

/-- The actual compactified strip in the indexed sphere notation, with no change of map. -/
def trineSpatialIndexedMap (f : C(Square, TrineProduct)) : C(Square, P) :=
  ⟨toPi ∘ f, contMDiff_toPi.continuous.comp f.continuous⟩

@[simp] theorem trineSpatialIndexedMap_apply (f : C(Square, TrineProduct)) (q : Square) :
    trineSpatialIndexedMap f q = toPi (f q) := rfl

/-- Exact compact rotation transport for the unmodified smooth strip. -/
theorem exists_trineSpatialTransport (f : C(Square, TrineProduct))
    (hf : ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap f) closedStrip) :
    Nonempty (StripProductTransport (trineSpatialIndexedMap f)) :=
  exists_stripProductTransport _ (contMDiff_toPi.comp_contMDiffOn hf)

variable (f : C(Square, TrineProduct))
local notation "U" => trineSpatialIndexedMap f
local notation "base" => (U (stripTransportMidpoint, stripTransportMidpoint))

/-- Physical readout at the fixed midpoint of the strip. -/
def trineSpatialFixedRawDirection : Fibre →L[ℝ] Raw :=
  ContinuousLinearMap.pi fun i ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      ((mfderiv (𝓡 2) 𝓘(ℝ, Vec3) (fun x : UnitSphere ↦ (x : Vec3)) (base i)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) i).comp
          (tangentSpaceCastModel Iπ base).symm.toContinuousLinearMap))

/-- Physical tangent coordinates as a smooth finite function of matrix and model direction. -/
def trineSpatialDirection (R : Rot) (v : Fibre) : Raw :=
  fun i ↦ R i *ᵥ trineSpatialFixedRawDirection f v i

theorem contDiff_trineSpatialDirection {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : Rot × Fibre ↦ trineSpatialDirection f z.1 z.2) := by
  apply contDiff_pi.2
  intro i
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ R³) i).comp
    (trineSpatialFixedRawDirection f)
  let R := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Matrix (Fin 3) (Fin 3) ℝ) i
  exact contDiff_mulVec_three.comp ((R.contDiff.comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd))

theorem trineSpatialDirection_smul (R : Rot) (v : Fibre) (a : ℝ) :
    trineSpatialDirection f R (a • v) = a • trineSpatialDirection f R v := by
  funext i
  change R i *ᵥ trineSpatialFixedRawDirection f (a • v) i =
    a • (R i *ᵥ trineSpatialFixedRawDirection f v i)
  rw [map_smul, Pi.smul_apply]
  exact (R i).mulVecLin.map_smul a _

variable (T : StripProductTransport (trineSpatialIndexedMap f))

/-- The feature formula reads exactly the transported native tangent. -/
theorem trineSpatialDirection_eq_native (q : Square) (v : Fibre) :
    trineSpatialDirection f (T.matrixMap q) v = trineSpatialIndexedRawTangent (U q) (T.tangentFromModel q v) := by
  funext i
  let p : P := base
  let g := T.rotations q
  let R : P → P := TiltedTorus.productRotation g
  let w : TangentSpace Iπ p := (tangentSpaceCastModel Iπ p).symm v
  let a : Fibre := mfderiv Iπ Iπ R p w
  have hRD : a i = mfderiv (𝓡 2) (𝓡 2) (TiltedTorus.sphereRotation (g i)) (p i) (w i) :=
    TiltedTorus.mfderiv_productRotation (D := Fin 3) g p w i
  have hR : trineSpatialIndexedRawTangent (R p) a i =
      (T.matrixMap q i) *ᵥ trineSpatialIndexedRawTangent p w i :=
    (congrArg (sphereRawTangent (TiltedTorus.sphereRotation (g i) (p i))) hRD).trans
      (sphereRawTangent_sphereRotation (g i) (p i) (w i))
  have hq : trineSpatialIndexedRawTangent (R p) a i = trineSpatialIndexedRawTangent (U q) a i :=
    congrArg (fun x : P ↦ trineSpatialIndexedRawTangent x a i) (T.rotation_base_eq q)
  have hF : (T.tangentFromModel q v : Fibre) = a := T.tangentFromModel_apply q v
  exact hR.symm.trans (hq.trans (congrArg (fun b : Fibre ↦ trineSpatialIndexedRawTangent (U q) b i) hF.symm))

/-- Actual compactified data, including the two original end faces. -/
def trineSpatialFeatures : C(Square, Features) := by
  have hRaw (i : Fin 3) : Continuous (fun q : Square ↦ ofLp (U q i : Vec3)) :=
    (contMDiff_unitSphere_raw.continuous).comp ((continuous_apply i).comp (U).continuous)
  exact ⟨fun q ↦ (q.2, (fun i ↦ ofLp (U q i : Vec3)), T.matrixMap q),
    (continuous_subtype_val.comp continuous_snd).prodMk
      ((continuous_pi hRaw).prodMk T.matrixMap.continuous)⟩

/-- The unrestricted formula needed by the compact fibre inverse theorem. -/
def trineSpatialAmbientFeature (b : Features × Fibre) : Fin 3 → Vec3 :=
  trineSpatialAmbientTube b.1.1 b.1.2.1 (trineSpatialDirection f b.1.2.2 b.2)

theorem contDiff_trineSpatialAmbientFeature : ContDiff ℝ ∞ (trineSpatialAmbientFeature f) := by
  have hpair : ContDiff ℝ ∞ (fun z : Features × Fibre ↦ (z.1.2.2, z.2)) := by fun_prop
  have hv := (contDiff_trineSpatialDirection f).comp hpair
  exact contDiff_trineSpatialAmbientTube.comp
    ((show ContDiff ℝ ∞ (fun z : Features × Fibre ↦ z.1.1) by fun_prop).prodMk
      ((show ContDiff ℝ ∞ (fun z : Features × Fibre ↦ z.1.2.1) by fun_prop).prodMk hv))

/-- The true finite compactified fibre map in the indexed presentation. -/
def trineSpatialCompactIndexedTube (z : Square × Fibre) : P :=
  trineSpatialRawTube z.1.2 (U z.1) (trineSpatialDirection f (T.matrixMap z.1) z.2)

theorem trineSpatialAmbientFeature_eq_tube (q : Square) :
    (fun v ↦ trineSpatialAmbientFeature f (trineSpatialFeatures f T q, v)) =
      sphereProductInclusion (Fin 3) ∘ (fun v ↦ trineSpatialCompactIndexedTube f T (q, v)) := by
  funext v i
  exact trineSpatialAmbientTube_eq_rawTube _ _ _ _

theorem trineSpatialCompactIndexedTube_zero (q : Square) : trineSpatialCompactIndexedTube f T (q, 0) = U q := by
  have hz : trineSpatialDirection f (T.matrixMap q) (0 : Fibre) = 0 := by
    simpa only [zero_smul] using trineSpatialDirection_smul f (T.matrixMap q) (0 : Fibre) 0
  rw [trineSpatialCompactIndexedTube, hz, trineSpatialRawTube_zero]

theorem continuous_trineSpatialCompactIndexedTube : Continuous (trineSpatialCompactIndexedTube f T) := by
  apply continuous_pi
  intro i
  apply continuous_induced_rng.2
  have h := (contDiff_trineSpatialAmbientFeature f).continuous.comp
    (((trineSpatialFeatures f T).continuous.comp continuous_fst).prodMk continuous_snd)
  refine ((continuous_apply i).comp h).congr ?_
  intro b
  exact congrFun (congrFun (trineSpatialAmbientFeature_eq_tube f T b.1) b.2) i

theorem contMDiff_trineSpatialCompactIndexedTube_fibre (q : Square) :
    ContMDiff 𝓘(ℝ, Fibre) Iπ ∞ (fun v : Fibre ↦ trineSpatialCompactIndexedTube f T (q, v)) := by
  have hv : ContDiff ℝ ∞ (fun v : Fibre ↦ trineSpatialDirection f (T.matrixMap q) v) :=
    (contDiff_trineSpatialDirection f).comp (contDiff_const.prodMk contDiff_id)
  exact contMDiff_trineSpatialRawTube.comp ((contMDiff_const (c := (q.2 : ℝ))).prodMk
    ((contMDiff_const (c := U q)).prodMk hv.contMDiff))

/-- Pullback to the unbounded real strip is smooth on its literal closure. -/
theorem contMDiffOn_trineSpatialCompactIndexedTube_pullback
    (hf : ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap f) closedStrip) :
    ContMDiffOn 𝓘(ℝ, Point × Fibre) Iπ ∞
      (fun z : Point × Fibre ↦ trineSpatialCompactIndexedTube f T
        ((stripParameter z.1.1, chordParameter z.1.2), z.2)) (closedStrip ×ˢ (univ : Set Fibre)) := by
  let S : Set (Point × Fibre) := closedStrip ×ˢ univ
  have hP : MapsTo (Prod.fst : Point × Fibre → Point) S closedStrip := fun _ h ↦ h.1
  have hPoint : ContMDiffOn 𝓘(ℝ, Point × Fibre) Iπ ∞
      (fun z : Point × Fibre ↦ stripMap U z.1) S :=
    (contMDiff_toPi.comp_contMDiffOn hf).comp contDiff_fst.contDiffOn.contMDiffOn hP
  have hMat : ContDiffOn ℝ ∞ (fun z : Point × Fibre ↦
      T.matrixMap (stripParameter z.1.1, chordParameter z.1.2)) S :=
    T.matrixMap_smooth.comp contDiff_fst.contDiffOn hP
  have hDir := (contDiff_trineSpatialDirection f).comp_contDiffOn
    (hMat.prodMk (contDiff_snd.contDiffOn (s := S)))
  have ht : ContMDiffOn 𝓘(ℝ, Point × Fibre) 𝓘(ℝ) ∞
      (fun z : Point × Fibre ↦ z.1.2) S := (contDiff_snd.comp contDiff_fst).contDiffOn.contMDiffOn
  have hs := contMDiff_trineSpatialRawTube.comp_contMDiffOn (ht.prodMk (hPoint.prodMk hDir.contMDiffOn))
  refine hs.congr fun z hz ↦ ?_
  have he : (chordParameter z.1.2 : ℝ) = z.1.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz.1)
  change trineSpatialRawTube (chordParameter z.1.2) (stripMap U z.1)
    (trineSpatialDirection f (T.matrixMap (stripParameter z.1.1, chordParameter z.1.2)) z.2) =
    trineSpatialRawTube z.1.2 (stripMap U z.1)
      (trineSpatialDirection f (T.matrixMap (stripParameter z.1.1, chordParameter z.1.2)) z.2)
  rw [he]

/-- The ordinary derivative of the finite feature formula is the prescribed
original transport on physical coordinates at its centre. -/
theorem trineSpatialFiberDerivative_zero (q : Square) (v : Fibre) (i : Fin 3) :
    ofLp (fiberDerivative (trineSpatialAmbientFeature f) (trineSpatialFeatures f T q, 0) v i) =
      trineSpatialIndexedRawTangent (U q) (T.tangentFromModel q v) i := by
  let p := trineSpatialFeatures f T q
  let F := trineSpatialAmbientFeature f
  let A := fiberDerivative F (p, 0)
  let C : (Fin 3 → Vec3) →L[ℝ] R³ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Vec3) i)
  have hv : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hA : HasFDerivAt (fun a : Fibre ↦ F (p, a)) A ((fun s : ℝ ↦ s • v) 0) := by
    simpa only [zero_smul] using hasFDerivAt_fiberDerivative F
      (p := (p, (0 : Fibre))) ((contDiff_trineSpatialAmbientFeature f).differentiable (by simp) _)
  have hRaw := C.hasFDerivAt.comp_hasDerivAt 0 (hA.comp_hasDerivAt 0 hv)
  have hTube := hasDerivAt_trineSpatialRawTube_direction_zero (q.2 : ℝ) (U q) (T.tangentFromModel q v) i
  have he : C ∘ (fun s : ℝ ↦ F (p, s • v)) =
      (fun s : ℝ ↦ ofLp (trineSpatialRawTube (q.2 : ℝ) (U q)
        (s • trineSpatialIndexedRawTangent (U q) (T.tangentFromModel q v)) i : Vec3)) := by
    funext s
    have h₁ := congrFun (congrFun (trineSpatialAmbientFeature_eq_tube f T q) (s • v)) i
    change ofLp (trineSpatialAmbientFeature f (trineSpatialFeatures f T q, s • v) i) = _
    change trineSpatialAmbientFeature f (trineSpatialFeatures f T q, s • v) i =
      (trineSpatialCompactIndexedTube f T (q, s • v) i : Vec3) at h₁
    rw [h₁, trineSpatialCompactIndexedTube, trineSpatialDirection_smul, trineSpatialDirection_eq_native]
  change HasDerivAt (C ∘ fun s : ℝ ↦ F (p, s • v)) (C (A v)) 0 at hRaw
  rw [he] at hRaw
  exact hRaw.deriv.symm.trans hTube.deriv

theorem trineSpatialFiberDerivative_center_injective (q : Square) :
    Injective (fiberDerivative (trineSpatialAmbientFeature f) (trineSpatialFeatures f T q, 0)) := by
  intro v w h
  apply (T.tangentFromModel q).injective
  funext i
  apply sphereRawTangent_injective' (U q i)
  have he := congrArg (fun w : Fin 3 → Vec3 ↦ ofLp (w i)) h
  rw [trineSpatialFiberDerivative_zero f T q v i, trineSpatialFiberDerivative_zero f T q w i] at he
  exact he

/-- One compact uniform positive fibre radius and the actual inverse
differential in the original indexed rotation frame. -/
theorem exists_trineSpatialCompactIndexedTube_radius :
    ∃ (r C : ℝ), 0 < r ∧ 0 < C ∧
      (∀ q : Square, InjOn (fun v : Fibre ↦ trineSpatialCompactIndexedTube f T (q, v)) (ball 0 r)) ∧
      ∃ e : ∀ (q : Square) v, v ∈ ball (0 : Fibre) r →
        Fibre ≃L[ℝ] TangentSpace Iπ (trineSpatialCompactIndexedTube f T (q, v)),
        (∀ q v (hv : v ∈ ball 0 r), (e q v hv).toContinuousLinearMap =
          mfderiv 𝓘(ℝ, Fibre) Iπ (fun a ↦ trineSpatialCompactIndexedTube f T (q, a)) v) ∧
        ∀ q v (hv : v ∈ ball 0 r) (w : Fibre),
          ‖tangentSpaceCastModel Iπ (trineSpatialCompactIndexedTube f T (q, v)) (e q v hv w)‖ ≤ C * ‖w‖ ∧
          ‖w‖ ≤ C * ‖tangentSpaceCastModel Iπ (trineSpatialCompactIndexedTube f T (q, v)) (e q v hv w)‖ :=
  exists_compact_roundProduct_fiberChart (trineSpatialFeatures f T) _
    (contDiff_trineSpatialAmbientFeature f) _ (contMDiff_trineSpatialCompactIndexedTube_fibre f T)
    (trineSpatialAmbientFeature_eq_tube f T) (trineSpatialFiberDerivative_center_injective f T)

end JainFirst.Pairwise.TrineAmbient
