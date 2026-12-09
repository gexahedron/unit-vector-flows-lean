module

public import JainFirst.Floer.V4.PairExistence.RoundGraphAmbientTube
public import JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
public import JainFirst.Floer.V4.PairExistence.CompactRoundProductFiber
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.TiltedTorusRotations

/-!
# The actual compactified tube of a selected round graph strip

The compact feature function consists of its straightened point, its
simultaneous frame matrices, and the transverse parameter. Its
unrestricted finite-dimensional formula gives one uniform fibre ball.
-/

public noncomputable section

open Function LieAlgebra.Orthogonal Manifold Matrix Metric NormedSpace Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "Rot" => (D → M₃)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => (ℝ × (Raw × Rot))

variable (u : HeightGraphStripMap G X Y)

local notation "U" => heightGraphStripStraightenedMap G X Y φ u
local notation "base" => (U (stripTransportMidpoint, stripTransportMidpoint))

private def fixedRawDirection : Fibre →L[ℝ] Raw :=
  ContinuousLinearMap.pi fun d ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      ((mfderiv (𝓡 2) 𝓘(ℝ, Vec3) (fun x : UnitSphere ↦ (x : Vec3)) (base d)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ (Fin 2)) d).comp
          (tangentSpaceCastModel Iₛ base).symm.toContinuousLinearMap))

variable (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

/-- Physical direction coordinates of a model tangent in any product of
ambient matrices. -/
def roundGraphSpatialDirection (R : Rot) (v : Fibre) : Raw :=
  fun d ↦ R d *ᵥ fixedRawDirection G φ u v d

theorem contDiff_roundGraphSpatialDirection {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : Rot × Fibre ↦ roundGraphSpatialDirection G φ u z.1 z.2) := by
  apply contDiff_pi.2
  intro d
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ R³) d).comp
    (fixedRawDirection G φ u)
  let R := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ M₃) d
  exact contDiff_mulVec_three.comp
    ((R.contDiff.comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd))

theorem roundGraphSpatialDirection_smul (R : Rot) (v : Fibre) (a : ℝ) :
    roundGraphSpatialDirection G φ u R (a • v) = a • roundGraphSpatialDirection G φ u R v := by
  funext d
  change R d *ᵥ fixedRawDirection G φ u (a • v) d =
    a • (R d *ᵥ fixedRawDirection G φ u v d)
  rw [map_smul, Pi.smul_apply]
  exact (R d).mulVecLin.map_smul a _

/-- On actual frame matrices, the ambient direction is exactly the
physical tangent of the transported native model. -/
theorem roundGraphSpatialDirection_eq_native (q : Square) (v : Fibre) :
    roundGraphSpatialDirection G φ u (T.matrixMap q) v =
      dartRawTangent (U q) (T.tangentFromModel q v) := by
  funext d
  let R := TiltedTorus.productRotation (T.rotations q)
  let w := (tangentSpaceCastModel Iₛ base).symm v
  let a : Fibre := mfderiv Iₛ Iₛ R base w
  have hR := dartRawTangent_productRotation (T.rotations q) base w d
  have hq := congrArg (fun x : P ↦ dartRawTangent x a d) (T.rotation_base_eq q)
  have hF := T.tangentFromModel_apply q v
  change (T.tangentFromModel q v : Fibre) = a at hF
  rw [show (T.tangentFromModel q v : Fibre) = a from hF]
  exact hR.symm.trans hq

/-- The actual compactified spherical features, including both ends. -/
def roundGraphSpatialFeatures : C(Square, Features) := by
  have hRaw (d : Dart E) : Continuous (fun q : Square ↦ ofLp (U q d : Vec3)) := by
    have hD := (stripSphereCoordinate U d).continuous
    exact (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_subtype_val.comp hD)
  exact ⟨fun q ↦ (q.2, (fun d ↦ ofLp (U q d : Vec3)), T.matrixMap q),
    (continuous_subtype_val.comp continuous_snd).prodMk
      ((continuous_pi hRaw).prodMk T.matrixMap.continuous)⟩

/-- The unrestricted smooth tube in the finite-dimensional feature space. -/
def roundGraphSpatialAmbient (b : Features × Fibre) : D → Vec3 :=
  roundGraphAmbientTube G φ X Y b.1.1 b.1.2.1
    (roundGraphSpatialDirection G φ u b.1.2.2 b.2)

theorem contDiff_roundGraphSpatialAmbient :
    ContDiff ℝ ∞ (roundGraphSpatialAmbient G φ u) := by
  have hpair : ContDiff ℝ ∞ (fun b : Features × Fibre ↦ (b.1.2.2, b.2)) := by fun_prop
  have hv : ContDiff ℝ ∞ (fun b : Features × Fibre ↦
      roundGraphSpatialDirection G φ u b.1.2.2 b.2) :=
    (contDiff_roundGraphSpatialDirection G φ u).comp hpair
  exact (contDiff_roundGraphAmbientTube G φ X Y).comp
    ((show ContDiff ℝ ∞ (fun b : Features × Fibre ↦ b.1.1) by fun_prop).prodMk
      ((show ContDiff ℝ ∞ (fun b : Features × Fibre ↦ b.1.2.1) by fun_prop).prodMk hv))

/-- The actual compactified fibre map around the selected original strip. -/
def roundGraphSpatialCompactTube (b : Square × Fibre) : P :=
  roundGraphRawTube G φ X Y b.1.2 (U b.1)
    (roundGraphSpatialDirection G φ u (T.matrixMap b.1) b.2)

theorem roundGraphSpatialAmbient_eq_compactTube (q : Square) :
    (fun v ↦ roundGraphSpatialAmbient G φ u (roundGraphSpatialFeatures G φ u T q, v)) =
      sphereProductInclusion D ∘ (fun v ↦ roundGraphSpatialCompactTube G φ u T (q, v)) := by
  funext v d
  change roundGraphAmbientTube G φ X Y (q.2 : ℝ) (fun i ↦ ofLp (U q i : Vec3))
      (roundGraphSpatialDirection G φ u (T.matrixMap q) v) d =
      (roundGraphRawTube G φ X Y (q.2 : ℝ) (U q)
        (roundGraphSpatialDirection G φ u (T.matrixMap q) v) d : Vec3)
  exact roundGraphAmbientTube_eq_rawTube G φ X Y _ _ _ _

theorem roundGraphSpatialCompactTube_zero (q : Square) :
    roundGraphSpatialCompactTube G φ u T (q, 0) = u.map q := by
  have hzero : roundGraphSpatialDirection G φ u (T.matrixMap q) (0 : Fibre) = 0 := by
    simpa only [zero_smul] using roundGraphSpatialDirection_smul G φ u (T.matrixMap q) (0 : Fibre) 0
  rw [roundGraphSpatialCompactTube, hzero, roundGraphRawTube_zero]
  exact heightGraphStripStraightenedMap_forward G X Y φ u q

theorem continuous_roundGraphSpatialCompactTube :
    Continuous (roundGraphSpatialCompactTube G φ u T) := by
  apply continuous_pi
  intro d
  apply continuous_induced_rng.2
  have h := (contDiff_roundGraphSpatialAmbient G φ u).continuous.comp
    (((roundGraphSpatialFeatures G φ u T).continuous.comp continuous_fst).prodMk continuous_snd)
  have hv := (continuous_apply d).comp h
  refine hv.congr ?_
  intro b
  change roundGraphSpatialAmbient G φ u (roundGraphSpatialFeatures G φ u T b.1, b.2) d =
    (roundGraphSpatialCompactTube G φ u T b d : Vec3)
  have hb := congrFun (congrFun (roundGraphSpatialAmbient_eq_compactTube G φ u T b.1) b.2) d
  exact hb

theorem contMDiff_roundGraphSpatialCompactTube_fiber (q : Square) :
    ContMDiff 𝓘(ℝ, Fibre) Iₛ ∞ (fun v : Fibre ↦ roundGraphSpatialCompactTube G φ u T (q, v)) := by
  have hDir : ContDiff ℝ ∞ (fun v : Fibre ↦ roundGraphSpatialDirection G φ u (T.matrixMap q) v) :=
    (contDiff_roundGraphSpatialDirection G φ u).comp (contDiff_const.prodMk contDiff_id)
  exact (contMDiff_roundGraphRawTube G φ X Y).comp
    ((contMDiff_const (c := (q.2 : ℝ))).prodMk
      ((contMDiff_const (c := U q)).prodMk hDir.contMDiff))

/-- The genuinely spatial pullback is smooth on the full closed strip. -/
theorem contMDiffOn_roundGraphSpatialCompactTube_pullback :
    ContMDiffOn 𝓘(ℝ, Point × Fibre) Iₛ ∞
      (fun p : Point × Fibre ↦ roundGraphSpatialCompactTube G φ u T
        ((stripParameter p.1.1, chordParameter p.1.2), p.2)) (closedStrip ×ˢ (univ : Set Fibre)) := by
  let S : Set (Point × Fibre) := closedStrip ×ˢ univ
  have hP : MapsTo (Prod.fst : Point × Fibre → Point) S closedStrip := fun _ h ↦ h.1
  have hPoint : ContMDiffOn 𝓘(ℝ, Point × Fibre) Iₛ ∞
      (fun p : Point × Fibre ↦ stripMap U p.1) S :=
    (heightGraphStripStraightenedMap_smooth G X Y φ u).comp
      contDiff_fst.contDiffOn.contMDiffOn hP
  have hMat : ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦
      T.matrixMap (stripParameter p.1.1, chordParameter p.1.2)) S :=
    T.matrixMap_smooth.comp contDiff_fst.contDiffOn hP
  have hDir : ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ roundGraphSpatialDirection G φ u
      (T.matrixMap (stripParameter p.1.1, chordParameter p.1.2)) p.2) S :=
    (contDiff_roundGraphSpatialDirection G φ u).comp_contDiffOn
      (hMat.prodMk contDiff_snd.contDiffOn)
  have ht : ContMDiffOn 𝓘(ℝ, Point × Fibre) 𝓘(ℝ) ∞
      (fun p : Point × Fibre ↦ p.1.2) S := (contDiff_snd.comp contDiff_fst).contDiffOn.contMDiffOn
  have hs := (contMDiff_roundGraphRawTube G φ X Y).comp_contMDiffOn
    (ht.prodMk (hPoint.prodMk hDir.contMDiffOn))
  refine hs.congr fun p hp ↦ ?_
  have he : (chordParameter p.1.2 : ℝ) = p.1.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hp.1)
  change roundGraphRawTube G φ X Y (chordParameter p.1.2) (stripMap U p.1)
    (roundGraphSpatialDirection G φ u (T.matrixMap (stripParameter p.1.1, chordParameter p.1.2)) p.2) =
    roundGraphRawTube G φ X Y p.1.2 (stripMap U p.1)
      (roundGraphSpatialDirection G φ u (T.matrixMap (stripParameter p.1.1, chordParameter p.1.2)) p.2)
  rw [he]

/-- The physical derivative of the actual unreweighted fibre formula at
zero. It is the literal forward-flow matrix applied to the transported
native tangent. -/
theorem roundGraphSpatialFiberDerivative_zero (q : Square) (v : Fibre) (d : D) :
    ofLp (fiberDerivative (roundGraphSpatialAmbient G φ u) (roundGraphSpatialFeatures G φ u T q, 0) v d) =
      (exp ((q.2 : ℝ) • crossProductMatrix ℝ (ofLp (roundGraphHeightAxes G φ X Y d)))) *ᵥ
        dartRawTangent (U q) (T.tangentFromModel q v) d := by
  let p := roundGraphSpatialFeatures G φ u T q
  let F := roundGraphSpatialAmbient G φ u
  let A := fiberDerivative F (p, 0)
  let C : (D → Vec3) →L[ℝ] R³ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d)
  have hv : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hA : HasFDerivAt (fun a : Fibre ↦ F (p, a)) A ((fun s : ℝ ↦ s • v) 0) := by
    simpa only [zero_smul] using hasFDerivAt_fiberDerivative F
      (p := (p, (0 : Fibre))) ((contDiff_roundGraphSpatialAmbient G φ u).differentiable (by simp) _)
  have hline := hA.comp_hasDerivAt 0 hv
  have hRaw := C.hasFDerivAt.comp_hasDerivAt 0 hline
  have hTube := hasDerivAt_roundGraphRawTube_direction_zero G φ X Y (q.2 : ℝ) (U q)
    (T.tangentFromModel q v) d
  have he : C ∘ (fun s : ℝ ↦ F (p, s • v)) =
      (fun s : ℝ ↦ ofLp (roundGraphRawTube G φ X Y (q.2 : ℝ) (U q)
        (s • dartRawTangent (U q) (T.tangentFromModel q v)) d : Vec3)) := by
    funext s
    have h₁ := congrFun (congrFun (roundGraphSpatialAmbient_eq_compactTube G φ u T q) (s • v)) d
    change ofLp (roundGraphSpatialAmbient G φ u (roundGraphSpatialFeatures G φ u T q, s • v) d) = _
    change roundGraphSpatialAmbient G φ u (roundGraphSpatialFeatures G φ u T q, s • v) d =
      (roundGraphSpatialCompactTube G φ u T (q, s • v) d : Vec3) at h₁
    rw [h₁, roundGraphSpatialCompactTube, roundGraphSpatialDirection_smul,
      roundGraphSpatialDirection_eq_native G φ u T q v]
  change HasDerivAt (C ∘ fun s : ℝ ↦ F (p, s • v)) (C (A v)) 0 at hRaw
  rw [he] at hRaw
  exact hRaw.deriv.symm.trans hTube.deriv

private theorem sphereRawTangent_injective' (x : UnitSphere) :
    Injective (sphereRawTangent x) := by
  intro v w h
  let M := mvfderiv (𝓡 2) (fun y : UnitSphere ↦ (y : Vec3)) x
  have hz : M (v - w) = 0 := by
    apply ofLp_injective (p := 2)
    rw [map_sub, ofLp_sub, ofLp_zero]
    exact sub_eq_zero.mpr h
  have hn := norm_mvfderiv_unitSphere_coe x (v - w)
  change ‖M (v - w)‖ = _ at hn
  rw [hz, norm_zero] at hn
  exact sub_eq_zero.mp ((tangentSpaceCastModel (𝓡 2) x).injective
    ((norm_eq_zero.mp hn.symm).trans (map_zero _).symm))

theorem roundGraphSpatialFiberDerivative_center_injective (q : Square) :
    Injective (fiberDerivative (roundGraphSpatialAmbient G φ u) (roundGraphSpatialFeatures G φ u T q, 0)) := by
  intro v w h
  apply (T.tangentFromModel q).injective
  funext d
  apply sphereRawTangent_injective' (U q d)
  let R := sphereHeightRotation (roundGraphHeightAxes G φ X Y d) (q.2 : ℝ)
  have hR : (R : M₃) =
      exp ((q.2 : ℝ) • crossProductMatrix ℝ (ofLp (roundGraphHeightAxes G φ X Y d))) := by
    change exp ((q.2 : ℝ) •
      (soThreeEquiv ℝ (ofLp (roundGraphHeightAxes G φ X Y d)) : M₃)) = _
    rw [coe_soThreeEquiv]
  have hd := congrArg (fun w : D → Vec3 ↦ ofLp (w d)) h
  rw [roundGraphSpatialFiberDerivative_zero G φ u T q v d,
    roundGraphSpatialFiberDerivative_zero G φ u T q w d, ← hR] at hd
  have hInv (a : R³) : ((R⁻¹ : SO₃) : M₃) *ᵥ ((R : M₃) *ᵥ a) = a := by
    simpa only [inv_inv] using graphRotation_mulVec_inv_mulVec R⁻¹ a
  have h' := congrArg (fun w ↦ ((R⁻¹ : SO₃) : M₃) *ᵥ w) hd
  rw [hInv, hInv] at h'
  exact h'

/-- Actual fibre injectivity and uniform native norm bounds on one
compactified chart ball around the selected strip. -/
theorem exists_roundGraphSpatialCompactTube_radius :
    ∃ (r C : ℝ), 0 < r ∧ 0 < C ∧
      (∀ q : Square, InjOn (fun v : Fibre ↦ roundGraphSpatialCompactTube G φ u T (q, v)) (ball 0 r)) ∧
      ∃ e : ∀ (q : Square) v, v ∈ ball (0 : Fibre) r →
          Fibre ≃L[ℝ] TangentSpace Iₛ (roundGraphSpatialCompactTube G φ u T (q, v)),
        (∀ q v (hv : v ∈ ball 0 r), (e q v hv).toContinuousLinearMap =
          mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ roundGraphSpatialCompactTube G φ u T (q, a)) v) ∧
        ∀ q v (hv : v ∈ ball 0 r) (w : Fibre),
          ‖tangentSpaceCastModel Iₛ (roundGraphSpatialCompactTube G φ u T (q, v)) (e q v hv w)‖ ≤ C * ‖w‖ ∧
          ‖w‖ ≤ C * ‖tangentSpaceCastModel Iₛ (roundGraphSpatialCompactTube G φ u T (q, v)) (e q v hv w)‖ :=
  exists_compact_roundProduct_fiberChart (roundGraphSpatialFeatures G φ u T) _
    (contDiff_roundGraphSpatialAmbient G φ u) _
    (contMDiff_roundGraphSpatialCompactTube_fiber G φ u T)
    (roundGraphSpatialAmbient_eq_compactTube G φ u T)
    (roundGraphSpatialFiberDerivative_center_injective G φ u T)

end JainFirst.Floer.V4
