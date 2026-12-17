module

public import JainFirst.Pairwise.MixedStageAmbientTube
public import JainFirst.Pairwise.MixedStageCompatibleCoreMap
public import JainFirst.Floer.V4.PairExistence.StripProductTransport
public import JainFirst.Floer.V4.PairExistence.CompactRoundProductFiber
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.TiltedTorusRotations

/-!
# Actual compactified spatial fibres around any proper-stage strip

Use the actual height flow and the core strip geometry, without a round
equation on the compact core. One compactified fibre
ball for the true strip gives both injectivity and genuine inverse norms,
including at the physical chords. The record assumes no chart data.
-/

public noncomputable section

open Function LieAlgebra.Orthogonal Manifold Matrix Metric NormedSpace Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 150000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "Rot" => (D → M₃)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => (ℝ × (Raw × Rot))

variable (a : Dart E → Vec3)
local notation "A" => mixedStageRoundData a
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
variable {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)

local notation "U" => u.straightened a
local notation "base" => (U (stripTransportMidpoint, stripTransportMidpoint))

private def fixedRawDirection : Fibre →L[ℝ] Raw :=
  ContinuousLinearMap.pi fun d ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      ((mfderiv (𝓡 2) 𝓘(ℝ, Vec3) (fun x : UnitSphere ↦ (x : Vec3)) (base d)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ EuclideanSpace ℝ (Fin 2)) d).comp
          (tangentSpaceCastModel Iₛ base).symm.toContinuousLinearMap))

variable (T : StripProductTransport (u.straightened a))

/-- Physical direction coordinates of a model tangent in any product of
ambient matrices. -/
def mixedStageCompatibleCoreSpatialDirection (R : Rot) (v : Fibre) : Raw :=
  fun d ↦ R d *ᵥ fixedRawDirection G a u v d

theorem contDiff_mixedStageCompatibleCoreSpatialDirection {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : Rot × Fibre ↦ mixedStageCompatibleCoreSpatialDirection G a u z.1 z.2) := by
  apply contDiff_pi.2
  intro d
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ R³) d).comp
    (fixedRawDirection G a u)
  let R := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ M₃) d
  exact contDiff_mulVec_three.comp
    ((R.contDiff.comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd))

theorem mixedStageCompatibleCoreSpatialDirection_smul (R : Rot) (v : Fibre) (scale : ℝ) :
    mixedStageCompatibleCoreSpatialDirection G a u R (scale • v) = scale • mixedStageCompatibleCoreSpatialDirection G a u R v := by
  funext d
  change R d *ᵥ fixedRawDirection G a u (scale • v) d =
    scale • (R d *ᵥ fixedRawDirection G a u v d)
  rw [map_smul, Pi.smul_apply]
  exact (R d).mulVecLin.map_smul scale _

/-- On actual frame matrices, the ambient direction is exactly the
physical tangent of the transported native model. -/
theorem mixedStageCompatibleCoreSpatialDirection_eq_native (q : Square) (v : Fibre) :
    mixedStageCompatibleCoreSpatialDirection G a u (T.matrixMap q) v =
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
def mixedStageCompatibleCoreSpatialFeatures : C(Square, Features) := by
  have hRaw (d : Dart E) : Continuous (fun q : Square ↦ ofLp (U q d : Vec3)) := by
    have hD := (stripSphereCoordinate U d).continuous
    exact (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_subtype_val.comp hD)
  exact ⟨fun q ↦ (q.2, (fun d ↦ ofLp (U q d : Vec3)), T.matrixMap q),
    (continuous_subtype_val.comp continuous_snd).prodMk
      ((continuous_pi hRaw).prodMk T.matrixMap.continuous)⟩

/-- The unrestricted smooth tube in the finite-dimensional feature space. -/
def mixedStageCompatibleCoreSpatialAmbient (b : Features × Fibre) : D → Vec3 :=
  mixedStageAmbientTube G φ a b.1.1 b.1.2.1
    (mixedStageCompatibleCoreSpatialDirection G a u b.1.2.2 b.2)

theorem contDiff_mixedStageCompatibleCoreSpatialAmbient :
    ContDiff ℝ ∞ (mixedStageCompatibleCoreSpatialAmbient G φ a u) := by
  have hpair : ContDiff ℝ ∞ (fun b : Features × Fibre ↦ (b.1.2.2, b.2)) := by fun_prop
  have hv : ContDiff ℝ ∞ (fun b : Features × Fibre ↦
      mixedStageCompatibleCoreSpatialDirection G a u b.1.2.2 b.2) :=
    (contDiff_mixedStageCompatibleCoreSpatialDirection G a u).comp hpair
  exact (contDiff_mixedStageAmbientTube G φ a).comp
    ((show ContDiff ℝ ∞ (fun b : Features × Fibre ↦ b.1.1) by fun_prop).prodMk
      ((show ContDiff ℝ ∞ (fun b : Features × Fibre ↦ b.1.2.1) by fun_prop).prodMk hv))

/-- The actual compactified fibre map around the selected original strip. -/
def mixedStageCompatibleCoreSpatialCompactTube (b : Square × Fibre) : P :=
  mixedStageRawTube G φ a b.1.2 (U b.1)
    (mixedStageCompatibleCoreSpatialDirection G a u (T.matrixMap b.1) b.2)

theorem mixedStageCompatibleCoreSpatialAmbient_eq_compactTube (q : Square) :
    (fun v ↦ mixedStageCompatibleCoreSpatialAmbient G φ a u (mixedStageCompatibleCoreSpatialFeatures G a u T q, v)) =
      sphereProductInclusion D ∘ (fun v ↦ mixedStageCompatibleCoreSpatialCompactTube G φ a u T (q, v)) := by
  funext v d
  change mixedStageAmbientTube G φ a (q.2 : ℝ) (fun i ↦ ofLp (U q i : Vec3))
      (mixedStageCompatibleCoreSpatialDirection G a u (T.matrixMap q) v) d =
      (mixedStageRawTube G φ a (q.2 : ℝ) (U q)
        (mixedStageCompatibleCoreSpatialDirection G a u (T.matrixMap q) v) d : Vec3)
  exact mixedStageAmbientTube_eq_rawTube G φ a _ _ _ _

theorem mixedStageCompatibleCoreSpatialCompactTube_zero (q : Square) :
    mixedStageCompatibleCoreSpatialCompactTube G φ a u T (q, 0) = u.map q := by
  have hzero : mixedStageCompatibleCoreSpatialDirection G a u (T.matrixMap q) (0 : Fibre) = 0 := by
    simpa only [zero_smul] using mixedStageCompatibleCoreSpatialDirection_smul G a u (T.matrixMap q) (0 : Fibre) 0
  rw [mixedStageCompatibleCoreSpatialCompactTube, hzero, mixedStageRawTube_zero]
  change chordFlow A 0 (q.2 : ℝ) (chordFlow A (q.2 : ℝ) 0 (u.map q)) = u.map q
  rw [chordFlow_trans A hω, chordFlow_self]

theorem continuous_mixedStageCompatibleCoreSpatialCompactTube :
    Continuous (mixedStageCompatibleCoreSpatialCompactTube G φ a u T) := by
  apply continuous_pi
  intro d
  apply continuous_induced_rng.2
  have h := (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ a u).continuous.comp
    (((mixedStageCompatibleCoreSpatialFeatures G a u T).continuous.comp continuous_fst).prodMk continuous_snd)
  have hv := (continuous_apply d).comp h
  refine hv.congr ?_
  intro b
  change mixedStageCompatibleCoreSpatialAmbient G φ a u (mixedStageCompatibleCoreSpatialFeatures G a u T b.1, b.2) d =
    (mixedStageCompatibleCoreSpatialCompactTube G φ a u T b d : Vec3)
  have hb := congrFun (congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ a u T b.1) b.2) d
  exact hb

theorem contMDiff_mixedStageCompatibleCoreSpatialCompactTube_fiber (q : Square) :
    ContMDiff 𝓘(ℝ, Fibre) Iₛ ∞ (fun v : Fibre ↦ mixedStageCompatibleCoreSpatialCompactTube G φ a u T (q, v)) := by
  have hDir : ContDiff ℝ ∞ (fun v : Fibre ↦ mixedStageCompatibleCoreSpatialDirection G a u (T.matrixMap q) v) :=
    (contDiff_mixedStageCompatibleCoreSpatialDirection G a u).comp (contDiff_const.prodMk contDiff_id)
  exact (contMDiff_mixedStageRawTube G φ a).comp
    ((contMDiff_const (c := (q.2 : ℝ))).prodMk
      ((contMDiff_const (c := U q)).prodMk hDir.contMDiff))

/-- The genuinely spatial pullback is smooth on the full closed strip. -/
theorem contMDiffOn_mixedStageCompatibleCoreSpatialCompactTube_pullback :
    ContMDiffOn 𝓘(ℝ, Point × Fibre) Iₛ ∞
      (fun p : Point × Fibre ↦ mixedStageCompatibleCoreSpatialCompactTube G φ a u T
        ((stripParameter p.1.1, chordParameter p.1.2), p.2)) (closedStrip ×ˢ (univ : Set Fibre)) := by
  let S : Set (Point × Fibre) := closedStrip ×ˢ univ
  have hP : MapsTo (Prod.fst : Point × Fibre → Point) S closedStrip := fun _ h ↦ h.1
  have hPoint : ContMDiffOn 𝓘(ℝ, Point × Fibre) Iₛ ∞
      (fun p : Point × Fibre ↦ stripMap U p.1) S :=
    (u.straightened_smooth a).comp
      contDiff_fst.contDiffOn.contMDiffOn hP
  have hMat : ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦
      T.matrixMap (stripParameter p.1.1, chordParameter p.1.2)) S :=
    T.matrixMap_smooth.comp contDiff_fst.contDiffOn hP
  have hDir : ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ mixedStageCompatibleCoreSpatialDirection G a u
      (T.matrixMap (stripParameter p.1.1, chordParameter p.1.2)) p.2) S :=
    (contDiff_mixedStageCompatibleCoreSpatialDirection G a u).comp_contDiffOn
      (hMat.prodMk contDiff_snd.contDiffOn)
  have ht : ContMDiffOn 𝓘(ℝ, Point × Fibre) 𝓘(ℝ) ∞
      (fun p : Point × Fibre ↦ p.1.2) S := (contDiff_snd.comp contDiff_fst).contDiffOn.contMDiffOn
  have hs := (contMDiff_mixedStageRawTube G φ a).comp_contMDiffOn
    (ht.prodMk (hPoint.prodMk hDir.contMDiffOn))
  refine hs.congr fun p hp ↦ ?_
  have he : (chordParameter p.1.2 : ℝ) = p.1.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hp.1)
  change mixedStageRawTube G φ a (chordParameter p.1.2) (stripMap U p.1)
    (mixedStageCompatibleCoreSpatialDirection G a u (T.matrixMap (stripParameter p.1.1, chordParameter p.1.2)) p.2) =
    mixedStageRawTube G φ a p.1.2 (stripMap U p.1)
      (mixedStageCompatibleCoreSpatialDirection G a u (T.matrixMap (stripParameter p.1.1, chordParameter p.1.2)) p.2)
  rw [he]

/-- The physical derivative of the actual unreweighted fibre formula at
zero. It is the literal forward-flow matrix applied to the transported
native tangent. -/
theorem mixedStageCompatibleCoreSpatialFiberDerivative_zero (q : Square) (v : Fibre) (d : D) :
    ofLp (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ a u) (mixedStageCompatibleCoreSpatialFeatures G a u T q, 0) v d) =
      (exp ((q.2 : ℝ) • crossProductMatrix ℝ (ofLp (a d)))) *ᵥ
        dartRawTangent (U q) (T.tangentFromModel q v) d := by
  let p := mixedStageCompatibleCoreSpatialFeatures G a u T q
  let F := mixedStageCompatibleCoreSpatialAmbient G φ a u
  let Der := fiberDerivative F (p, 0)
  let C : (D → Vec3) →L[ℝ] R³ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d)
  have hv : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hA : HasFDerivAt (fun a : Fibre ↦ F (p, a)) Der ((fun s : ℝ ↦ s • v) 0) := by
    simpa only [zero_smul] using hasFDerivAt_fiberDerivative F
      (p := (p, (0 : Fibre))) ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ a u).differentiable (by simp) _)
  have hline := hA.comp_hasDerivAt 0 hv
  have hRaw := C.hasFDerivAt.comp_hasDerivAt 0 hline
  have hTube := hasDerivAt_mixedStageRawTube_direction_zero G φ a (q.2 : ℝ) (U q)
    (T.tangentFromModel q v) d
  have he : C ∘ (fun s : ℝ ↦ F (p, s • v)) =
      (fun s : ℝ ↦ ofLp (mixedStageRawTube G φ a (q.2 : ℝ) (U q)
        (s • dartRawTangent (U q) (T.tangentFromModel q v)) d : Vec3)) := by
    funext s
    have h₁ := congrFun (congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ a u T q) (s • v)) d
    change ofLp (mixedStageCompatibleCoreSpatialAmbient G φ a u (mixedStageCompatibleCoreSpatialFeatures G a u T q, s • v) d) = _
    change mixedStageCompatibleCoreSpatialAmbient G φ a u (mixedStageCompatibleCoreSpatialFeatures G a u T q, s • v) d =
      (mixedStageCompatibleCoreSpatialCompactTube G φ a u T (q, s • v) d : Vec3) at h₁
    rw [h₁, mixedStageCompatibleCoreSpatialCompactTube, mixedStageCompatibleCoreSpatialDirection_smul,
      mixedStageCompatibleCoreSpatialDirection_eq_native G a u T q v]
  change HasDerivAt (C ∘ fun s : ℝ ↦ F (p, s • v)) (C (Der v)) 0 at hRaw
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

theorem mixedStageCompatibleCoreSpatialFiberDerivative_center_injective (q : Square) :
    Injective (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ a u) (mixedStageCompatibleCoreSpatialFeatures G a u T q, 0)) := by
  intro v w h
  apply (T.tangentFromModel q).injective
  funext d
  apply sphereRawTangent_injective' (U q d)
  let R := sphereHeightRotation (a d) (q.2 : ℝ)
  have hR : (R : M₃) =
      exp ((q.2 : ℝ) • crossProductMatrix ℝ (ofLp (a d))) := by
    change exp ((q.2 : ℝ) •
      (soThreeEquiv ℝ (ofLp (a d)) : M₃)) = _
    rw [coe_soThreeEquiv]
  have hd := congrArg (fun w : D → Vec3 ↦ ofLp (w d)) h
  rw [mixedStageCompatibleCoreSpatialFiberDerivative_zero G φ a u T q v d,
    mixedStageCompatibleCoreSpatialFiberDerivative_zero G φ a u T q w d, ← hR] at hd
  have hInv (a : R³) : ((R⁻¹ : SO₃) : M₃) *ᵥ ((R : M₃) *ᵥ a) = a := by
    simpa only [inv_inv] using graphRotation_mulVec_inv_mulVec R⁻¹ a
  have h' := congrArg (fun w ↦ ((R⁻¹ : SO₃) : M₃) *ᵥ w) hd
  rw [hInv, hInv] at h'
  exact h'

/-- Actual fibre injectivity and uniform native norm bounds on one
compactified chart ball around the selected strip. -/
theorem exists_mixedStageCompatibleCoreSpatialCompactTube_radius :
    ∃ (r C : ℝ), 0 < r ∧ 0 < C ∧
      (∀ q : Square, InjOn (fun v : Fibre ↦ mixedStageCompatibleCoreSpatialCompactTube G φ a u T (q, v)) (ball 0 r)) ∧
      ∃ e : ∀ (q : Square) v, v ∈ ball (0 : Fibre) r →
          Fibre ≃L[ℝ] TangentSpace Iₛ (mixedStageCompatibleCoreSpatialCompactTube G φ a u T (q, v)),
        (∀ q v (hv : v ∈ ball 0 r), (e q v hv).toContinuousLinearMap =
          mfderiv 𝓘(ℝ, Fibre) Iₛ (fun y ↦ mixedStageCompatibleCoreSpatialCompactTube G φ a u T (q, y)) v) ∧
        ∀ q v (hv : v ∈ ball 0 r) (w : Fibre),
          ‖tangentSpaceCastModel Iₛ (mixedStageCompatibleCoreSpatialCompactTube G φ a u T (q, v)) (e q v hv w)‖ ≤ C * ‖w‖ ∧
          ‖w‖ ≤ C * ‖tangentSpaceCastModel Iₛ (mixedStageCompatibleCoreSpatialCompactTube G φ a u T (q, v)) (e q v hv w)‖ :=
  exists_compact_roundProduct_fiberChart (mixedStageCompatibleCoreSpatialFeatures G a u T) _
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ a u) _
    (contMDiff_mixedStageCompatibleCoreSpatialCompactTube_fiber G φ a u T)
    (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ a u T)
    (mixedStageCompatibleCoreSpatialFiberDerivative_center_injective G φ a u T)


end JainFirst.Pairwise
