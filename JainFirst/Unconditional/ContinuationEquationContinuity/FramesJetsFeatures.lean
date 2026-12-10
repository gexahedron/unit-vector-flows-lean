module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsReadout
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.StripDomain
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly

/-!
# Literal exterior features of the compact continuation frame

The original ambient centre and frame matrix are reconstructed from the raw
straightened strip and its certified matrices by one smooth finite readout.
The fixed midpoint and the genuine constant exterior alignment are retained.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

variable {D : Type} [Fintype D]
local notation "Raw" => D → Fin 3 → ℝ
local notation "Rot" => D → M₃
local notation "Amb" => D → Vec3
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {γ : C(ChordInterval, D → UnitSphere)} (C : ChordFlowCoordinates P L₀ L₁ γ V)

/-- Raw position and actual certified transport of an arbitrary fixed strip. -/
def straightTransportFeatures (m : C(Square, D → UnitSphere))
    (T : StripProductTransport (C.straightC m)) : C(Square, Raw × Rot) :=
  ⟨fun q ↦ ((fun d ↦ ofLp (C.straightC m q d : Vec3)), T.matrixMap q), by
    apply Continuous.prodMk
    · apply continuous_pi
      intro d
      have hd : Continuous (fun q : Square ↦ (C.straightC m q d : Vec3)) :=
        continuous_subtype_val.comp ((continuous_apply d).comp (C.straightC m).continuous)
      exact (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hd
    · exact T.matrixMap.continuous⟩

theorem contDiffOn_straightTransportFeatures (m : C(Square, D → UnitSphere))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap m) Floer.closedStrip)
    (T : StripProductTransport (C.straightC m)) :
    ContDiffOn ℝ ∞ (stripMap (straightTransportFeatures C m T)) Floer.closedStrip :=
  (contDiffOn_pi.2 fun d ↦ raw_straightC_coordinate_smooth C m hm d).prodMk T.matrixMap_smooth

/-- The fixed bounded linear conversion from raw coordinates to the original
Euclidean ambient norm; it changes no sphere value. -/
def ambientFromRaw : Raw →L[ℝ] Amb := ContinuousLinearMap.pi fun d ↦
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj d)

@[simp] theorem ambientFromRaw_sphere (p : D → UnitSphere) :
    ambientFromRaw (fun d ↦ ofLp (p d : Vec3)) = cobordismFixedBoundary_sphereProductInclusion D p := by
  funext d
  rw [sphereIncl_apply]
  exact toLp_ofLp _ _

/-- Whole original base feature reconstructed from the actual raw features.
The alignment multiplies the frame on the same side as the retained formula. -/
def exteriorFeatureReadout (ρ : RotationFamily D) (p : D → UnitSphere)
    (v : Rot × (ℝ × (Raw × Rot))) : Base :=
  (v.2.1, rotateAmbient ρ.rot (v.2.1, ambientFromRaw v.2.2.1),
    RotationField.readMap p (fun d ↦ ρ.rot d v.2.1 * v.2.2.2 d * v.1 d))

theorem contDiff_exteriorFeatureReadout (ρ : RotationFamily D) (p : D → UnitSphere) :
    ContDiff ℝ ∞ (exteriorFeatureReadout ρ p) := by
  have ht : ContDiff ℝ ∞ (fun v : Rot × (ℝ × (Raw × Rot)) ↦ v.2.1) := by fun_prop
  have hRaw : ContDiff ℝ ∞ (fun v : Rot × (ℝ × (Raw × Rot)) ↦ v.2.2.1) := by
    fun_prop
  have hx : ContDiff ℝ ∞ (fun v : Rot × (ℝ × (Raw × Rot)) ↦ ambientFromRaw v.2.2.1) :=
    (ambientFromRaw (D := D)).contDiff.comp hRaw
  have hM : ContDiff ℝ ∞ (fun v : Rot × (ℝ × (Raw × Rot)) ↦
      fun d ↦ ρ.rot d v.2.1 * v.2.2.2 d * v.1 d) := by
    apply contDiff_pi.2
    intro d
    exact (((ρ.smooth d).comp ht).mul (by fun_prop)).mul (by fun_prop)
  exact ht.prodMk (((contDiff_rotateAmbient ρ.smooth).comp (ht.prodMk hx)).prodMk
    ((RotationField.readMap p).contDiff.comp hM))

/-- The physical centre slot is exactly reconstructed, including the boundary
lines where the width clamp is equal to the original physical width. -/
theorem exteriorFeatureReadout_position (F : ChordRotationFlow C) (p : D → UnitSphere)
    (m : C(Square, D → UnitSphere)) (T : StripProductTransport (C.straightC m))
    (L : Rot) {z : Point} (hz : z ∈ Floer.closedStrip) :
    (exteriorFeatureReadout F.toRotationFamily p
      (L, z.2, stripMap (straightTransportFeatures C m T) z)).2.1 =
      cobordismFixedBoundary_sphereProductInclusion D (stripMap m z) := by
  change rotateAmbient F.rot (z.2, ambientFromRaw
    (fun d ↦ ofLp (stripMap (C.straightC m) z d : Vec3))) = _
  rw [ambientFromRaw_sphere, C.stripMap_straightC m hz]
  exact (F.incl_strip m hz).symm

/-- Exact full base feature under an exterior position identity and the
original frame-matrix identity. -/
theorem baseFeatures_eq_exteriorReadout
    (F : ChordRotationFlow C) (p : D → UnitSphere)
    (m : C(Square, D → UnitSphere)) (T : StripProductTransport (C.straightC m))
    (P' : C(Square, D → UnitSphere))
    (A : C(Square, Fibre →L[ℝ] Amb)) (L : Rot) (c : ℝ)
    {z : Point} (hz : z ∈ Floer.closedStrip)
    (hPos : stripMap P' z = stripMap m (z.1 + c, z.2))
    (hMat : stripMap A z = RotationField.readMap p
      (fun d ↦ F.rot d z.2 * stripMap T.matrixMap (z.1 + c, z.2) d * L d)) :
    stripMap (cobordismFixedBoundaryFeature (cobordismFixedBoundary_sphereProductInclusion D) P' A) z =
      exteriorFeatureReadout F.toRotationFamily p
        (L, z.2, stripMap (straightTransportFeatures C m T) (z.1 + c, z.2)) := by
  have hwidth : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  refine Prod.ext hwidth (Prod.ext ?_ hMat)
  change cobordismFixedBoundary_sphereProductInclusion D (stripMap P' z) = _
  rw [hPos]
  exact (exteriorFeatureReadout_position C F p m T L
    (z := (z.1 + c, z.2)) hz).symm

end JainFirst.Unconditional.ContinuationEquationContinuity
