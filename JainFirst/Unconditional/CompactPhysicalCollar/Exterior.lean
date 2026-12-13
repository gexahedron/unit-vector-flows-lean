module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
import all JainFirst.Floer.StripDomain

/-! Read the entire exterior feature with the actual ambient flow and a fixed end alignment. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactPhysicalCollar
open JainFirst.Unconditional.CompactEndFrames

open JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

local notation "S₀" => Floer.closedStrip
variable {D : Type} [Fintype D]
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)


variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)} {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (C : ChordFlowCoordinates P L₀ L₁ γ V)
  (F : AmbientFlow C) (a b : C(ChordInterval × ChordInterval,D → UnitSphere))


open JainFirst.Unconditional.StageGluing.Frames.Transport (stripParameter_val_le endLeft endRight)
open JainFirst.Native.BlockG2 (lengthShift_stripParameter)

open StageGluing.Frames.Transport ContinuationEquationContinuity
  CompactEndPhase

variable (U : Transports C a b)
local notation "c₀" => γ chordStart
local notation "Fr" m:max => CobordismFixedBoundaryAmbientFrame incl m
local notation "seam" => (fun r ↦ C.straightC (splice C a b (r / 2)))
local notation "straightOf" Y:max => (fun r : ℝ ↦ C.straightC (Y r))

local notation "Raw" => D → Fin 3 → ℝ
local notation "Rot" => D → M₃
local notation "Amb" => D → Vec3

def exterior (v : Rot × (ℝ × (Raw × Rot))) : Base :=
  (v.2.1, F.forward (v.2.1, ambientFromRaw v.2.2.1),
    physicalMatrix (c₀) F (v.2.1,fun d ↦ v.2.2.2 d * v.1 d))

theorem exterior_smooth : ContDiff ℝ ∞ (exterior C F) := by
  have ht : ContDiff ℝ ∞ (fun v : Rot × (ℝ × (Raw × Rot)) ↦ v.2.1) := by fun_prop
  have hx : ContDiff ℝ ∞ (fun v : Rot × (ℝ × (Raw × Rot)) ↦ ambientFromRaw v.2.2.1) :=
    (ambientFromRaw (D := D)).contDiff.comp (by fun_prop)
  have hM : ContDiff ℝ ∞ (fun v : Rot × (ℝ × (Raw × Rot)) ↦
      fun d ↦ v.2.2.2 d * v.1 d) := by
    refine contDiff_pi.2 fun d ↦ ?_
    exact ContDiff.mul (by fun_prop) (by fun_prop)
  exact ht.prodMk ((F.smooth.comp (ht.prodMk hx)).prodMk
    ((physicalMatrix_smooth (c₀) F).comp (ht.prodMk hM)))

theorem exterior_position (m : C(Square,Target)) (T : StripProductTransport (C.straightC m))
    (L : Rot) {z : Point} (hz : z ∈ S₀) :
    (exterior C F (L, z.2, stripMap (straightTransportFeatures C m T) z)).2.1 =
      incl (stripMap m z) := by
  change F.forward (z.2, ambientFromRaw
    (fun d ↦ ofLp (stripMap (C.straightC m) z d : Vec3))) = _
  rw [ambientFromRaw_sphere,F.read z.2 hz,C.stripMap_straightC m hz]
  exact congrArg (incl) (C.flow_back _ _)

theorem exterior_eq
    (m : C(Square, Target)) (T : StripProductTransport (C.straightC m))
    (Y : C(Square, Target))
    (A : C(Square, Fibre →L[ℝ] Amb)) (L : Rot) (c : ℝ)
    {z : Point} (hz : z ∈ S₀)
    (hPos : stripMap Y z = stripMap m (z.1 + c, z.2))
    (hMat : stripMap A z = physicalMatrix (c₀) F
      (z.2,fun d ↦ stripMap T.matrixMap (z.1 + c, z.2) d * L d)) :
    stripMap (cobordismFixedBoundaryFeature incl Y A) z =
      exterior C F (L, z.2, stripMap (straightTransportFeatures C m T) (z.1 + c, z.2)) := by
  have hwidth : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  refine Prod.ext hwidth (Prod.ext ?_ hMat)
  change incl (stripMap Y z) = _
  rw [hPos]
  exact (exterior_position C F m T L (z := (z.1 + c, z.2)) hz).symm

end JainFirst.Unconditional.CompactPhysicalCollar
