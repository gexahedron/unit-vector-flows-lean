module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Raw
import all JainFirst.Floer.StripDomain

/-! Joint smoothness on bounded windows for the extension of a coupled Hamiltonian flow. -/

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

def validInput (Y : ℝ → C(Square,Target)) (κ : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ d z, z ∈ S₀ → jointSpliceInput (straightOf Y) κ U.left U.right (c₀) d (L,z) ∈ spliceOpen

def joint (Y : ℝ → C(Square,Target)) (κ : ℝ → ℝ) (q : ℝ × Point) : Base :=
  (q.2.2, incl (stripMap (Y q.1) q.2), matrixAt C F a b U Y κ q)

theorem joint_smooth (Y : ℝ → C(Square,Target)) (κ : ℝ → ℝ) {N : ℝ}
    (hκ : ContDiff ℝ ∞ κ)
    (hY : ContMDiffOn 𝓘(ℝ,ℝ × Point) Iₛ ∞
      (fun p ↦ stripMap (Y p.1) p.2) (Ici N ×ˢ S₀))
    (hG : ∀ L, N ≤ L → validInput C a b U Y κ L) :
    ContDiffOn ℝ ∞ (joint C F a b U Y κ) (Ici N ×ˢ S₀) := by
  have hd := contDiffOn_rawStraightC_joint C Y hY
  have he := ((incl).contMDiff.comp_contMDiffOn hY).contDiffOn
  have hm : ContDiffOn ℝ ∞ (rawAt C a b U Y κ) (Ici N ×ˢ S₀) := by
    refine contDiffOn_pi.2 fun d ↦ (contDiffOn_spliceFrame _ _).comp
      (contDiffOn_jointSpliceInput (straightOf Y) κ U.left U.right (c₀) hκ
        (fun i ↦ contDiffOn_pi.1 hd i) d) ?_
    exact fun p hp ↦ hG p.1 hp.1 d p.2 hp.2
  have hw : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  exact hw.contDiffOn.prodMk
    (he.prodMk ((physicalMatrix_smooth (c₀) F).comp_contDiffOn (hw.contDiffOn.prodMk hm)))

theorem joint_eq (Y : ℝ → C(Square,Target)) (κ : ℝ → ℝ)
    (L : ℝ) (S : Fr (Y L)) (h : FollowsShift C F a b U L (-κ L) S)
    (z : Point) (hz : z ∈ S₀) :
    stripMap (cobordismFixedBoundaryFeature incl (Y L) S.matrix) z =
      joint C F a b U Y κ (L,z) := by
  change ((chordParameter z.2 : ℝ),incl (stripMap (Y L) z),stripMap S.matrix z) = _
  rw [physical_matrix C F a b U Y κ L S h z hz,
    show (chordParameter z.2 : ℝ) = z.2 from congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
  rfl

end JainFirst.Unconditional.CompactPhysicalCollar
