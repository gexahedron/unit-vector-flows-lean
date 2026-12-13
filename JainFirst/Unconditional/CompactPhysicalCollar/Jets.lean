module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Sides
import all JainFirst.Floer.StripDomain

/-! Uniform convergence of each translated exterior jet in ambient coordinates. -/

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

def endJet (m : C(Square,Target)) (T : StripProductTransport (C.straightC m)) (A : Rot)
    (s : ℝ) (z : Point) : Base × (Point →L[ℝ] Base) :=
  readoutFirstJet (exterior C F) (A, z.2,
    featureJet (straightTransportFeatures C m T) (z.1 + s,z.2))

theorem fixed_jet {N : ℝ} (m : C(Square,Target)) (T : StripProductTransport (C.straightC m)) (A : Rot)
    (p : Ici N) :
    TendstoUniformlyOn (fun _ : Ici N ↦ endJet C F m T A 0)
      (endJet C F m T A 0) (𝓝 p) S₀ := by
  exact fun _ hu ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu

section Physical

variable {E : Type} [Fintype E]
  {J : StripData (sphereProductForm (Dart E))} {L H : Set (Dart E → UnitSphere)}
  {g : C(ChordInterval, (Dart E → UnitSphere))}
  (B : ChordFlowCoordinates J L H g V) (G : AmbientFlow B)

theorem shifted_jet {N : ℝ} (e : NondegenerateEnd J L H)
    {i o : HamiltonianChord J L H} (u : Strip J i o)
    (T : StripProductTransport (B.straightC u.map))
    (hT : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (B.straightC u.map) d)
      (T.coords d).matrix)
    (A : Dart E → M₃) (s : Ici N → ℝ) (hs : Continuous s) (p : Ici N) :
    TendstoUniformlyOn (fun r : Ici N ↦ endJet B G u.map T A (s r))
      (endJet B G u.map T A (s p)) (𝓝 p) S₀ := by
  obtain ⟨K,hK⟩ := fixedStraightFeatures_jet_bound B e u T hT
  exact tendstoUniformlyOn_readoutFirstJet_translated _
    (exterior_smooth B G) (fun _ ↦ A) continuous_const s hs _ hK
    (fixedStraightFeatures_jet_translation B e u T hT) p

end Physical

end JainFirst.Unconditional.CompactPhysicalCollar
