module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.MapBounds
public import JainFirst.Unconditional.MovingEndFrames.Pullback
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Choose the two transports once and carry them along the actual preglue. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped Matrix.Norms.Operator BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance movingEndRotationsLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "J" => (Bool ⊕ D)
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance movingEndRotationsFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndRotationsProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
local notation "mid" => stripTransportMidpoint
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

structure EndTransports (a b : C(Square, Target)) where
  left : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC a) i)
  right : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC b) i)
  left_certified : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC a) i)
    (left i).matrix
  right_certified : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC b) i)
    (right i).matrix
  compactSet : Set Target
  compact : IsCompact compactSet
  positionBound : ℝ
  rotationBound : ℝ

structure RotationAt {a b : C(Square,Target)} (H : EndTransports a b)
    (P : C(Square, Target)) (length centre : ℝ) where
  position : ∀ q, P q ∈ H.compactSet
  derivative : ∀ z ∈ S₀,
    ‖fderivWithin ℝ (fun w ↦ incl (stripMap P w)) S₀ z‖ ≤ H.positionBound
  rotation : RotationField (sphereCoordsC P)
  rotation_jet : ∀ z ∈ S₀,
    ‖fderivWithin ℝ (stripMap rotation.matrixMap) S₀ z‖ ≤ H.rotationBound
  left : ∃ L : J → M₃, (∀ i, L i ∈ SO₃) ∧ ∀ i, ∀ z ∈ S₀, z.1 ≤ centre - 1 →
    rotation.matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap (H.left i).matrix (z.1 + (length / 2 - centre), z.2) * L i
  right : ∃ L : J → M₃, (∀ i, L i ∈ SO₃) ∧ ∀ i, ∀ z ∈ S₀, centre + 1 ≤ z.1 →
    rotation.matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap (H.right i).matrix (z.1 + (-(length / 2) - centre), z.2) * L i

theorem end_rotations {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {form : SmoothTwoForm I Target} {P : StripData form}
    {L₀ L₁ : Set Target} {γ : C(ChordInterval,Target)}
    {C : ChordFlowCoordinates P L₀ L₁ γ V} {a b : C(Square,Target)}
    (f : ℝ → ℝ) (U : ℝ → C(Square,Target))
    (hY : HeldCut C a b (fun t ↦ compactStripShift (f t) (U (2*t))))
    (hea : ∀ t, a (chordFinish,t) = γ chordStart)
    (heb : ∀ t, b (chordStart,t) = γ chordStart)
    (ha : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap a) S₀)
    (hb : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap b) S₀)
    {Ba Bb : ℝ}
    (hBa : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl (stripMap a w)) S₀ z‖ ≤ Ba)
    (hBb : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl (stripMap b w)) S₀ z‖ ≤ Bb)
    (hs : ∀ᶠ R in atTop, ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap (U R)) S₀)
    (hn : ∀ᶠ R in atTop, NeckSplice (sphereCoordsC (U R)) (sphereCoordsC a)
      (sphereCoordsC b) R (f (R/2))) :
    ∃ H : EndTransports a b, ∀ᶠ R in atTop, Nonempty (RotationAt H (U R) R (f (R/2))) := by
  obtain ⟨⟨K,hK,hp⟩,⟨B,hB⟩,hclose⟩ := end_map_bounds incl f U hY hea heb ha hb hBa hBb
  have hπ := sphereProjBound_nonneg D
  have hBY : ∀ᶠ R in atTop, ∀ i, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun z ↦ JainFirst.Unconditional.StageGluing.Frames.Transport.rawPt
        (stripMap (sphereCoordsC (U R)) z i)) S₀ z‖ ≤ sphereProjBound D * max B 0 := by
    filter_upwards [hs,hB] with R hR hBR
    intro i z hz
    rw [fderivWithin_congr' (fun w _ ↦ raw_stripMap_sphereCoordsC _ i w) hz]
    exact (norm_fderivWithin_raw_sphereCoordsC_le _ hR i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBR z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ)
  obtain ⟨Ta,Tb,Cf,hTa,hTb,hRot⟩ := exists_neckRotationFields_certified
    (sphereCoordsC a) (sphereCoordsC b) (sphereCoords (γ chordStart))
    (sphereCoordsC_coordinate_smooth a ha) (sphereCoordsC_coordinate_smooth b hb)
    (Ba := sphereProjBound D * max Ba 0) (Bb := sphereProjBound D * max Bb 0)
    (fun i z hz ↦ (norm_fderivWithin_raw_sphereCoordsC_le a ha i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBa z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    (fun i z hz ↦ (norm_fderivWithin_raw_sphereCoordsC_le b hb i hz).trans
      (mul_le_mul (norm_sphereProj_le i) ((hBb z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    (fun t ↦ congrArg sphereCoords (hea t)) (fun t ↦ congrArg sphereCoords (heb t))
    (fun R ↦ sphereCoordsC (U R)) (fun R ↦ f (R/2)) hn (sphereCoords_close _ _ hclose) hBY
  refine ⟨⟨Ta,Tb,hTa,hTb,K,hK,B,Cf⟩,?_⟩
  filter_upwards [hp,hB,hRot] with R hkp hb' hr
  obtain ⟨rot,hj,hl,hr'⟩ := hr
  exact ⟨⟨hkp,hb',rot,hj,hl,hr'⟩⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
