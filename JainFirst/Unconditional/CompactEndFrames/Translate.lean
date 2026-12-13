module

public import JainFirst.Unconditional.CompactCompositionFrames.Retained
public import JainFirst.Unconditional.MovingEndFrames.MapBounds

/-! Translate the actual centered frame without changing its jet bounds. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactEndFrames

open JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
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


/-- Both signs keep the same two frame transports. The translation acts on the entire
compactified strip, including its boundary values. -/
def FollowsShift (U : Transports C a b) (R v : ℝ)
    {Y : C(Square,Target)} (Fr : CobordismFixedBoundaryAmbientFrame incl Y) : Prop :=
  Y = compactStripShift v (splice C a b (R/2)) ∧
  ∃ S : CobordismFixedBoundaryAmbientFrame incl (splice C a b (R/2)),
    Follows C F a b U (R/2) S ∧ Fr.matrix = compactStripShift v S.matrix

theorem translate_frame (U : Transports C a b) {R Bp Bf : ℝ}
    (hp : ∀ z ∈ S₀, ‖fderivWithin ℝ (incl ∘ stripMap (splice C a b (R/2))) S₀ z‖ ≤ Bp)
    (S : CobordismFixedBoundaryAmbientFrame incl (splice C a b (R/2)))
    (hs : Follows C F a b U (R/2) S)
    (ht : ∀ q, cobordismFixedBoundaryFeature incl (splice C a b (R/2)) S.matrix q ∈
          F.features (γ chordStart))
    (hf : ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap S.matrix) S₀ z‖ ≤ Bf)
    (v : ℝ) (Y : C(Square,Target)) (hy : Y = compactStripShift v (splice C a b (R/2))) :
    (∀ z ∈ S₀, ‖fderivWithin ℝ (incl ∘ stripMap Y) S₀ z‖ ≤ Bp) ∧
    ∃ Fr : CobordismFixedBoundaryAmbientFrame incl Y,
      FollowsShift C F a b U R v Fr ∧
      (∀ q, cobordismFixedBoundaryFeature incl Y Fr.matrix q ∈ F.features (γ chordStart)) ∧
      ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap Fr.matrix) S₀ z‖ ≤ Bf := by
  let A := compactStripShift v S.matrix
  have ht' : ∀ q, cobordismFixedBoundaryFeature incl Y A q ∈ F.features (γ chordStart) := by
    intro q
    rw [hy]
    change ((q.2 : ℝ),incl (compactStripShift v (splice C a b (R/2)) q),
      compactStripShift v S.matrix q) ∈ _
    rw [compactStripShift_apply,compactStripShift_apply]
    exact ht (lengthShift v q.1,q.2)
  have he : stripMap A = fun z : Point ↦ stripMap S.matrix (v+z.1,z.2) := by
    funext z
    unfold A
    rw [stripMap_compactStripShift,add_comm]
  have ha : ContDiffOn ℝ ∞ (stripMap A) S₀ := by
    rw [he]
    exact S.matrix_smooth.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz ↦ hz)
  obtain ⟨Fr,hFr⟩ := ambient_of_features F _ _ _ ha ht'
  refine ⟨?_,Fr,⟨hy,S,hs,hFr⟩,by rw [hFr]; exact ht',?_⟩
  · intro z hz
    rw [hy,Function.comp_def,shifted_strip_derivative]
    exact hp _ hz
  · intro z hz
    rw [hFr,he]
    have heq : S₀ = (univ : Set ℝ) ×ˢ Icc (0:ℝ) 1 :=
      Set.ext fun _ ↦ ⟨fun h ↦ ⟨mem_univ _,h⟩,fun h ↦ h.2⟩
    have eq := JainFirst.StripCompactness.fderivWithin_strip_translate (u := stripMap S.matrix) v z
    have hh := hf (v+z.1,z.2) hz
    rw [heq] at hh ⊢
    exact (congrArg norm eq).trans_le hh


end JainFirst.Unconditional.CompactEndFrames
