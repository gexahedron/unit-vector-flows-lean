module

public import JainFirst.Unconditional.CompactEndResidual.Outer

/-! The same original physical end preglue in both orientations. No regularity or index restriction is needed for decay. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndResidual
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.HomotopyEndBreakingPreglue
  JainFirst.Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
variable {E : Type} [Fintype E]
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "Target" => (Dart E → UnitSphere)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))

variable {R : RoundTrip E} {δ : ℝ} (m : NondegenerateEnd R.base R.lower R.upper)

/-- The parameter belongs to the central relative member. The autonomous strip
has its original parametrization and shares its entire chord with that member. -/
inductive Breaking (R : RoundTrip E) where
  | neg (t : ℝ) (ht : 0 < t) (i x y : R.Outer)
      (w : Relative R t i x) (u : Strip R.base x y)
  | pos (t : ℝ) (ht : 0 < t) (o x y : R.Outer)
      (w : Relative R t x o) (u : Strip R.base y x)

def Breaking.length : Breaking R → ℝ
  | .neg t _ _ _ _ _ _ => t
  | .pos t _ _ _ _ _ _ => t

def Breaking.preglue (e : Breaking R) (L : ℝ) : C(Square,Target) :=
  match e with
  | .neg _ _ _ x _ w u => negativeBreakingPreglue (CompactCompositionError.coordinates m x) w u L
  | .pos _ _ _ x _ w u => positiveBreakingPreglue (CompactCompositionError.coordinates m x) w u L

def Breaking.error (δ : ℝ) (e : Breaking R) (L : ℝ) : ℝ≥0∞ :=
  physicalNorm J δ (R.datum e.length) (e.preglue m L)

theorem Breaking.decay (hδ : 0 ≤ δ) (hb : BaseWeight R δ) (e : Breaking R) :
    Tendsto (e.error m δ) atTop (𝓝 0) := by
  obtain ⟨hv,hu⟩ := jets hb
  cases e with
  | neg t ht i x y w u =>
    obtain ⟨_,_,h⟩ := exists_negativeBreakingPreglueAt_of_tail
      (CompactCompositionError.coordinates m x) w u (|t|+2) (by positivity) (tails R t).1
    exact negative_decay h J hND hδ (hv w) (hu u)
  | pos t ht o x y w u =>
    obtain ⟨_,_,h⟩ := exists_positiveBreakingPreglueAt_of_tail
      (CompactCompositionError.coordinates m x) w u (|t|+2) (by positivity) (tails R t).2
    exact positive_decay h J hND hδ (hv w) (hu u)


end JainFirst.Unconditional.CompactEndResidual
