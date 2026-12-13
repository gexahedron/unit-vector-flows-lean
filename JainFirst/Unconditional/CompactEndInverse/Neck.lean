module

public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! The same signed translation puts the compact breaking into a centered chord chart. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndInverse
open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactEndResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactEndNeckFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactEndNeckDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndNeckDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndNeckJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))

local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripWeightLogDerivative)


def sideOf : Breaking R → Bool
  | .neg .. => false
  | .pos .. => true

theorem shift_eq (e : Breaking R) (L : ℝ) :
    e.phaseShift L = breakingShift (sideOf e) L := by cases e <;> rfl

theorem shift_center (e : Breaking R) (T : ℝ) :
    e.translation (2*T) = -breakingCenter (sideOf e) T := by
  cases e <;> simp [Breaking.translation,breakingCenter,breakingShift,sideOf]

def long (T : ℝ) : ℝ := max W.start (2*T)

theorem long_eq : ∀ᶠ T in atTop, long W T = 2*T := by
  filter_upwards [eventually_ge_atTop (W.start / 2)] with T ht
  exact max_eq_right (by linarith)

def memberAt (T : ℝ) := W.equation (long W T) (le_max_left _ _)

theorem flow_end (m : NondegenerateEnd R.base R.lower R.upper)
    (e : Breaking R) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (e.chart m).flow t = chordFlow R.base 0 t :=
  funext (hamiltonianFlow_eq_chordFlow R.base (e.chart m).hamiltonian_flow ht)

def chartAt (m : NondegenerateEnd R.base R.lower R.upper) (e : Breaking R) :
    MiddleChart R.base e.chord :=
  in_model (g := e.chord) (e.chart m) (flow_end m e 1 ⟨zero_le_one,le_rfl⟩)

def coordinatesAt (T : ℝ) : Point × Fibre → Fibre :=
  (chartAt m e).coordinates hND (memberAt W T).tube

theorem at_centre (T : ℝ) (z : Point) :
    (memberAt W T).tube.tube (z,0) = stripMap (e.preglue m (long W T)) z := by
  rw [← MiddleChart.centre_value,(memberAt W T).centre_map]

theorem in_coordinates (T : ℝ) {z : Point} (hz : z ∈ S₀) :
    coordinatesAt W T (z,0) =
      (chartAt m e).read (stripMap (e.preglue m (long W T))) z := by
  rw [coordinatesAt,MiddleChart.undone _ _ _ hz,at_centre]
  rfl

theorem time_coordinate (T : ℝ) (z : Point) (hz : z ∈ S₀) :
    (stripMap (memberAt W T).features z).2.1 = z.2 := by
  unfold memberAt JainFirst.Unconditional.CompactEndFrames.Family.equation
  rw [(W.atLength _ _).features_eq]
  change (chordParameter z.2 : ℝ) = z.2
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show z.2 ∈ Icc (0:ℝ) 1 from hz))

end JainFirst.Unconditional.CompactEndInverse
