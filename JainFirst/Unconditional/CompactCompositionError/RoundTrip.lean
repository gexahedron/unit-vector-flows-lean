module

public import JainFirst.Unconditional.CompactCompositionError.Endpoint
public import JainFirst.Unconditional.CompactCompositionError.Selected
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! A based compact comparison uses the original two selected members and the fixed relative parameter at every neck. Its matching condition is equality of the complete middle chord. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Unconditional.ContinuationBreakingFrames
set_option synthInstance.maxHeartbeats 260000
variable {E : Type} [Fintype E]
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Amb" => (Dart E → Vec3)
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)

/-- The order here is left-to-right in the source coordinate. The map
on generators acts from input to output in the opposite order. -/
structure RoundTrip (E : Type) [Fintype E] where
  base : StripData (sphereProductForm (Dart E))
  middle : StripData (sphereProductForm (Dart E))
  lower : Set (Dart E → UnitSphere)
  upper : Set (Dart E → UnitSphere)
  transverse : NondegenerateEnd middle lower upper
  forward : CompactContinuationFamily (E := E) base middle
  reverse : CompactContinuationFamily (E := E) middle base
  bf : HilbertParameters
  br : HilbertParameters
  c : HilbertParameters

namespace RoundTrip

variable (R : RoundTrip E)

abbrev Outer := HamiltonianChord R.base R.lower R.upper
abbrev Middle := HamiltonianChord R.middle R.lower R.upper

abbrev Left (x : R.Middle) (o : R.Outer) :=
  ContinuationStrip (R.forward.family.data R.bf) (fun _ ↦ R.lower) (fun _ ↦ R.upper)
    x.val o.val

abbrev Right (i : R.Outer) (x : R.Middle) :=
  ContinuationStrip (R.reverse.family.data R.br) (fun _ ↦ R.lower) (fun _ ↦ R.upper)
    i.val x.val

def datum (T : ℝ) :=
  selectedCompactRelativeData R.forward R.reverse R.bf R.br T R.c

/-- All solutions may be used. In particular any index-zero subfamily
retains its original maps, chords and parameters without a new choice. -/
structure Matched where
  input : R.Outer
  output : R.Outer
  chord : R.Middle
  left : R.Left chord output
  right : R.Right input chord

namespace Matched

variable {R : RoundTrip E} (p : R.Matched)

def chart := coordinates R.transverse p.chord

def preglue (T : ℝ) : C(Square, Mₛ) := splice p.chart p.left.map p.right.map T

theorem admissible :
    ∀ᶠ T in atTop, Good p.chart p.left.map p.right.map T :=
  eventually_good p.chart p.left.map p.right.map p.left.smooth p.right.smooth
    p.left.atInput p.right.atOutput

theorem outer_chords {T : ℝ} (h : Good p.chart p.left.map p.right.map T)
    (t : ChordInterval) :
    p.preglue T (chordStart,t) = p.output.val t ∧
    p.preglue T (chordFinish,t) = p.input.val t := by
  obtain ⟨hl,hr⟩ := splice_paths p.chart p.left.map p.right.map h t
  exact ⟨hl.trans (p.left.atOutput t),hr.trans (p.right.atInput t)⟩

theorem boundary {T : ℝ} (h : Good p.chart p.left.map p.right.map T)
    (s : ChordInterval) :
    p.preglue T (s,chordStart) ∈ R.lower ∧ p.preglue T (s,chordFinish) ∈ R.upper :=
  splice_traces p.chart p.left.map p.right.map h p.left.atLower p.left.atUpper
    p.right.atLower p.right.atUpper s

end Matched

end RoundTrip

end JainFirst.Unconditional.CompactCompositionError
