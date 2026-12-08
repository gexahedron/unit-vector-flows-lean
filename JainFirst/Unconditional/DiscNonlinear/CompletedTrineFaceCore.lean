module

public import JainFirst.Native.NativeDiscFacePreglueFibre
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.TrineSpatialCompactTubeChart
import all JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Pairwise.TrineNativeDeterminantMaslov

/-!
# Literal selected local-S fibre preglue and its physical ends

The body is the native fibre preglue at the given original marked quotient
element, attachment coordinate and insertion scale. No representative, member,
weight, chord, or insertion data are changed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Pairwise.TrineAmbient
open NativeDiscFacePreglue Pairwise.NativeBaseStage Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}

/-- The selected trine evaluation fibre, before choosing insertion coordinates.
Its integer index is passed literally; the final native wrapper instantiates
it with the published determinant Maslov. -/
abbrev Fibre (F : TrineKleinHilbertHeightFamily εL) (a : HilbertParameters)
    (x : HamiltonianChord (F.data a) globalTrine globalEquators) (upper : Bool)
    (maslov : DiscClass (sideBrane globalTrine globalEquators upper) → ℤ) :=
  MaslovTwoEvaluationFiber triangleProductStructure maslov (sideChordPoint x upper)

variable {maslov : DiscClass (sideBrane globalTrine globalEquators upper) → ℤ}

/-- The literal native trine fibre preglue, without requiring the centre to solve Floer. -/
def preglue (b : Fibre F a x upper maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    C(ChordInterval × ChordInterval, TrineProduct) := fibrePreglue hσ b node hε

theorem preglue_smooth (b : Fibre F a x upper maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞ (stripMap (preglue b node hε)) closedStrip :=
  fibrePreglue_smooth hσ b node hε

theorem preglue_edges (b : Fibre F a x upper maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (side : Bool) (s : ℝ) :
    preglue b node hε (trineSpatialEdge side s) ∈ (trineArcBrane side).support := by
  rw [trineArcBrane_support]
  cases side
  · exact fibrePreglue_atLower hσ b node hε (stripParameter s)
  · exact fibrePreglue_atUpper hσ b node hε (stripParameter s)

theorem preglue_end (b : Fibre F a x upper maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (positive : Bool) (t : ChordInterval) :
    preglue b node hε (if positive = true then chordFinish else chordStart, t) = x.val t := by
  cases positive
  · exact fibrePreglue_atOutput hσ b node hε t
  · exact fibrePreglue_atInput hσ b node hε t

/-- This actual selected local-S chord is constant by the first-height
classification of the same datum, not a change to zero Hamiltonian. -/
theorem chord_constant (hεL : 0 < εL) (hπ : εL < Real.pi) (t : ChordInterval) :
    x.val t = x.val chordStart := by
  obtain ⟨other, input, hx⟩ :=
    firstSphereHeight_fourChord_classification (F.data a) εL (F.height a) hεL hπ x
  exact (hx t).trans (hx chordStart).symm

theorem preglue_constant_far (hεL : 0 < εL) (hπ : εL < Real.pi)
    (b : Fibre F a x upper maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z ∈ closedStrip) (hfar : 1 / 4 ≤ |z.1 - node|) :
    stripMap (preglue b node hε) z = x.val chordStart :=
  (fibrePreglue_eq_chord_of_far hσ b node hε hz hfar).trans
    (chord_constant hεL hπ (chordParameter z.2))

/-- The gap and fixed W¹,⁴ weight are taken from the very retained packet,
and the spectral realization is at the original full Hamiltonian chord. -/
theorem originalEnd {hεL : 0 < εL} {hπ : εL < Real.pi} {rate δ : ℝ}
    (h : OriginalLocalPacket εL hεL hπ rate δ F a) :
    0 < δ ∧ ∃ gap : ℝ, AdmissibleWeight δ gap ∧
      EndSpectralRealization (F.data a) (trineArcBrane false) (trineArcBrane true)
        (chordFlow (F.data a) 0) x gap := by
  obtain ⟨gap, hAcc, _⟩ := originalLocalPacket_nativeFields εL hεL hπ rate δ F a h
  obtain ⟨_, hδ, _, _, _, _, _, hEnd, _⟩ := hAcc
  exact ⟨hδ, gap x, hEnd x⟩

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.preglue_constant_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.preglue_constant_far

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.originalEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.originalEnd
