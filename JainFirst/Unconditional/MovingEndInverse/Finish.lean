module

public import JainFirst.Unconditional.MovingEndInverse.Fill
import all JainFirst.Pairwise.NativeRelativeContinuationMovingData
public import JainFirst.Unconditional.MovingHomotopyLevels.Graph

/-! Complete a moving profile at its two full chords and preserve its original punctures. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingEndInverse

open MovingHomotopyLevels

open ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, R2)

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationCentralSmallEnergy

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

set_option quotPrecheck false
local notation "Lfix" => cobordismFixedBoundaryLower (WB).outgoingProfile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "Lend" => (fun b' : Bool ↦ Lret (if b' then chordFinish else chordStart))
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)

open Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving

variable
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef upper hUpper WB a forward
local notation "Lrev" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a (!forward)

variable {T : ℕ → ℝ}


open ContinuationRemovable ContinuationChordEnds ContinuationChordMatching

local notation "nativeD" => ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD)
local notation "Start" => HamiltonianChord Aret (Lret chordStart) Uret
local notation "Finish" => HamiltonianChord Aret (Lret chordFinish) Uret

theorem finish_window
    {input output : C(ChordInterval,CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
    (u : ∀ n, ContinuationStrip (datum (T n)) (track (T n)) (fun _ ↦ Uret) input output)
    {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    {D' : nativeD} {l : ChordInterval → Set M} {L₀ L₁ : Set M}
    (hfill : CanFill (edge := edge) W s D' l)
    (hc : LimitLevelsComplete D' l (fun _ ↦ Uret) Aret Aret L₀ Uret L₁ Uret)
    (hD : D'.complexStructure = (ContinuationData.ofStripData Aret).complexStructure)
    {σ : ℕ → ℕ} {a' : ℕ → ℝ} {Z : Finset R2} {v : R2 → M} {δ : ℝ}
    (h : Profile (D := datum ∘ T) (low := track ∘ T) (x := fun _ ↦ input)
      (y := fun _ ↦ output) u Bret δ B σ a' D' (l ∘ stripParameter) Z v) :
    ∃ (o : HamiltonianChord Aret L₀ Uret) (i : HamiltonianChord Aret L₁ Uret)
      (w : ContinuationStrip D' l (fun _ ↦ Uret) i.val o.val),
      Seen (D := datum ∘ T) (low := track ∘ T) (x := fun _ ↦ input)
        (y := fun _ ↦ output) u σ a' Z w := by
  have hJ : SameStructure (datum ∘ T) σ a' D' := by
    intro q
    refine Eventually.of_forall fun n y ↦ ?_
    dsimp only [comp_apply]
    rw [translatedData_sameComplexStructure,hD]
    change (ContinuationData.ofStripData Aret).complexStructure.tangentEndomorphism
      ((q.1 + a' n,q.2 + 0),y) = _
    rw [add_zero,NativeRelativeContinuation.ofStripData_structure Aret,
      NativeRelativeContinuation.ofStripData_structure Aret q]
  have hK := isCompact_cylindricalCompactPerturbationRegion edge WB
  obtain ⟨w,hw⟩ := hfill (profile_input u hK hB h hJ)
  obtain ⟨o,i,V',hV⟩ := complete_central_level hc hw
  exact ⟨o,i,V',seen_of_filling u h hJ V' (fun {_} hz ↦ (hV _ hz.1).trans (hw.eq_off hz))⟩

end JainFirst.Unconditional.MovingEndInverse
