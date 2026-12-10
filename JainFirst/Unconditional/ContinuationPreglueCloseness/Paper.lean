module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeProperty
public import JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl

/-!
# Entire-square preglue closeness for every original paper family

The original compact and moving geometric producers discharge every
confinement input.  The resulting theorem covers all nine stored paper
constructors and every original family member.  Its conclusion is the
full compactified-square distance to the literal retained preglue at the
supplied normalized necks, for each supplied pair of component readings.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer Floer.V4 NativeInterface.V2 Analysis _root_.JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

section Compact

variable {E : Type} [Fintype E]

local notation "X" => Dart E → UnitSphere
local notation "Ω" => sphereProductForm (Dart E)

/-- Full-distance closeness for every supplied original breaking of
one member of a stored compact continuation family. -/
def CompactBreakingPreglueCloseness {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters)
    (L₀ L₁ : Set X) : Prop :=
  NativeBreakingPreglueCloseness (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁)
    (fun positive ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁)

end Compact

section Moving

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

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge
  hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

/-- Full-distance closeness on the literal selected cylindrical member,
including its original moving lower track and either moving direction. -/
def MovingBreakingPreglueCloseness (K : CylFamily) (c : HilbertParameters) : Prop :=
  NativeBreakingPreglueCloseness (K.family.data c) Lret (fun _ ↦ Uret)
    (fun _ ↦ Aret) (fun positive ↦ Lret (if positive then chordFinish else chordStart))
    (fun _ ↦ Uret)

end Moving

section Paper

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)

/-- The original full-square conclusion for every member of each of the
nine required paper families, retaining all original selected data. -/
def PaperBreakingPreglueCloseness (problem : PaperContinuation hQ W ordinaryAxes F aL) : Prop :=
  match problem with
  | .ordinary _ _ s Kf => ∀ b, CompactBreakingPreglueCloseness Kf b G.vertexConstraint (edgeStage s)
  | .compactPhysical i Kf => ∀ b, CompactBreakingPreglueCloseness Kf b
      G.vertexConstraint (Y i).support
  | .compactFinal i Kf => ∀ b, CompactBreakingPreglueCloseness Kf b
      (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
  | .ordinaryToIncoming _ s Kf => ∀ b, CompactBreakingPreglueCloseness Kf b
      G.vertexConstraint (Y (s, false)).support
  | .incomingToOrdinary _ s Kf => ∀ b, CompactBreakingPreglueCloseness Kf b
      G.vertexConstraint (Y (s, false)).support
  | .selectedCompact _ _ i Kf => ∀ b, CompactBreakingPreglueCloseness Kf b
      G.vertexConstraint (Y i).support
  | .ordinaryToSelectedIncoming _ s _ Kf => ∀ b, CompactBreakingPreglueCloseness Kf b
      G.vertexConstraint (Y (s, false)).support
  | .selectedIncomingToOrdinary _ s _ Kf => ∀ b, CompactBreakingPreglueCloseness Kf b
      G.vertexConstraint (Y (s, false)).support
  | .selectedMoving s _ p b _ Kf => ∀ c, MovingBreakingPreglueCloseness hQ W s p b Kf c

/-- Every original paper continuation problem satisfies the complete
two-sign preglue-closeness theorem.  The geometric confinement producer
discharges its analytic inputs, while the conclusion keeps the supplied
sequence, component readings, chord-flow chart and normalized necks. -/
theorem paperBreakingPreglueCloseness (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperBreakingPreglueCloseness hQ W ordinaryAxes F aL problem := by
  have h := paperBreakingConfinement hQ W ordinaryAxes F aL problem
  cases problem <;> exact fun b ↦ nativeBreakingPreglueCloseness_of_confinement (h b)

end Paper

end JainFirst.Unconditional.ContinuationPreglueCloseness
