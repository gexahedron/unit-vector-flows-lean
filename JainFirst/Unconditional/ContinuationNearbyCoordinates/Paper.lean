module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.CompactFamily
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingFamily
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetSelectedEnds
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetMovingEnds

/-!
# Nearby native continuation strips in the original retained coordinates

Every constructor of `PaperContinuation` is covered at the ORIGINAL common
weight, with the original complete endpoint paths and the SAME retained tube
family. The coordinate bound concerns continuous coordinate values only.
Weighted first-jet membership is proved separately from the original end-rate
certificates; no weighted norm bound is inferred from uniform map distance.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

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
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- The full nearby-coordinate statement on every member of every required
continuation family, retaining the supplied frames `T` literally. -/
def PaperNearbyCoordinates (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) : Prop :=
  match problem, T with
  | .ordinary _ _ _ _, T => ∀ b, CompactNearbyCoordinatesOf (T b)
  | .compactPhysical _ _, T => ∀ b, CompactNearbyCoordinatesOf (T b)
  | .compactFinal _ _, T => ∀ b, CompactNearbyCoordinatesOf (T b)
  | .ordinaryToIncoming _ _ _, T => ∀ b, CompactNearbyCoordinatesOf (T b)
  | .incomingToOrdinary _ _ _, T => ∀ b, CompactNearbyCoordinatesOf (T b)
  | .selectedCompact _ _ _ _, T => ∀ b, CompactNearbyCoordinatesOf (T b)
  | .ordinaryToSelectedIncoming _ _ _ _, T => ∀ b, CompactNearbyCoordinatesOf (T b)
  | .selectedIncomingToOrdinary _ _ _ _, T => ∀ b, CompactNearbyCoordinatesOf (T b)
  | .selectedMoving _ _ _ _ _ _, T => ∀ c, MovingNearbyCoordinatesOf (T c)

/-- The original common-weight certificate already includes positivity. -/
theorem originalPacketWeight_pos (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ) : 0 < δ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hEndpoints⟩ := hWeight
  exact hEndpoints.1.1

/-- All nine original problems, for any already-retained admissible frame
family and its actual boundary traces. Every endpoint-rate input is discharged
by the original packet certificate; no coordinate membership is assumed. -/
theorem paperNearbyCoordinates_of_retained (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (B : RetainedPaperBoundaryTraces hQ W ordinaryAxes F aL δ problem T) :
    PaperNearbyCoordinates hQ W ordinaryAxes F aL δ problem T := by
  obtain ⟨_, _, _, _, hRate, hOutgoing, hIncoming, _, _, _, hEndpoints⟩ := hWeight
  have hδ : 0 ≤ δ := hEndpoints.1.1.le
  have hOrd := hEndpoints.1.2.2.1
  have hCyl := hEndpoints.1.2.2.2.1
  cases problem with
  | ordinary Pm Pp s Kf =>
    intro b
    exact compactNearbyCoordinatesOf (T b) hδ (B b)
      (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.ordinary Pm Pp s Kf) b)
      (ordinaryEndpointEndJets G φ Pm s (hOrd Pm))
      (ordinaryEndpointEndJets G φ Pp s (hOrd Pp))
      (Kf.family.exact_negative b) (Kf.family.exact_positive b)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  | compactPhysical i Kf =>
    intro b
    exact compactNearbyCoordinatesOf (T b) hδ (B b)
      (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.compactPhysical i Kf) b)
      (cylindricalPhysicalEndpointEndJets G φ edge hRef Up hUp hR a i hCyl)
      (cylindricalPhysicalEndpointEndJets G φ edge hRef Up hUp hR a i hCyl)
      (Kf.family.exact_negative b) (Kf.family.exact_positive b)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  | compactFinal i Kf =>
    intro b
    exact compactNearbyCoordinatesOf (T b) hδ (B b)
      (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.compactFinal i Kf) b)
      (cylindricalFinalEndpointEndJets G φ edge hRef Up hUp hR a i hCyl)
      (cylindricalFinalEndpointEndJets G φ edge hRef Up hUp hR a i hCyl)
      (Kf.family.exact_negative b) (Kf.family.exact_positive b)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  | ordinaryToIncoming P s Kf =>
    intro b
    apply compactNearbyCoordinatesOf (T b) hδ (B b)
      (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.ordinaryToIncoming P s Kf) b)
      ?_ (cylindricalPhysicalEndpointEndJets G φ edge hRef Up hUp hR a (s, false) hCyl)
      (Kf.family.exact_negative b) (Kf.family.exact_positive b)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [NativeSelectedContinuationFredholm.compactIncoming_support_eq]
    exact ordinaryEndpointEndJets G φ P s (hOrd P)
  | incomingToOrdinary P s Kf =>
    intro b
    apply compactNearbyCoordinatesOf (T b) hδ (B b)
      (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.incomingToOrdinary P s Kf) b)
      (cylindricalPhysicalEndpointEndJets G φ edge hRef Up hUp hR a (s, false) hCyl) ?_
      (Kf.family.exact_negative b) (Kf.family.exact_positive b)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [NativeSelectedContinuationFredholm.compactIncoming_support_eq]
    exact ordinaryEndpointEndJets G φ P s (hOrd P)
  | selectedCompact pm pp i Kf =>
    intro b
    exact compactNearbyCoordinatesOf (T b) hδ (B b)
      (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.selectedCompact pm pp i Kf) b)
      (selectedCompactEndpointEndJets G φ edge hRate pm i)
      (selectedCompactEndpointEndJets G φ edge hRate pp i)
      (Kf.family.exact_negative b) (Kf.family.exact_positive b)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  | ordinaryToSelectedIncoming P s p Kf =>
    intro b
    apply compactNearbyCoordinatesOf (T b) hδ (B b)
      (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.ordinaryToSelectedIncoming P s p Kf) b)
      ?_ (selectedCompactEndpointEndJets G φ edge hRate p (s, false))
      (Kf.family.exact_negative b) (Kf.family.exact_positive b)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [NativeSelectedContinuationFredholm.compactIncoming_support_eq]
    exact ordinaryEndpointEndJets G φ P s (hOrd P)
  | selectedIncomingToOrdinary P s p Kf =>
    intro b
    apply compactNearbyCoordinatesOf (T b) hδ (B b)
      (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.selectedIncomingToOrdinary P s p Kf) b)
      (selectedCompactEndpointEndJets G φ edge hRate p (s, false)) ?_
      (Kf.family.exact_negative b) (Kf.family.exact_positive b)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [NativeSelectedContinuationFredholm.compactIncoming_support_eq]
    exact ordinaryEndpointEndJets G φ P s (hOrd P)
  | selectedMoving s he p bCyl forward Kf =>
    intro c
    have hneg := Kf.lower_negative_collar
    have hpos := Kf.lower_positive_collar
    apply movingNearbyCoordinatesOf (T c) hδ (B c)
      (paperLimitLevelsComplete hQ W ordinaryAxes F aL
        (.selectedMoving s he p bCyl forward Kf) c)
      ?_ ?_ (Kf.family.exact_negative c) (Kf.family.exact_positive c)
      (fun r hr ↦ (hneg (stripParameter r) (Or.inr ⟨r, hr, rfl⟩)).trans
        (hneg chordStart (Or.inl rfl)).symm)
      (fun _ _ ↦ rfl)
      (fun r hr ↦ (hpos (stripParameter r) (Or.inr ⟨r, hr, rfl⟩)).trans
        (hpos chordFinish (Or.inl rfl)).symm)
      (fun _ _ ↦ rfl)
    · rw [hneg chordStart (Or.inl rfl)]
      cases forward with
      | true =>
          exact selectedMovingEndpointEndJets hQ W s
            (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) (hOutgoing s) p bCyl
      | false =>
          exact selectedMovingEndpointEndJets hQ W s
            (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) (hIncoming s he) p bCyl
    · rw [hpos chordFinish (Or.inl rfl)]
      cases forward with
      | true =>
          exact selectedMovingEndpointEndJets hQ W s
            (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) (hIncoming s he) p bCyl
      | false =>
          exact selectedMovingEndpointEndJets hQ W s
            (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) (hOutgoing s) p bCyl

/-- **Action `continuation-maps--breaking-nearby-coordinates`.** At the
original positive packet weight, every retained breaking family in every one
of the nine paper continuation problems has one physical tolerance, one
coordinate-value constant and an eventual neck threshold. Every sufficiently
close same-ended native strip is recovered by the SAME retained tube from a
state in its original weighted source, coordinate region and core, with both
true boundary traces. Only the continuous coordinate values have the stated
linear bound in compactified-map distance. -/
theorem paperNearbyCoordinates (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperNearbyCoordinates hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL
        (originalPacketWeight_pos hQ W ordinaryAxes F aL hWeight).le problem) :=
  paperNearbyCoordinates_of_retained hQ W ordinaryAxes F aL hWeight problem _
    (retainedPaperBoundaryTraces hQ W ordinaryAxes F aL
      (originalPacketWeight_pos hQ W ordinaryAxes F aL hWeight).le problem)

end JainFirst.Unconditional.ContinuationNearbyCoordinates
