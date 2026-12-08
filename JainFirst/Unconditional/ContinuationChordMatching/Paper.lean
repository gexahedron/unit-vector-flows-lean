module

public import JainFirst.Unconditional.ContinuationChordMatching.Compact
public import JainFirst.Unconditional.ContinuationChordMatching.Cylindrical
public import JainFirst.Unconditional.ContinuationChordEnds.Paper
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.CylindricalGraphBraneAttachment

/-!
# Matched chains for every required selected continuation problem

Blueprint action `continuation-maps--level-chord-matching` ("Match the chords of the continuation levels"):

"For every required selected continuation problem, the same subsequence and ordered levels of
continuation-maps--ordered-levels, completed using continuation-maps--central-removable-singularities and
continuation-maps--central-level-chord-ends, form a matched chain between the original complete outer chords.
Consecutive levels share the identical full chord of their common retained datum."

The required selected continuation problems are the nine constructors of
`NativeSelectedContinuationRegularity.PaperContinuation`. `PaperLevelsMatch problem` states, for EVERY member
of the problem's stored family, every bounded-energy sequence of native strips of that member between
complete chords, and EVERY witness of the ordered-levels output for that sequence (the selection `S` with its
subsequence and centres, the central limit `vc` with its punctures `Zc`, the vanishing escaping-window clause and
the energy budget), that the completed levels of exactly these objects form a matched chain
(`MatchedLevelChain … , Matched`). `paperLevelsMatch` proves it for every problem.

The chord-end statements are those of `paperLimitLevelsComplete` (the member) and of the autonomous end data in
their retained regimes (`limitLevelsComplete_autonomous` with the regimes of ChordEnds/Families.lean); the
branes are those of the removal action (`compact_removal_branes_*`); finiteness of the complete chords is read
from the retained data (`chordFiniteness`, the fields of `EndMembers`, `chordFinalFrameChordEquiv`,
`retained_cylindrical_tail_finite_chords`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordMatching

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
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
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-! ## The autonomous end data and their chords -/

section Ends

variable {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : Λ}

/-- Chord-end statement of an ordinary stage datum with its literal labels. -/
theorem ordinary_autonomous (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) :
    LimitLevelsComplete (ContinuationData.ofStripData (P.data s)) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ edgeStage s) (P.data s) (P.data s) G.vertexConstraint (edgeStage s)
      G.vertexConstraint (edgeStage s) := by
  have := vertexBrane_boundaryless (G := G) (φ := φ)
  have := vertexBrane_isManifold (G := G) (φ := φ)
  have := stageBrane_boundaryless (E := E) s
  have := stageBrane_isManifold (E := E) s
  exact limitLevelsComplete_autonomous hσ (sphereProductInclusion_contMDiff (Dart E))
    (JainFirst.Unconditional.Extraction.SmallEnergy.sphereProductInclusion_isEmbedding (Dart E))
    (ordinaryStage_endpointRegime G φ P s) (vertexBrane_support_isClosed G φ)
    (stageBrane_support_isClosed s) (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex)
    (nativeStageBrane_support s)

/-- Chord-end statement of an ordinary stage datum with the literal incoming image label. -/
theorem ordinary_autonomous_incoming (P : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) :
    LimitLevelsComplete (ContinuationData.ofStripData (P.data s)) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y (s, false)).support) (P.data s) (P.data s) G.vertexConstraint
      (Y (s, false)).support G.vertexConstraint (Y (s, false)).support := by
  have := vertexBrane_boundaryless (G := G) (φ := φ)
  have := vertexBrane_isManifold (G := G) (φ := φ)
  have := stageBrane_boundaryless (E := E) s
  have := stageBrane_isManifold (E := E) s
  exact limitLevelsComplete_autonomous hσ (sphereProductInclusion_contMDiff (Dart E))
    (JainFirst.Unconditional.Extraction.SmallEnergy.sphereProductInclusion_isEmbedding (Dart E))
    (ordinaryStage_endpointRegime G φ P s) (vertexBrane_support_isClosed G φ)
    (stageBrane_support_isClosed s) (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex)
    ((nativeStageBrane_support s).trans
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)

/-- Chord-end statement of a retained cylindrical compact end datum. -/
theorem cylCompact_autonomous (A : StripData (sphereProductForm (Dart E))) (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (I₁ := nativeStageModel i.1) A (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR small edge i)) :
    LimitLevelsComplete (ContinuationData.ofStripData A) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y i).support) A A G.vertexConstraint (Y i).support G.vertexConstraint
      (Y i).support := by
  have := vertexBrane_boundaryless (G := G) (φ := φ)
  have := vertexBrane_isManifold (G := G) (φ := φ)
  have := traceBrane_boundaryless (hR := hR) (edge := edge) i
  have := traceBrane_isManifold (hR := hR) (edge := edge) i
  exact limitLevelsComplete_autonomous hσ (sphereProductInclusion_contMDiff (Dart E))
    (JainFirst.Unconditional.Extraction.SmallEnergy.sphereProductInclusion_isEmbedding (Dart E))
    (cylindricalCompactEnd_endpointRegime G φ hR small edge A i hEnd)
    (vertexBrane_support_isClosed G φ) (traceEndBrane_support_isClosed hR small edge i)
    (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex) rfl

include hQ in
/-- Chord-end statement of the retained final-frame end datum. -/
theorem final_autonomous (i : Finset E × Bool) :
    LimitLevelsComplete (ContinuationData.ofStripData (Final i))
      (fun _ ↦ chordFinalLower (Physical i) G.vertexConstraint) (fun _ ↦ (Y i).support)
      (Final i) (Final i) (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
      (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support := by
  have : (ContinuationWeight.chordFinalLowerBrane (Physical i) B₀).model.Boundaryless :=
    vertexBrane_boundaryless (G := G) (φ := φ)
  have : IsManifold (ContinuationWeight.chordFinalLowerBrane (Physical i) B₀).model ∞
      (ContinuationWeight.chordFinalLowerBrane (Physical i) B₀).carrier :=
    vertexBrane_isManifold (G := G) (φ := φ)
  have := traceBrane_boundaryless (hR := hR) (edge := edge) i
  have := traceBrane_isManifold (hR := hR) (edge := edge) i
  have hnd' : NondegeneratePair (I₀ := (B₀).model) (I₁ := (Y i).model) (Physical i)
      (hσ).isNondegenerate (B₀).embedding (Y i).embedding (chordFlow (Physical i) 0) :=
    nondegeneratePair_chordFlow (Physical i) (hσ).isNondegenerate (B₀).embedding
      (Y i).embedding (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageParam_isLagrangianEmbedding hR small edge i)
      (JainFirst.Unconditional.OrdinaryStage.vertexStage_complementary_dimensions G φ i.1).symm
      (physicalEnd_of_hQ hQ i)
  have hreg : EndpointRegime hσ (Final i) (ContinuationWeight.chordFinalLowerBrane (Physical i) B₀)
      (Y i) := finalFrame_endpointRegime hσ (Physical i) B₀ (Y i) hnd'
  have hsupp : (ContinuationWeight.chordFinalLowerBrane (Physical i) B₀).support =
      chordFinalLower (Physical i) G.vertexConstraint := by
    rw [ContinuationWeight.chordFinalLowerBrane_support, vertexBrane_support_eq]
  exact limitLevelsComplete_autonomous hσ (sphereProductInclusion_contMDiff (Dart E))
    (JainFirst.Unconditional.Extraction.SmallEnergy.sphereProductInclusion_isEmbedding (Dart E))
    hreg (finalFrameLower_support_isClosed hσ (Physical i) B₀ (vertexBrane_support_isClosed G φ))
    (traceEndBrane_support_isClosed hR small edge i) hsupp rfl

/-- Finitely many complete chords of an ordinary stage datum at the incoming image label. -/
theorem ordinary_chords_finite_incoming (P : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) :
    Finite (HamiltonianChord (P.data s) G.vertexConstraint (Y (s, false)).support) := by
  rw [compact_false_image_upper_support edge hR s]
  exact chordFiniteness G φ ordinaryAxes F aL P s

include hQ in
/-- Finitely many complete chords of a retained compact member. -/
theorem selected_chords_finite (p : Λ) (i : Finset E × Bool) :
    Finite (HamiltonianChord (Q.data p i) G.vertexConstraint (Y i).support) :=
  (hQ p i).2.2.2.2.2.2.1

include hQ in
/-- Finitely many complete chords of a physical end (the seed member). -/
theorem physical_chords_finite (i : Finset E × Bool) :
    Finite (HamiltonianChord (Physical i) G.vertexConstraint (Y i).support) := by
  have h := selected_chords_finite hQ 0 i
  rw [(hQ 0 i).2.2.2.2.1] at h
  exact h

include hQ in
/-- Finitely many complete chords of a final-frame end. -/
theorem final_chords_finite (i : Finset E × Bool) :
    Finite (HamiltonianChord (Final i) (chordFinalLower (Physical i) G.vertexConstraint)
      (Y i).support) := by
  have := physical_chords_finite hQ i
  exact Finite.of_equiv _ (chordFinalFrameChordEquiv (Physical i) hσ)

end Ends

/-! ## The selected moving end datum -/

section Moving

local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a
set_option quotPrecheck false in
local notation "Lout" => lowerBrane G φ edge (Physical (∅, false))
  (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
set_option quotPrecheck false in
local notation "Lin" => lowerBrane G φ edge (Physical (∅, false))
  (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))

/-- Chord-end statement of the selected cylindrical member at both literal end labels of the moving track
(zero Hamiltonian, noncompact ambient; regimes `cylindricalEdgeOutgoing_endpointRegime`,
`cylindricalEdgeIncoming_endpointRegime`). -/
theorem selectedMoving_autonomous (s : Finset E) (he : edge ∉ s) (p b : Λ) (forward : Bool)
    (K : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a
      (retainedData hQ W p s b) forward) :
    ∀ positive : Bool, LimitLevelsComplete (ContinuationData.ofStripData (retainedData hQ W p s b))
      (fun _ ↦ Track forward (if positive then chordFinish else chordStart))
      (fun _ ↦ (upperBrane edge hR s).support) (retainedData hQ W p s b) (retainedData hQ W p s b)
      (Track forward (if positive then chordFinish else chordStart)) (upperBrane edge hR s).support
      (Track forward (if positive then chordFinish else chordStart))
      (upperBrane edge hR s).support := by
  have hω : (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)).IsSymplectic :=
    SmoothTwoForm.IsSymplectic.prod GraphTrace.cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic (RemainingDart edge))
  have hH := retainedData_hamiltonian_zero hQ W s p b
  have hEnd := physicalEnd_of_hQ hQ
  have : (Lout).model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  have : IsManifold (Lout).model ∞ (Lout).carrier := lowerBrane_isManifold G φ edge _ _
  have : (Lin).model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  have : IsManifold (Lin).model ∞ (Lin).carrier := lowerBrane_isManifold G φ edge _ _
  have : (upperBrane edge hR s).model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  have : IsManifold (upperBrane edge hR s).model ∞ (upperBrane edge hR s).carrier :=
    upperBrane_isManifold edge hR s
  let ι := cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)
  have hι := ι.toContMDiffMap.contMDiff
  have hιe := ι.isSmoothEmbedding_toFun.isEmbedding
  have regOut := cylindricalEdgeOutgoing_endpointRegime G φ edge hRef Up hUp hR WB a hEnd
    (retainedData hQ W p s b) hH s
  have regIn := cylindricalEdgeIncoming_endpointRegime G φ edge hRef Up hUp hR WB a hEnd
    (retainedData hQ W p s b) hH s he
  have cOut := cylindricalLowerBrane_support_isClosed G φ edge (Physical (∅, false))
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
  have cIn := cylindricalLowerBrane_support_isClosed G φ edge (Physical (∅, false))
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))
  have cUp := cylindricalUpperBrane_support_isClosed edge hR s
  have hneg := K.lower_negative_collar
  have hpos := K.lower_positive_collar
  intro positive
  cases forward with
  | true =>
    cases positive with
    | false =>
      exact limitLevelsComplete_autonomous hω hι hιe regOut cOut cUp
        (hneg chordStart (Or.inl rfl)).symm rfl
    | true =>
      exact limitLevelsComplete_autonomous hω hι hιe regIn cIn cUp
        (hpos chordFinish (Or.inl rfl)).symm rfl
  | false =>
    cases positive with
    | false =>
      exact limitLevelsComplete_autonomous hω hι hιe regIn cIn cUp
        (hneg chordStart (Or.inl rfl)).symm rfl
    | true =>
      exact limitLevelsComplete_autonomous hω hι hιe regOut cOut cUp
        (hpos chordFinish (Or.inl rfl)).symm rfl

end Moving

/-! ## Every required selected problem -/

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : Λ)

/-- **The recorded statement for one required selected continuation problem**: at every member of its
stored family, every bounded-energy sequence between complete chords and every witness of its ordered-levels
output carry a matched chain of completed levels (`CompactLevelsMatch`, `CylindricalLevelsMatch`). -/
def PaperLevelsMatch (problem : PaperContinuation hQ W ordinaryAxes F aL) : Prop :=
  match problem with
  | .ordinary _ _ s Kf => ∀ b, CompactLevelsMatch Kf b G.vertexConstraint (edgeStage s)
  | .compactPhysical i Kf => ∀ b, CompactLevelsMatch Kf b G.vertexConstraint (Y i).support
  | .compactFinal i Kf => ∀ b, CompactLevelsMatch Kf b
      (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
  | .ordinaryToIncoming _ s Kf => ∀ b, CompactLevelsMatch Kf b G.vertexConstraint
      (Y (s, false)).support
  | .incomingToOrdinary _ s Kf => ∀ b, CompactLevelsMatch Kf b G.vertexConstraint
      (Y (s, false)).support
  | .selectedCompact _ _ i Kf => ∀ b, CompactLevelsMatch Kf b G.vertexConstraint (Y i).support
  | .ordinaryToSelectedIncoming _ s _ Kf => ∀ b, CompactLevelsMatch Kf b G.vertexConstraint
      (Y (s, false)).support
  | .selectedIncomingToOrdinary _ s _ Kf => ∀ b, CompactLevelsMatch Kf b G.vertexConstraint
      (Y (s, false)).support
  | .selectedMoving s _ p b _ Kf => ∀ c, CylindricalLevelsMatch hQ W s p b Kf c

/-- **Action `continuation-maps--level-chord-matching`.** Every required selected continuation problem
(every constructor of `PaperContinuation`, every member of its family) matches the chords of the completed
levels of every witness of its ordered-levels output. -/
theorem paperLevelsMatch (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperLevelsMatch hQ W ordinaryAxes F aL problem := by
  have hvtx := compact_removal_branes_vertex G φ
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactLevelsMatch Kf b hvtx (compact_removal_branes_ordinary_upper s)
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.ordinary Pm Pp s Kf) b)
        (ordinary_autonomous Pm s) (ordinary_autonomous Pp s)
        (chordFiniteness G φ ordinaryAxes F aL Pm s) (chordFiniteness G φ ordinaryAxes F aL Pp s)
  | compactPhysical i Kf =>
      exact fun b ↦ compactLevelsMatch Kf b hvtx (compact_removal_branes_image_upper edge hR i)
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.compactPhysical i Kf) b)
        (cylCompact_autonomous (Physical i) i (physicalEnd_of_hQ hQ i))
        (cylCompact_autonomous (Physical i) i (physicalEnd_of_hQ hQ i))
        (physical_chords_finite hQ i) (physical_chords_finite hQ i)
  | compactFinal i Kf =>
      exact fun b ↦ compactLevelsMatch Kf b (compact_removal_branes_final_vertex G φ (Physical i))
        (compact_removal_branes_image_upper edge hR i)
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.compactFinal i Kf) b)
        (final_autonomous hQ i) (final_autonomous hQ i)
        (final_chords_finite hQ i) (final_chords_finite hQ i)
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactLevelsMatch Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.ordinaryToIncoming P s Kf) b)
        (ordinary_autonomous_incoming P s)
        (cylCompact_autonomous (Physical (s, false)) (s, false) (physicalEnd_of_hQ hQ (s, false)))
        (ordinary_chords_finite_incoming P s) (physical_chords_finite hQ (s, false))
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactLevelsMatch Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.incomingToOrdinary P s Kf) b)
        (cylCompact_autonomous (Physical (s, false)) (s, false) (physicalEnd_of_hQ hQ (s, false)))
        (ordinary_autonomous_incoming P s)
        (physical_chords_finite hQ (s, false)) (ordinary_chords_finite_incoming P s)
  | selectedCompact pminus pplus i Kf =>
      exact fun b ↦ compactLevelsMatch Kf b hvtx (compact_removal_branes_image_upper edge hR i)
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.selectedCompact pminus pplus i Kf) b)
        (cylCompact_autonomous (Q.data pminus i) i (hQ pminus i).2.2.2.2.2.1)
        (cylCompact_autonomous (Q.data pplus i) i (hQ pplus i).2.2.2.2.2.1)
        (selected_chords_finite hQ pminus i) (selected_chords_finite hQ pplus i)
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactLevelsMatch Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.ordinaryToSelectedIncoming P s p Kf) b)
        (ordinary_autonomous_incoming P s)
        (cylCompact_autonomous (Q.data p (s, false)) (s, false) (hQ p (s, false)).2.2.2.2.2.1)
        (ordinary_chords_finite_incoming P s) (selected_chords_finite hQ p (s, false))
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactLevelsMatch Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.selectedIncomingToOrdinary P s p Kf) b)
        (cylCompact_autonomous (Q.data p (s, false)) (s, false) (hQ p (s, false)).2.2.2.2.2.1)
        (ordinary_autonomous_incoming P s)
        (selected_chords_finite hQ p (s, false)) (ordinary_chords_finite_incoming P s)
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ cylindricalLevelsMatch hQ W s p b Kf c he
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.selectedMoving s he p b forward Kf) c)
        (selectedMoving_autonomous hQ W s he p b forward Kf)

end JainFirst.Unconditional.ContinuationChordMatching
