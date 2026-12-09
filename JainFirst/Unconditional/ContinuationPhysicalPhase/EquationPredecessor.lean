module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract
public import JainFirst.Unconditional.ContinuationEquationContinuity.Retained
public import JainFirst.Unconditional.ContinuationBreakingTraces.Paper

/-!
# Actual equation-continuity predecessor to the complete paper phase contract

This adapter was first prepared against continuation-equation PR134
commit 05da16d29d15be9f2c6eaf62e405aadd1fa69b3c. The current immutable
integration inventory pins its exact predecessor and source composition;
full compilation and final contract acceptance remain pending. The
adapter is separate from the ordinary primary phase contribution.

The stronger native C1 predicate retains background and offset continuity.
The adapter projects its native C0 witness from the same existing local
existential, without asserting equality to an earlier selected family. It keeps
the same gauge, radius, neighborhood and region clause. It transfers
the existing whole-fibre readout laws and then applies the complete
phase construction to the same explicitly retained original family.
No frame, gauge, weight or endpoint family is reselected.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section NativeProjection

variable {Q E H M Amb F : Type} [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : Q → C(Square, M)}

/-- Project the actual native C1 witness while keeping its exact
source gauge, positive radius, neighborhood and native-map clauses. -/
theorem hasLocalGaugeNativeC1_to_nativeC0
    (W : ∀ q : Q,
      FramedSectionAt K δ lower upper lowerBrane upperBrane input output A (centre q))
    {a : Q}
    (G : ContinuousWeightedSourceGaugeFamily (fun q ↦ (W q).planes) a)
    (hδ : 0 ≤ δ) (h : HasLocalGaugeNativeC1 W G hδ) :
    HasLocalGaugeNativeC0 (fun q ↦ (W q).tube) G hδ := by
  obtain ⟨ρ, hρ, N, hN, hbase, hregion, _hSmooth, _hC1, hnative⟩ := h.2.2
  refine ⟨ρ, hρ, N, hN, hbase, hregion, ?_⟩
  simpa only [ContinuationEquationContinuity.gaugeNativeMap] using hnative

end NativeProjection

section Compact

variable {D : Type} [Fintype D]
attribute [local instance] assemblyJetProper

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The actual retained compact continuity predicate supplies
the phase predecessor for the same retained value. Its native gauge
is kept before the C1-to-C0 projection at the original weight. -/
theorem retainedCompactIsContinuous_phasePredecessor
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (h : RetainedCompactIsContinuous T) :
    RetainedCompactPhasePredecessor T hδ := by
  constructor
  · intro input x y w u
    let S := T.negative input x y w u
    obtain ⟨hNatural, hGauge⟩ := h.1 input x y w u
    obtain ⟨base, hbase, hread⟩ := hNatural
    refine ⟨clockIndependentDisplacementReadout_of_base base hbase hread, ?_⟩
    intro a
    obtain ⟨G, hG⟩ := hGauge a
    exact ⟨G, hasLocalGaugeNativeC1_to_nativeC0
      (fun R : Ici S.start ↦ S.frames R R.property) G hδ (hG hδ)⟩
  · intro output x y w u
    let S := T.positive output x y w u
    obtain ⟨hNatural, hGauge⟩ := h.2 output x y w u
    obtain ⟨base, hbase, hread⟩ := hNatural
    refine ⟨clockIndependentDisplacementReadout_of_base base hbase hread, ?_⟩
    intro a
    obtain ⟨G, hG⟩ := hGauge a
    exact ⟨G, hasLocalGaugeNativeC1_to_nativeC0
      (fun R : Ici S.start ↦ S.frames R R.property) G hδ (hG hδ)⟩

end Compact

section Moving

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
attribute [local instance]
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyBaseNormedGroup
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyBaseNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyFeatureNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyFeatureDerivativeNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetProper
  movingFramesTraceAtlas movingFramesTraceManifold
variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW}
  {forward : Bool}

variable {form : SmoothTwoForm (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The actual retained moving continuity predicate supplies
the phase predecessor for the same retained value. Its native gauge
is kept before the C1-to-C0 projection at the original weight. -/
theorem retainedMovingIsContinuous_phasePredecessor
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (h : RetainedMovingIsContinuous T) :
    RetainedMovingPhasePredecessor T hδ := by
  constructor
  · intro input x y w u
    let S := T.negative input x y w u
    obtain ⟨hNatural, hGauge⟩ := h.1 input x y w u
    refine ⟨hNatural, ?_⟩
    intro a
    obtain ⟨G, hG⟩ := hGauge a
    exact ⟨G, hasLocalGaugeNativeC1_to_nativeC0
      (fun R : Ici S.start ↦ S.frames R R.property) G hδ (hG hδ)⟩
  · intro output x y w u
    let S := T.positive output x y w u
    obtain ⟨hNatural, hGauge⟩ := h.2 output x y w u
    refine ⟨hNatural, ?_⟩
    intro a
    obtain ⟨G, hG⟩ := hGauge a
    exact ⟨G, hasLocalGaugeNativeC1_to_nativeC0
      (fun R : Ici S.start ↦ S.frames R R.property) G hδ (hG hδ)⟩

end Moving

section Paper

open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "Λ" => JainFirst.Analysis.HilbertParameters

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold


/-- The actual nine-case retained continuity certificate yields the
complete phase predecessor on that same original retained value.
The branch proof transfers certificates pointwise and does not
construct or replace the retained value. -/
theorem paperRetainedIsContinuous_phasePredecessor
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (h : PaperRetainedIsContinuous hQ W ordinaryAxes F aL δ problem T) :
    PaperPhasePredecessor hQ W ordinaryAxes F aL δ hδ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ retainedCompactIsContinuous_phasePredecessor (T b) hδ (h b)
  | compactPhysical i Kf =>
      exact fun b ↦ retainedCompactIsContinuous_phasePredecessor (T b) hδ (h b)
  | compactFinal i Kf =>
      exact fun b ↦ retainedCompactIsContinuous_phasePredecessor (T b) hδ (h b)
  | ordinaryToIncoming Pord s Kf =>
      exact fun b ↦ retainedCompactIsContinuous_phasePredecessor (T b) hδ (h b)
  | incomingToOrdinary Pord s Kf =>
      exact fun b ↦ retainedCompactIsContinuous_phasePredecessor (T b) hδ (h b)
  | selectedCompact pminus pplus i Kf =>
      exact fun b ↦ retainedCompactIsContinuous_phasePredecessor (T b) hδ (h b)
  | ordinaryToSelectedIncoming Pord s p Kf =>
      exact fun b ↦ retainedCompactIsContinuous_phasePredecessor (T b) hδ (h b)
  | selectedIncomingToOrdinary Pord s p Kf =>
      exact fun b ↦ retainedCompactIsContinuous_phasePredecessor (T b) hδ (h b)
  | selectedMoving s he p bCyl forward Kf =>
      exact fun b ↦ retainedMovingIsContinuous_phasePredecessor (T b) hδ (h b)

/-- Complete physical phase slices on the exact original retained
family already certified by the equation-continuity predecessor.
All nine paper cases use that same family at the same original weight. -/
def equationRetainedPaperPhaseContract
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperPhaseContract hQ W ordinaryAxes F aL δ hδ problem
      (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem) := by
  let T := continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem
  have hT : PaperRetainedIsContinuous hQ W ordinaryAxes F aL δ problem T :=
    continuousRetainedPaperFrames_continuous hQ W ordinaryAxes F aL hδ problem
  exact paperPhaseContract hQ W ordinaryAxes F aL δ hδ problem T
    (paperRetainedIsContinuous_phasePredecessor hQ W ordinaryAxes F aL δ hδ problem T hT)

/-- The actual published predecessor supplies the complete phase-slice
output on its certified retained original paper family, without any
additional phase or feature-continuity hypothesis. -/
theorem nonempty_equationRetainedPaperPhaseContract
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    Nonempty (PaperPhaseContract hQ W ordinaryAxes F aL δ hδ problem
      (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem)) :=
  ⟨equationRetainedPaperPhaseContract hQ W ordinaryAxes F aL hδ problem⟩

section BoundaryAttachment

open JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

/-- Boundary-trace data for the exact continuous retained paper family used
by `equationRetainedPaperPhaseContract`. The original arbitrary-family trace
theorems supply all nine branches; only their trace data are selected.
No new frame, weight, brane, endpoint or tube radius is introduced.

This is the literal missing input to
`ContinuationNearbyCoordinates.paperNearbyCoordinates_of_retained` on this
same family; the nearby-coordinate module is not needed to construct it. -/
def equationRetainedPaperBoundaryTraces
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperBoundaryTraces hQ W ordinaryAxes F aL δ problem
      (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem) := by
  let T := continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem
  change RetainedPaperBoundaryTraces hQ W ordinaryAxes F aL δ problem T
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces
        (compactBoundaryTracesOf_of_end (stageNondegenerateEnd G φ Pm s rfl) (T b))
  | compactPhysical i Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces
        (compactBoundaryTracesOf_of_end
          (cylNondegenerateEnd G φ hR edge _ i (paperEnd hQ i)) (T b))
  | compactFinal i Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces
        (compactBoundaryTracesOf_of_end
          (finalNondegenerateEnd G φ hR edge _ i (paperEnd hQ i)) (T b))
  | ordinaryToIncoming Pord s Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces
        (compactBoundaryTracesOf_of_end
          (cylNondegenerateEnd G φ hR edge _ (s, false) (paperEnd hQ (s, false))) (T b))
  | incomingToOrdinary Pord s Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces
        (compactBoundaryTracesOf_of_end
          (cylNondegenerateEnd G φ hR edge _ (s, false) (paperEnd hQ (s, false))) (T b))
  | selectedCompact pminus pplus i Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces
        (compactBoundaryTracesOf_of_end
          (cylNondegenerateEnd G φ hR edge _ i (hQ pminus i).2.2.2.2.2.1) (T b))
  | ordinaryToSelectedIncoming Pord s p Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces
        (compactBoundaryTracesOf_of_end
          (cylNondegenerateEnd G φ hR edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1) (T b))
  | selectedIncomingToOrdinary Pord s p Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces
        (compactBoundaryTracesOf_of_end
          (cylNondegenerateEnd G φ hR edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1) (T b))
  | selectedMoving s he p bCyl forward Kf =>
      let P₀ := originalHeightData hRef Up hUp a (∅, false)
      let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
        contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
      have hclosed₀ : IsClosed (range (lowerEmbedding G φ edge P₀ σ₀)) := by
        have h := JainFirst.Unconditional.ContinuationChordEnds.cylindricalLowerBrane_support_isClosed
          G φ edge P₀ σ₀
        rwa [lowerBrane_support, ← lowerEmbedding_range] at h
      have hclosed₁ : IsClosed (range (upperEmbedding edge hR s)) :=
        JainFirst.Unconditional.ContinuationChordEnds.cylindricalUpperBrane_support_isClosed edge hR s
      exact fun c ↦ retainedMovingBoundaryTraces
        (movingBoundaryTracesOf_of_embeddings (lowerEmbedding G φ edge P₀ σ₀)
          (upperEmbedding edge hR s) hclosed₀ hclosed₁ (T c))

end BoundaryAttachment

end Paper

end JainFirst.Unconditional.ContinuationPhysicalPhase
