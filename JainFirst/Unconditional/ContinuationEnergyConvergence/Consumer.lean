module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.Paper
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Consumer
public import JainFirst.Unconditional.ContinuationFiniteEnergy.Paper

/-!
# Same-state energy convergence from the original physical equation

The original regional-zero clauses construct smooth recovery. The original
finite-energy theorem then constructs integrability of the same map. Thus
only the original physical equation is an additional recovery input.

The existential outputs below are proofs about the exact supplied tube map.
They choose no correction, native map, endpoint, phase, weight, threshold or
frame. Every native recovery built from any other proofs about that same map
has definitionally the same map and energy. All nine original paper problems
use the arbitrary supplied retained family, never a replacement default.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationFiniteEnergy
  JainFirst.Unconditional.ContinuationJets
  JainFirst.Unconditional.ContinuationSmoothRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

section Families

variable {X H M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ X] [ProperSpace X]
  {Amb F V : Type}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- The full negative original-state limit, with smooth recovery and
finite energy constructed as proof witnesses from the original zero. -/
def NegativeFamilyEnergyConvergenceFromEquation
    {input : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u) : Prop :=
  ∀ (N : ℝ) (hN : T.start ≤ N) (rate constant : ℝ), 0 < rate →
    ∀ (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4),
    (∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region) →
    (∀ R hR, (T.frames R (hN.trans hR)).sectionMap (state R hR) = 0) →
    (∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R))) →
    ∀ (equation : ∀ R hR, ∀ z ∈ openStrip,
      mfderiv 𝓘(ℝ, Point) I
        (stripMap ((T.frames R (hN.trans hR)).tube.map (state R hR))) z (1, 0) +
        K.complexStructure.tangentEndomorphism
          (z, stripMap ((T.frames R (hN.trans hR)).tube.map (state R hR)) z)
          (continuationTimeDerivative K ((T.frames R (hN.trans hR)).tube.map (state R hR)) z) = 0),
    ∃ (recovery : ∀ R hR, RecoveredMap (I := I) lower upper input y.val
      ((T.frames R (hN.trans hR)).tube.map (state R hR)))
    (energy : ∀ R hR, IntegrableOn
      (continuationDensity K ((T.frames R (hN.trans hR)).tube.map (state R hR))) openStrip),
    Tendsto (fun R : Ici N ↦
      (nativeRecovery (recovery R.1 R.2) (equation R.1 R.2) (energy R.1 R.2)).energy)
      (comap (fun R : Ici N ↦ (R : ℝ)) atTop) (𝓝 (w.energy + u.toContinuation.energy))

/-- The full positive original-state limit, with the same original phase
and every real neck above the supplied original threshold. -/
def PositiveFamilyEnergyConvergenceFromEquation
    {output : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u) : Prop :=
  ∀ (N : ℝ) (hN : T.start ≤ N) (rate constant : ℝ), 0 < rate →
    ∀ (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4),
    (∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region) →
    (∀ R hR, (T.frames R (hN.trans hR)).sectionMap (state R hR) = 0) →
    (∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R))) →
    ∀ (equation : ∀ R hR, ∀ z ∈ openStrip,
      mfderiv 𝓘(ℝ, Point) I
        (stripMap ((T.frames R (hN.trans hR)).tube.map (state R hR))) z (1, 0) +
        K.complexStructure.tangentEndomorphism
          (z, stripMap ((T.frames R (hN.trans hR)).tube.map (state R hR)) z)
          (continuationTimeDerivative K ((T.frames R (hN.trans hR)).tube.map (state R hR)) z) = 0),
    ∃ (recovery : ∀ R hR, RecoveredMap (I := I) lower upper y.val output
      ((T.frames R (hN.trans hR)).tube.map (state R hR)))
    (energy : ∀ R hR, IntegrableOn
      (continuationDensity K ((T.frames R (hN.trans hR)).tube.map (state R hR))) openStrip),
    Tendsto (fun R : Ici N ↦
      (nativeRecovery (recovery R.1 R.2) (equation R.1 R.2) (energy R.1 R.2)).energy)
      (comap (fun R : Ici N ↦ (R : ℝ)) atTop) (𝓝 (w.energy + u.toContinuation.energy))

/-- Construct both recovery proof witnesses for the exact original negative
states, using universal smooth recovery and finite energy on the same frames. -/
theorem negativeFamilyEnergyConvergence_from_equation
    {input : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hLimit : NegativeFamilyEnergyConvergence T)
    (hRecovery : FamilySmoothRecovery T.toBreakingFrameFamily)
    (hFinite : ∀ (R : ℝ) (hR : T.start ≤ R)
      (b : StripW1p δ (T.frames R hR).planes 4),
      b ∈ (T.frames R hR).tube.region →
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap ((T.frames R hR).tube.map b)) JainFirst.Floer.closedStrip →
      (∀ z ∈ openStrip,
        mfderiv 𝓘(ℝ, Point) I (stripMap ((T.frames R hR).tube.map b)) z (1, 0) +
          K.complexStructure.tangentEndomorphism
            (z, stripMap ((T.frames R hR).tube.map b) z)
            (continuationTimeDerivative K ((T.frames R hR).tube.map b) z) = 0) →
      IntegrableOn (continuationDensity K ((T.frames R hR).tube.map b)) openStrip) :
    NegativeFamilyEnergyConvergenceFromEquation T := by
  intro N hN rate constant hRate state regional zero bound equation
  let recovery : ∀ R hR, RecoveredMap (I := I) lower upper input y.val
      ((T.frames R (hN.trans hR)).tube.map (state R hR)) :=
    FamilySmoothRecovery.recover_coherent_states T.toBreakingFrameFamily
      hRecovery N hN state regional zero
  let energy : ∀ R hR,
      IntegrableOn (continuationDensity K ((T.frames R (hN.trans hR)).tube.map (state R hR))) openStrip :=
    fun R hR ↦ hFinite R (hN.trans hR) (state R hR) (regional R hR)
      (recovery R hR).smooth (equation R hR)
  exact ⟨recovery, energy,
    hLimit N hN rate constant hRate state regional zero bound recovery equation energy⟩

/-- Construct both recovery proof witnesses for the exact original positive
states, using universal smooth recovery and finite energy on the same frames. -/
theorem positiveFamilyEnergyConvergence_from_equation
    {output : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hLimit : PositiveFamilyEnergyConvergence T)
    (hRecovery : FamilySmoothRecovery T.toBreakingFrameFamily)
    (hFinite : ∀ (R : ℝ) (hR : T.start ≤ R)
      (b : StripW1p δ (T.frames R hR).planes 4),
      b ∈ (T.frames R hR).tube.region →
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap ((T.frames R hR).tube.map b)) JainFirst.Floer.closedStrip →
      (∀ z ∈ openStrip,
        mfderiv 𝓘(ℝ, Point) I (stripMap ((T.frames R hR).tube.map b)) z (1, 0) +
          K.complexStructure.tangentEndomorphism
            (z, stripMap ((T.frames R hR).tube.map b) z)
            (continuationTimeDerivative K ((T.frames R hR).tube.map b) z) = 0) →
      IntegrableOn (continuationDensity K ((T.frames R hR).tube.map b)) openStrip) :
    PositiveFamilyEnergyConvergenceFromEquation T := by
  intro N hN rate constant hRate state regional zero bound equation
  let recovery : ∀ R hR, RecoveredMap (I := I) lower upper y.val output
      ((T.frames R (hN.trans hR)).tube.map (state R hR)) :=
    FamilySmoothRecovery.recover_coherent_states T.toBreakingFrameFamily
      hRecovery N hN state regional zero
  let energy : ∀ R hR,
      IntegrableOn (continuationDensity K ((T.frames R (hN.trans hR)).tube.map (state R hR))) openStrip :=
    fun R hR ↦ hFinite R (hN.trans hR) (state R hR) (regional R hR)
      (recovery R hR).smooth (equation R hR)
  exact ⟨recovery, energy,
    hLimit N hN rate constant hRate state regional zero bound recovery equation energy⟩

end Families

attribute [local instance] paperCompactJetProper paperMovingBaseNormedGroup
  paperMovingBaseNormedSpace paperMovingFeatureNormedSpace
  paperMovingFeatureDerivativeNormedSpace paperMovingJetNormedSpace paperMovingJetProper

section Compact

variable {D : Type} [Fintype D]

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Amb)

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Both signs of every original compact breaking, with only the
same-map physical equation remaining as a recovery input. -/
def CompactEnergyConvergenceFromEquation
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u,
    NegativeFamilyEnergyConvergenceFromEquation (T.negative input x y w u).toNegativeBreakingFrames) ∧
  (∀ output x y w u,
    PositiveFamilyEnergyConvergenceFromEquation (T.positive output x y w u).toPositiveBreakingFrames)

/-- The two original universal recovery theorems discharge the recovery
and energy premises for every member of the supplied compact frame family. -/
theorem compactEnergyConvergence_from_equation
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (hLimit : CompactEnergyConvergence T)
    (hRecovery : CompactSmoothRecovery T)
    (hFinite : CompactFiniteEnergy T) :
    CompactEnergyConvergenceFromEquation T := by
  exact ⟨fun input x y w u ↦ negativeFamilyEnergyConvergence_from_equation
      (T.negative input x y w u).toNegativeBreakingFrames
      (hLimit.1 input x y w u) (hRecovery.1 input x y w u) (hFinite.1 input x y w u),
    fun output x y w u ↦ positiveFamilyEnergyConvergence_from_equation
      (T.positive output x y w u).toPositiveBreakingFrames
      (hLimit.2 output x y w u) (hRecovery.2 output x y w u) (hFinite.2 output x y w u)⟩

end Compact

section Moving

variable {D : Type} [Fintype D]

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => (Point × (ℝ × Base))

variable {rW : ℝ} {hrW : 0 < rW}
  {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Both signs and both moving directions, retaining the supplied
frame family and the original physical boundary tracks. -/
def MovingEnergyConvergenceFromEquation
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane
      δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u,
    NegativeFamilyEnergyConvergenceFromEquation (T.negative input x y w u).toNegativeBreakingFrames) ∧
  (∀ output x y w u,
    PositiveFamilyEnergyConvergenceFromEquation (T.positive output x y w u).toPositiveBreakingFrames)

/-- The same original moving recovery and finite-energy theorems supply
the proof witnesses without selecting any frame, state, map or boundary track. -/
theorem movingEnergyConvergence_from_equation
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane
      δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (hLimit : MovingEnergyConvergence T)
    (hRecovery : MovingSmoothRecovery T)
    (hFinite : MovingFiniteEnergy T) :
    MovingEnergyConvergenceFromEquation T := by
  exact ⟨fun input x y w u ↦ negativeFamilyEnergyConvergence_from_equation
      (T.negative input x y w u).toNegativeBreakingFrames
      (hLimit.1 input x y w u) (hRecovery.1 input x y w u) (hFinite.1 input x y w u),
    fun output x y w u ↦ positiveFamilyEnergyConvergence_from_equation
      (T.positive output x y w u).toPositiveBreakingFrames
      (hLimit.2 output x y w u) (hRecovery.2 output x y w u) (hFinite.2 output x y w u)⟩

end Moving

section Paper

open JainFirst.Floer.V4
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationChordEnds

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => HilbertParameters

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- The original all-nine family energy conclusion with recovery and
finite-energy proofs derived for each supplied original state. -/
def PaperEnergyConvergenceFromEquation (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergenceFromEquation (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactEnergyConvergenceFromEquation (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactEnergyConvergenceFromEquation (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergenceFromEquation (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergenceFromEquation (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergenceFromEquation (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergenceFromEquation (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergenceFromEquation (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ c, MovingEnergyConvergenceFromEquation (T c)

/-- Apply the established energy limit to the same original regional zeros.
Smooth recovery and finite energy are constructed internally. The physical
equation is the sole remaining physical-recovery supplier; it is openly
quantified in the contract, for the unchanged original maps. -/
theorem paperEnergyConvergence_from_equation (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperEnergyConvergenceFromEquation hQ W ordinaryAxes F aL δ problem T := by
  have hLimit := paperEnergyConvergence hQ W ordinaryAxes F aL hWeight problem T
  have hRecovery := ContinuationSmoothRecovery.paperSmoothRecovery
    hQ W ordinaryAxes F aL hWeight problem T
  have hFinite := ContinuationFiniteEnergy.paperFiniteEnergy
    hQ W ordinaryAxes F aL hWeight problem T
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactEnergyConvergence_from_equation
        (T b) (hLimit b) (hRecovery b) (hFinite b)
  | compactPhysical i Kf =>
      exact fun b ↦ compactEnergyConvergence_from_equation
        (T b) (hLimit b) (hRecovery b) (hFinite b)
  | compactFinal i Kf =>
      exact fun b ↦ compactEnergyConvergence_from_equation
        (T b) (hLimit b) (hRecovery b) (hFinite b)
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactEnergyConvergence_from_equation
        (T b) (hLimit b) (hRecovery b) (hFinite b)
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactEnergyConvergence_from_equation
        (T b) (hLimit b) (hRecovery b) (hFinite b)
  | selectedCompact pm pp i Kf =>
      exact fun b ↦ compactEnergyConvergence_from_equation
        (T b) (hLimit b) (hRecovery b) (hFinite b)
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactEnergyConvergence_from_equation
        (T b) (hLimit b) (hRecovery b) (hFinite b)
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactEnergyConvergence_from_equation
        (T b) (hLimit b) (hRecovery b) (hFinite b)
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ movingEnergyConvergence_from_equation
        (T c) (hLimit c) (hRecovery c) (hFinite c)

end Paper

end JainFirst.Unconditional.ContinuationEnergyConvergence
