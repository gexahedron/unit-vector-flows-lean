module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Branes
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly

/-!
# The admissible retained families of every required continuation problem

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`).

The recorded statement `PaperBreakingFrames` (Interfaces.lean) is about the generic families
`NegativeBreakingFrames` / `PositiveBreakingFrames`. Its STRENGTHENED form keeps, as fields, the data
that produced the frames of every retained family:

* `MovingBreakingFramesOf`: every breaking of one edge-first continuation datum has an admissible
  family of the moving class (`NegativeMovingFrames` / `PositiveMovingFrames`, MovingAssembly.lean);
  the compact analogue is `CompactBreakingFramesOf` (Branes.lean);
* `PaperAdmissibleFrames … δ problem`: branch by branch EXACTLY the data, tracks, branes, end data and
  coordinates of `PaperBreakingFrames`, with `CompactBreakingFramesOf` on the eight compact
  constructors and `MovingBreakingFramesOf` on `selectedMoving`;
* `PaperAdmissibleFrames.toFrames`: it implies the recorded statement (a check that type-checks only
  because every branch has literally the terms of `PaperBreakingFrames`).

The families are TYPES of admissible retained families (per-`R` choice of the sections; no continuity
in `R`; `continuation-maps--breaking-equation-continuity` may re-select a neck-continuous member).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)

/-! ## Every breaking of one edge-first datum -/

section Moving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => (Point × (ℝ × CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))
local notation "Jet" => ((Point × (ℝ × CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3)))) × (Point →L[ℝ] (Point × (ℝ × CobordismFixedBoundaryFeatures
    ((ℂ × (R² × R²)) × (D → R²)) ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))))

local instance admissibleBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance admissibleBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance admissibleFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance admissibleFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance admissibleJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
/-- The moving jet space is proper (finite-dimensional). -/
local instance admissibleJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {rW : ℝ} {hrW : 0 < rW}

/-- **Every breaking of one edge-first continuation datum has an admissible retained family of the
moving class**: for every negative matched pair a `NegativeMovingFrames`, for every positive one a
`PositiveMovingFrames`, about the preglues in the coordinates `Cm`, `Cp` (the strengthened form of
`BreakingFramesOf`, with the fixed transports, spliced fields, O3 identities and the frame
identification as fields). -/
def MovingBreakingFramesOf (W : NativeCylindricalTestWindow hrW) (forward : Bool)
    {form : SmoothTwoForm IM Target}
    (K : ContinuationData form) (lower upper : ChordInterval → Set Target)
    (lowerBrane upperBrane : ChordInterval → BraneData IM Target)
    (δ : ℝ) (Pm Pp : StripData form) (L₀m L₁m L₀p L₁p : Set Target)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp) : Prop :=
  (∀ (input : C(ChordInterval, Target)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    Nonempty (NegativeMovingFrames W forward lowerBrane upperBrane δ (Cm x) w u)) ∧
  (∀ (output : C(ChordInterval, Target)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    Nonempty (PositiveMovingFrames W forward lowerBrane upperBrane δ (Cp x) w u))

/-- The moving-class families forget to the recorded statement `BreakingFramesOf`, read by the full
edge-first inclusion. -/
theorem MovingBreakingFramesOf.toFramesOf {W : NativeCylindricalTestWindow hrW} {forward : Bool}
    {form : SmoothTwoForm IM Target}
    {K : ContinuationData form} {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData IM Target}
    {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set Target}
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
    {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}
    (h : MovingBreakingFramesOf W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p
      L₁p Cm Cp) :
    BreakingFramesOf (cobordismFixedBoundary_fullAmbientInclusion D) Feature K lower upper
      lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp :=
  ⟨fun input x y w u ↦ (h.1 input x y w u).map fun T ↦ T.toNegativeBreakingFrames,
    fun output x y w u ↦ (h.2 output x y w u).map fun T ↦ T.toPositiveBreakingFrames⟩

end Moving

/-! ## Every required selected continuation problem -/

section Paper

open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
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

local notation "D" => Dart E
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "CFibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "CAmb" => (D → Vec3)
local notation "CFeature" => (ℝ × CobordismFixedBoundaryFeatures CFibre CAmb)
local notation "CJet" => (CFeature × (Point →L[ℝ] CFeature))
local notation "CIncl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "RD" => RemainingDart edge
local notation "MFibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (RD → EuclideanSpace ℝ (Fin 2)))
local notation "MAmb" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "MFeatureBase" => CobordismFixedBoundaryFeatures MFibre MAmb
local notation "MFeature" => (Point × (ℝ × MFeatureBase))
local notation "MJet" => (MFeature × (Point →L[ℝ] MFeature))
local notation "MIncl" => cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)

-- the instances of the statement (Interfaces.lean), reused so that the types agree syntactically
attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- **The strengthened statement for one required selected continuation problem**, at the weight `δ`
(an index; consumers instantiate it at the original retained weight): branch by branch EXACTLY the
datum, tracks, branes, end data and coordinates of `PaperBreakingFrames`, with the admissible
families of the compact class (`CompactBreakingFramesOf`, eight constructors) or of the moving class
(`MovingBreakingFramesOf`, `selectedMoving`), whose fields keep the readout, the features, the true
first-jet background, the retained ambient frame and the data producing it (fixed transports, spliced
fields, bounds, alignments, O3 identities) and `core_of_native`. -/
def PaperAdmissibleFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) : Prop :=
  match problem with
  | .ordinary Pm Pp s Kf => ∀ b,
      CompactBreakingFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ edgeStage s) (fun _ ↦ B₀) (fun _ ↦ nativeStageBrane s) δ (Pm.data s) (Pp.data s)
        G.vertexConstraint (edgeStage s) G.vertexConstraint (edgeStage s)
        (stageCoordinates G φ Pm s) (stageCoordinates G φ Pp s)
  | .compactPhysical i Kf => ∀ b,
      CompactBreakingFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y i).support) (fun _ ↦ B₀) (fun _ ↦ Y i) δ (Physical i) (Physical i)
        G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support
        (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
        (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
  | .compactFinal i Kf => ∀ b,
      CompactBreakingFramesOf (Kf.family.data b)
        (fun _ ↦ chordFinalLower (Physical i) G.vertexConstraint) (fun _ ↦ (Y i).support)
        (fun _ ↦ ContinuationWeight.chordFinalLowerBrane (Physical i) B₀) (fun _ ↦ Y i) δ
        (originalFinalData hRef Up hUp a i) (originalFinalData hRef Up hUp a i)
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
        (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
        (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
  | .ordinaryToIncoming Pord s Kf => ∀ b,
      CompactBreakingFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Pord.data s) (Physical (s, false))
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
        (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))
  | .incomingToOrdinary Pord s Kf => ∀ b,
      CompactBreakingFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Physical (s, false)) (Pord.data s)
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
  | .selectedCompact pminus pplus i Kf => ∀ b,
      CompactBreakingFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y i).support) (fun _ ↦ B₀) (fun _ ↦ Y i) δ (Q.data pminus i) (Q.data pplus i)
        G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support
        (cylCompactCoordinates G φ hR small edge _ i (hQ pminus i).2.2.2.2.2.1)
        (cylCompactCoordinates G φ hR small edge _ i (hQ pplus i).2.2.2.2.2.1)
  | .ordinaryToSelectedIncoming Pord s p Kf => ∀ b,
      CompactBreakingFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Pord.data s) (Q.data p (s, false))
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
        (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
  | .selectedIncomingToOrdinary Pord s p Kf => ∀ b,
      CompactBreakingFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Q.data p (s, false)) (Pord.data s)
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
  | .selectedMoving s he p bCyl forward Kf => ∀ c,
      MovingBreakingFramesOf WB forward (Kf.family.data c)
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
        (fun _ ↦ (upperBrane edge hR s).support)
        (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a) hRef Up hUp WB forward)
        (regularityMovingUpperBrane (edge := edge) WB s forward) δ
        (retainedData hQ W p s bCyl) (retainedData hQ W p s bCyl)
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
          chordStart) (upperBrane edge hR s).support
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
          chordFinish) (upperBrane edge hR s).support
        (movingCollarCoordinates G φ edge hR hRef Up hUp WB a (paperEnd hQ) _
          (retainedData_hamiltonian_zero hQ W s p bCyl) s he forward chordStart (!forward)
          (track_start_eq G φ edge hR hRef Up hUp WB a forward Kf.lower_negative_collar))
        (movingCollarCoordinates G φ edge hR hRef Up hUp WB a (paperEnd hQ) _
          (retainedData_hamiltonian_zero hQ W s p bCyl) s he forward chordFinish forward
          (track_finish_eq G φ edge hR hRef Up hUp WB a forward Kf.lower_positive_collar))

/-- **The strengthened statement implies the recorded one**, for the same problem, in the same
coordinates (a check that type-checks only because every branch of `PaperAdmissibleFrames` has
literally the terms of `PaperBreakingFrames`). -/
theorem PaperAdmissibleFrames.toFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (h : PaperAdmissibleFrames hQ W ordinaryAxes F aL δ problem) :
    PaperBreakingFrames hQ W ordinaryAxes F aL δ problem := by
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b ↦ (h b).toFramesOf
  | compactPhysical i Kf => exact fun b ↦ (h b).toFramesOf
  | compactFinal i Kf => exact fun b ↦ (h b).toFramesOf
  | ordinaryToIncoming Pord s Kf => exact fun b ↦ (h b).toFramesOf
  | incomingToOrdinary Pord s Kf => exact fun b ↦ (h b).toFramesOf
  | selectedCompact pminus pplus i Kf => exact fun b ↦ (h b).toFramesOf
  | ordinaryToSelectedIncoming Pord s p Kf => exact fun b ↦ (h b).toFramesOf
  | selectedIncomingToOrdinary Pord s p Kf => exact fun b ↦ (h b).toFramesOf
  | selectedMoving s he p bCyl forward Kf => exact fun c ↦ (h c).toFramesOf

end Paper

end JainFirst.Unconditional.ContinuationBreakingFrames
