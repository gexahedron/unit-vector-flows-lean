module

public import JainFirst.Unconditional.ContinuationBreakingTraces.Moving
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-!
# The boundary traces of the retained frames of every required continuation problem

Blueprint action `continuation-maps--breaking-boundary-traces` (lane `continuation_breaking_traces`):
"For each retained breaking tube, after a uniform radius restriction and an eventual neck threshold,
a point in either boundary tube slice lies on the actual K boundary brane at that source position if
and only if its inverse tube coordinate belongs to the retained trace plane. … The radius is
independent of the neck. Use the same moving tracks and the same tubes; the reverse implication is
not assumed from the forward boundary condition."

* `CompactBoundaryTracesOf T` / `MovingBoundaryTracesOf T`: for the retained frames `T` of one
  continuation datum (`RetainedCompactBreakingFrames` / `RetainedMovingBreakingFrames`), every
  negative and every positive matched pair `(w, u)` has boundary traces (`BreakingBoundaryTraces`)
  of THE retained family `T.negative input x y w u` / `T.positive output x y w u`;
  `RetainedCompactBoundaryTraces T` / `RetainedMovingBoundaryTraces T` hold ONE such datum per pair,
  `retainedCompactBoundaryTraces` / `retainedMovingBoundaryTraces` select it; named theorems
  `negative_lower_iff`, `negative_upper_iff`, `positive_lower_iff`, `positive_upper_iff`.
* `PaperBoundaryTraces … problem T`: the statement for the retained data `T` of one required problem
  (all nine `PaperContinuation` constructors, by the same `match` as `RetainedPaperFrames`).
* `paperBoundaryTraces`: **the final theorem**: for every `δ ≥ 0` and every required problem,
  `PaperBoundaryTraces` holds for `retainedPaperFrames … hδ problem` (THE retained family of
  `continuation-maps--breaking-uniform-frames`). No hypothesis beyond the parameters of
  `PaperContinuation` and `0 ≤ δ` (`δ` is the index of the retained family; consumers instantiate it
  at the original retained weight).
* `RetainedPaperBoundaryTraces`, `retainedPaperBoundaryTraces`: the retained traces (one structure per
  member, side and pair), selected from `paperBoundaryTraces`.

The branes, supports and embeddings are the published ones of the frames lane (the
`NondegenerateEnd`s of ClassEnds.lean for the eight compact constructors, the moving gauge images of
`lowerEmbedding` / `upperEmbedding` with their published closedness for `selectedMoving`); the
forward implication is the frames field `lower_fibre` / `upper_fibre`; the reverse implication is
proved (Core.lean).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingTraces

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

/-! ## One compact continuation datum -/

section Compact

variable {D : Type} [Fintype D]

set_option synthInstance.maxHeartbeats 160000 in
/-- The compact jet space is proper (finite-dimensional). -/
local instance tracesCompactJetProper :
    ProperSpace ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)) ×
      (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
        (D → Vec3)))) := by
  let _ : FiniteDimensional ℝ ((D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → Vec3)) :=
    ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ
      (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)) :=
    inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ]
      (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3))) :=
    ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ
    ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)) ×
      (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
        (D → Vec3))))

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- **The boundary traces of the retained frames of one sphere-product datum**: for every negative
and every positive matched pair, the retained family has boundary traces. -/
def CompactBoundaryTracesOf (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
    Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ (input : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    Nonempty (BreakingBoundaryTraces (T.negative input x y w u).toBreakingFrameFamily)) ∧
  (∀ (output : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    Nonempty (BreakingBoundaryTraces (T.positive output x y w u).toBreakingFrameFamily))

/-- **The retained boundary traces of one sphere-product datum**: ONE `BreakingBoundaryTraces` of the
retained family of every negative and every positive matched pair. -/
structure RetainedCompactBoundaryTraces (T : RetainedCompactBreakingFrames K lower upper lowerBrane
    upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) where
  /-- The boundary traces of the retained negative family of `(w, u)`. -/
  negative : ∀ (input : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    BreakingBoundaryTraces (T.negative input x y w u).toBreakingFrameFamily
  /-- The boundary traces of the retained positive family of `(w, u)`. -/
  positive : ∀ (output : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    BreakingBoundaryTraces (T.positive output x y w u).toBreakingFrameFamily

/-- **The retained choice of the traces** (by `Nonempty.some`, one per pair). -/
def retainedCompactBoundaryTraces {T : RetainedCompactBreakingFrames K lower upper lowerBrane
    upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp} (h : CompactBoundaryTracesOf T) :
    RetainedCompactBoundaryTraces T where
  negative input x y w u := (h.1 input x y w u).some
  positive output x y w u := (h.2 output x y w u).some

namespace RetainedCompactBoundaryTraces

variable {T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p
  L₁p Cm Cp} (B : RetainedCompactBoundaryTraces T)

/-- **Retained negative tube, lower slice**: on `K`'s lower track at `stripParameter s` iff in the
lower trace plane, for `R` beyond the threshold and `v` in the ball of the uniform radius. -/
theorem negative_lower_iff (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (B.negative input x y w u).start ≤ R) (s : ℝ)
    (v : D → EuclideanSpace ℝ (Fin 2)) (hv : v ∈ ball 0 (B.negative input x y w u).radius) :
    ((T.negative input x y w u).frames R
        ((B.negative input x y w u).start_le.trans hR)).tube.tube ((s, 0), v) ∈
        lower (stripParameter s) ↔
      v ∈ ((T.negative input x y w u).frames R
        ((B.negative input x y w u).start_le.trans hR)).planes false s :=
  (B.negative input x y w u).lower_iff R hR s v hv

/-- **Retained negative tube, upper slice.** -/
theorem negative_upper_iff (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (B.negative input x y w u).start ≤ R) (s : ℝ)
    (v : D → EuclideanSpace ℝ (Fin 2)) (hv : v ∈ ball 0 (B.negative input x y w u).radius) :
    ((T.negative input x y w u).frames R
        ((B.negative input x y w u).start_le.trans hR)).tube.tube ((s, 1), v) ∈
        upper (stripParameter s) ↔
      v ∈ ((T.negative input x y w u).frames R
        ((B.negative input x y w u).start_le.trans hR)).planes true s :=
  (B.negative input x y w u).upper_iff R hR s v hv

/-- **Retained positive tube, lower slice.** -/
theorem positive_lower_iff (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (B.positive output x y w u).start ≤ R) (s : ℝ)
    (v : D → EuclideanSpace ℝ (Fin 2)) (hv : v ∈ ball 0 (B.positive output x y w u).radius) :
    ((T.positive output x y w u).frames R
        ((B.positive output x y w u).start_le.trans hR)).tube.tube ((s, 0), v) ∈
        lower (stripParameter s) ↔
      v ∈ ((T.positive output x y w u).frames R
        ((B.positive output x y w u).start_le.trans hR)).planes false s :=
  (B.positive output x y w u).lower_iff R hR s v hv

/-- **Retained positive tube, upper slice.** -/
theorem positive_upper_iff (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (B.positive output x y w u).start ≤ R) (s : ℝ)
    (v : D → EuclideanSpace ℝ (Fin 2)) (hv : v ∈ ball 0 (B.positive output x y w u).radius) :
    ((T.positive output x y w u).frames R
        ((B.positive output x y w u).start_le.trans hR)).tube.tube ((s, 1), v) ∈
        upper (stripParameter s) ↔
      v ∈ ((T.positive output x y w u).frames R
        ((B.positive output x y w u).start_le.trans hR)).planes true s :=
  (B.positive output x y w u).upper_iff R hR s v hv

end RetainedCompactBoundaryTraces

/-- **Boundary traces of the retained frames of a sphere-product datum with fixed branes**: constant
tracks `L₀`, `L₁`, branes `low`, `high` (boundaryless, embedded, supports `L₀`, `L₁`). -/
theorem compactBoundaryTracesOf_of_branes
    (low high : BraneData (sphereProductModel D) (D → UnitSphere))
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hlowE : IsSmoothEmbedding low.model (sphereProductModel D) ∞ low.embedding)
    (hhighE : IsSmoothEmbedding high.model (sphereProductModel D) ∞ high.embedding)
    {L₀ L₁ : Set (D → UnitSphere)} (hl : low.support = L₀) (hh : high.support = L₁)
    {Pm Pp : StripData form}
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm] [FiniteDimensional ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp] [FiniteDimensional ℝ Wp]
    {Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm}
    {Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp}
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high) δ
      Pm Pp L₀ L₁ L₀ L₁ Cm Cp) :
    CompactBoundaryTracesOf T :=
  ⟨fun _ _ _ _ _ ↦ nonempty_negativeBoundaryTraces low high hlowE hhighE hl hh
      (T.negative _ _ _ _ _).toNegativeBreakingFrames,
    fun _ _ _ _ _ ↦ nonempty_positiveBoundaryTraces low high hlowE hhighE hl hh
      (T.positive _ _ _ _ _).toPositiveBreakingFrames⟩

end Compact

/-- **Boundary traces from a nondegenerate end** (the brane pair of the frames lane's
`compactFamilyBreakingFrames`): its two branes are boundaryless, embedded (Lagrangian) and have
supports `L₀`, `L₁`. -/
theorem compactBoundaryTracesOf_of_end {E : Type} [Fintype E]
    {Pm Pp A : StripData (sphereProductForm (Dart E))} {L₀ L₁ : Set (Dart E → UnitSphere)}
    (frame : NondegenerateEnd A L₀ L₁) {K : ContinuationData (sphereProductForm (Dart E))} {δ : ℝ}
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm] [FiniteDimensional ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp] [FiniteDimensional ℝ Wp]
    {Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm}
    {Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp}
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ frame.low)
      (fun _ ↦ frame.high) δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp) :
    CompactBoundaryTracesOf T := by
  have := frame.low_boundaryless
  have := frame.high_boundaryless
  have := frame.low_manifold
  have := frame.high_manifold
  exact compactBoundaryTracesOf_of_branes frame.low frame.high
    frame.nondegenerate.1.isSmoothEmbedding frame.nondegenerate.2.1.isSmoothEmbedding
    frame.low_support frame.high_support T

/-! ## One edge-first continuation datum -/

section Moving

variable {D : Type} [Fintype D]

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
    (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- **The boundary traces of the retained frames of one edge-first datum**: for every negative and
every positive matched pair, the retained family of the moving class has boundary traces. -/
def MovingBoundaryTracesOf (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane
    upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ (input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    Nonempty (BreakingBoundaryTraces (T.negative input x y w u).toBreakingFrameFamily)) ∧
  (∀ (output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    Nonempty (BreakingBoundaryTraces (T.positive output x y w u).toBreakingFrameFamily))

/-- **The retained boundary traces of one edge-first datum**: ONE `BreakingBoundaryTraces` of the
retained family of every negative and every positive matched pair. -/
structure RetainedMovingBoundaryTraces (T : RetainedMovingBreakingFrames W forward K lower upper
    lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) where
  /-- The boundary traces of the retained negative family of `(w, u)`. -/
  negative : ∀ (input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    BreakingBoundaryTraces (T.negative input x y w u).toBreakingFrameFamily
  /-- The boundary traces of the retained positive family of `(w, u)`. -/
  positive : ∀ (output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    BreakingBoundaryTraces (T.positive output x y w u).toBreakingFrameFamily

/-- **The retained choice of the traces** (by `Nonempty.some`, one per pair). -/
def retainedMovingBoundaryTraces {T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane
    upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp} (h : MovingBoundaryTracesOf T) :
    RetainedMovingBoundaryTraces T where
  negative input x y w u := (h.1 input x y w u).some
  positive output x y w u := (h.2 output x y w u).some

namespace RetainedMovingBoundaryTraces

variable {T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m
  L₁m L₀p L₁p Cm Cp} (B : RetainedMovingBoundaryTraces T)

/-- **Retained negative moving tube, lower slice**: on the moving lower track at `stripParameter s`
iff in the lower trace plane. -/
theorem negative_lower_iff (input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (B.negative input x y w u).start ≤ R) (s : ℝ)
    (v : ((ℂ × (R² × R²)) × (D → R²))) (hv : v ∈ ball 0 (B.negative input x y w u).radius) :
    ((T.negative input x y w u).frames R
        ((B.negative input x y w u).start_le.trans hR)).tube.tube ((s, 0), v) ∈
        lower (stripParameter s) ↔
      v ∈ ((T.negative input x y w u).frames R
        ((B.negative input x y w u).start_le.trans hR)).planes false s :=
  (B.negative input x y w u).lower_iff R hR s v hv

/-- **Retained negative moving tube, upper slice.** -/
theorem negative_upper_iff (input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (B.negative input x y w u).start ≤ R) (s : ℝ)
    (v : ((ℂ × (R² × R²)) × (D → R²))) (hv : v ∈ ball 0 (B.negative input x y w u).radius) :
    ((T.negative input x y w u).frames R
        ((B.negative input x y w u).start_le.trans hR)).tube.tube ((s, 1), v) ∈
        upper (stripParameter s) ↔
      v ∈ ((T.negative input x y w u).frames R
        ((B.negative input x y w u).start_le.trans hR)).planes true s :=
  (B.negative input x y w u).upper_iff R hR s v hv

/-- **Retained positive moving tube, lower slice.** -/
theorem positive_lower_iff (output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (B.positive output x y w u).start ≤ R) (s : ℝ)
    (v : ((ℂ × (R² × R²)) × (D → R²))) (hv : v ∈ ball 0 (B.positive output x y w u).radius) :
    ((T.positive output x y w u).frames R
        ((B.positive output x y w u).start_le.trans hR)).tube.tube ((s, 0), v) ∈
        lower (stripParameter s) ↔
      v ∈ ((T.positive output x y w u).frames R
        ((B.positive output x y w u).start_le.trans hR)).planes false s :=
  (B.positive output x y w u).lower_iff R hR s v hv

/-- **Retained positive moving tube, upper slice.** -/
theorem positive_upper_iff (output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (B.positive output x y w u).start ≤ R) (s : ℝ)
    (v : ((ℂ × (R² × R²)) × (D → R²))) (hv : v ∈ ball 0 (B.positive output x y w u).radius) :
    ((T.positive output x y w u).frames R
        ((B.positive output x y w u).start_le.trans hR)).tube.tube ((s, 1), v) ∈
        upper (stripParameter s) ↔
      v ∈ ((T.positive output x y w u).frames R
        ((B.positive output x y w u).start_le.trans hR)).planes true s :=
  (B.positive output x y w u).upper_iff R hR s v hv

end RetainedMovingBoundaryTraces

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- **Boundary traces of the retained frames of an edge-first datum with moving branes**: the lower
and upper branes are the moving gauge images of the fixed embeddings `j₀`, `j₁` with closed
ranges. -/
theorem movingBoundaryTracesOf_of_embeddings
    (j₀ : SmoothEmbedding I₀ (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
      (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) ∞ N₀
      (CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (j₁ : SmoothEmbedding I₁ (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
      (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) ∞ N₁
      (CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    [FiniteDimensional ℝ Wm] [FiniteDimensional ℝ Wp]
    (T : RetainedMovingBreakingFrames W forward K lower upper
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish) δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) :
    MovingBoundaryTracesOf T :=
  ⟨fun _ _ _ _ _ ↦ nonempty_negativeMovingBoundaryTraces W forward j₀ j₁ hclosed₀ hclosed₁
      (T.negative _ _ _ _ _),
    fun _ _ _ _ _ ↦ nonempty_positiveMovingBoundaryTraces W forward j₀ j₁ hclosed₀ hclosed₁
      (T.positive _ _ _ _ _)⟩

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
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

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
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "RD" => RemainingDart edge

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- **The recorded statement for the retained frames `T` of one required problem**: for every member
of the stored family, every negative and every positive matched pair, THE retained family of `T`
(`RetainedPaperFrames`, same branches) has boundary traces. -/
def PaperBoundaryTraces (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) : Prop :=
  match problem, T with
  | .ordinary _ _ _ _, T => ∀ b, CompactBoundaryTracesOf (T b)
  | .compactPhysical _ _, T => ∀ b, CompactBoundaryTracesOf (T b)
  | .compactFinal _ _, T => ∀ b, CompactBoundaryTracesOf (T b)
  | .ordinaryToIncoming _ _ _, T => ∀ b, CompactBoundaryTracesOf (T b)
  | .incomingToOrdinary _ _ _, T => ∀ b, CompactBoundaryTracesOf (T b)
  | .selectedCompact _ _ _ _, T => ∀ b, CompactBoundaryTracesOf (T b)
  | .ordinaryToSelectedIncoming _ _ _ _, T => ∀ b, CompactBoundaryTracesOf (T b)
  | .selectedIncomingToOrdinary _ _ _ _, T => ∀ b, CompactBoundaryTracesOf (T b)
  | .selectedMoving _ _ _ _ _ _, T => ∀ c, MovingBoundaryTracesOf (T c)

/-- **Action `continuation-maps--breaking-boundary-traces`.** For every weight `δ ≥ 0` (the index of
the retained family; consumers instantiate it at the original retained weight) and EVERY required
selected continuation problem (all nine constructors of `PaperContinuation`): for every member of its
stored family, every negative and every positive matched breaking `(w, u)`, THE retained family of
`continuation-maps--breaking-uniform-frames` (`retainedPaperFrames … hδ problem`) has boundary traces:
one radius independent of the neck length and an eventual neck threshold such that for every neck
length beyond it, every `s` and every fibre vector `v` of that radius, the point of the lower
(upper) boundary slice of the retained tube lies on `K`'s lower (upper) track — the actual moving
brane at that source position for `selectedMoving` — iff `v` lies in the retained trace plane.
No hypothesis beyond the parameters of `PaperContinuation` and `0 ≤ δ`; the reverse implication is
proved, not assumed. -/
theorem paperBoundaryTraces (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperBoundaryTraces hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hδ problem) := by
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactBoundaryTracesOf_of_end (stageNondegenerateEnd G φ Pm s rfl) _
  | compactPhysical i Kf =>
      exact fun b ↦ compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ i (paperEnd hQ i)) _
  | compactFinal i Kf =>
      exact fun b ↦ compactBoundaryTracesOf_of_end
        (finalNondegenerateEnd G φ hR edge _ i (paperEnd hQ i)) _
  | ordinaryToIncoming Pord s Kf =>
      exact fun b ↦ compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ (s, false) (paperEnd hQ (s, false))) _
  | incomingToOrdinary Pord s Kf =>
      exact fun b ↦ compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ (s, false) (paperEnd hQ (s, false))) _
  | selectedCompact pminus pplus i Kf =>
      exact fun b ↦ compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ i (hQ pminus i).2.2.2.2.2.1) _
  | ordinaryToSelectedIncoming Pord s p Kf =>
      exact fun b ↦ compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1) _
  | selectedIncomingToOrdinary Pord s p Kf =>
      exact fun b ↦ compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1) _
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
      exact fun c ↦ movingBoundaryTracesOf_of_embeddings (lowerEmbedding G φ edge P₀ σ₀)
        (upperEmbedding edge hR s) hclosed₀ hclosed₁ _

/-- **The retained boundary traces of one required problem**: for every member, ONE
`BreakingBoundaryTraces` of THE retained family of every negative and every positive breaking, by
the same branches as `RetainedPaperFrames`. -/
def RetainedPaperBoundaryTraces (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) : Type :=
  match problem, T with
  | .ordinary _ _ _ _, T => ∀ b, RetainedCompactBoundaryTraces (T b)
  | .compactPhysical _ _, T => ∀ b, RetainedCompactBoundaryTraces (T b)
  | .compactFinal _ _, T => ∀ b, RetainedCompactBoundaryTraces (T b)
  | .ordinaryToIncoming _ _ _, T => ∀ b, RetainedCompactBoundaryTraces (T b)
  | .incomingToOrdinary _ _ _, T => ∀ b, RetainedCompactBoundaryTraces (T b)
  | .selectedCompact _ _ _ _, T => ∀ b, RetainedCompactBoundaryTraces (T b)
  | .ordinaryToSelectedIncoming _ _ _ _, T => ∀ b, RetainedCompactBoundaryTraces (T b)
  | .selectedIncomingToOrdinary _ _ _ _, T => ∀ b, RetainedCompactBoundaryTraces (T b)
  | .selectedMoving _ _ _ _ _ _, T => ∀ c, RetainedMovingBoundaryTraces (T c)

/-- **The retained choice of the boundary traces of one required problem**, about THE retained
frames `retainedPaperFrames … hδ problem`, selected from `paperBoundaryTraces` (one traces datum per
member, side and pair; independent of the proof). -/
def retainedPaperBoundaryTraces (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperBoundaryTraces hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hδ problem) :=
  match problem with
  | .ordinary Pm Pp s Kf => fun b ↦ retainedCompactBoundaryTraces
      (paperBoundaryTraces hQ W ordinaryAxes F aL hδ (.ordinary Pm Pp s Kf) b)
  | .compactPhysical i Kf => fun b ↦ retainedCompactBoundaryTraces
      (paperBoundaryTraces hQ W ordinaryAxes F aL hδ (.compactPhysical i Kf) b)
  | .compactFinal i Kf => fun b ↦ retainedCompactBoundaryTraces
      (paperBoundaryTraces hQ W ordinaryAxes F aL hδ (.compactFinal i Kf) b)
  | .ordinaryToIncoming Pord s Kf => fun b ↦ retainedCompactBoundaryTraces
      (paperBoundaryTraces hQ W ordinaryAxes F aL hδ (.ordinaryToIncoming Pord s Kf) b)
  | .incomingToOrdinary Pord s Kf => fun b ↦ retainedCompactBoundaryTraces
      (paperBoundaryTraces hQ W ordinaryAxes F aL hδ (.incomingToOrdinary Pord s Kf) b)
  | .selectedCompact pminus pplus i Kf => fun b ↦ retainedCompactBoundaryTraces
      (paperBoundaryTraces hQ W ordinaryAxes F aL hδ (.selectedCompact pminus pplus i Kf) b)
  | .ordinaryToSelectedIncoming Pord s p Kf => fun b ↦ retainedCompactBoundaryTraces
      (paperBoundaryTraces hQ W ordinaryAxes F aL hδ (.ordinaryToSelectedIncoming Pord s p Kf) b)
  | .selectedIncomingToOrdinary Pord s p Kf => fun b ↦ retainedCompactBoundaryTraces
      (paperBoundaryTraces hQ W ordinaryAxes F aL hδ (.selectedIncomingToOrdinary Pord s p Kf) b)
  | .selectedMoving s he p bCyl forward Kf => fun c ↦ retainedMovingBoundaryTraces
      (paperBoundaryTraces hQ W ordinaryAxes F aL hδ (.selectedMoving s he p bCyl forward Kf) c)

/-- **One chosen traces datum.** The selection does not depend on the proof of `0 ≤ δ`. -/
theorem retainedPaperBoundaryTraces_proof_irrel (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ hδ' : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    retainedPaperBoundaryTraces hQ W ordinaryAxes F aL hδ problem =
      retainedPaperBoundaryTraces hQ W ordinaryAxes F aL hδ' problem :=
  rfl

end Paper

end JainFirst.Unconditional.ContinuationBreakingTraces
