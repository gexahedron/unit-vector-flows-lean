module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper
public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Generic

/-!
# The zero readback of the retained frames of one continuation datum

Blueprint action `continuation-maps--breaking-native-zero-readback` (lane
`continuation_breaking_zero_readback`).

For the retained frames of one continuation datum (`RetainedCompactBreakingFrames`, sphere-product
datum: eight constructors of `PaperContinuation`; `RetainedMovingBreakingFrames`, edge-first datum:
`selectedMoving`), for EVERY negative matched pair `(w, u)` and EVERY positive matched pair, at every
neck length `R ≥ start` of the retained family of that pair:

* `CompactZeroReadback T` / `MovingZeroReadback T` (fields `negative`, `positive`): the zero readback
  `ZeroReadback` (Generic.lean) of the retained family of every matched pair; proved by
  `compactZeroReadback` / `movingZeroReadback` for every retained datum `T` (so for the one selected
  by `retainedCompactBreakingFrames` / `retainedMovingBreakingFrames` and for any later re-selection
  of members of the same types) from `0 ≤ δ`;
* named theorems ABOUT THE RETAINED OBJECT, without any hypothesis on `δ`:
  `RetainedCompactBreakingFrames`: `compactNegative_sectionMap_eq_zero_of_native`,
  `compactPositive_sectionMap_eq_zero_of_native`; `RetainedMovingBreakingFrames`:
  `movingNegative_sectionMap_eq_zero_of_native`, `movingPositive_sectionMap_eq_zero_of_native` —
  a state of the coordinate region of the retained tube about the preglue whose literal tube map is a
  native `K`-strip with `K`'s tracks and the breaking's full ends (negative: the input of `w` and the
  outer chord `y` of `u`; positive: the outer chord `y` of `u` and the output of `w`) is a zero of the
  retained restored section in `StripLp 4`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingZeroReadback

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

/-! ## One sphere-product datum -/

section RetainedCompact

variable {D : Type} [Fintype D]

-- the instance of the statement of the retained frames (ContinuationBreakingFrames/Paper.lean)
attribute [local instance] paperCompactJetProper

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- **The zero readback of the retained frames of one sphere-product datum**: for every negative and
every positive matched pair `(w, u)`, the zero readback (`ZeroReadback`: native `K`-strips and
smooth closed-strip solutions in the coordinate region are zeros of the retained restored section)
of the retained family of that pair, at every neck length beyond its start. -/
structure CompactZeroReadback
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) : Prop where
  /-- Every negative matched pair. -/
  negative : ∀ (input : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    ZeroReadback (T.negative input x y w u).toBreakingFrameFamily
  /-- Every positive matched pair. -/
  positive : ∀ (output : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    ZeroReadback (T.positive output x y w u).toBreakingFrameFamily

/-- **The zero readback of retained sphere-product frames**, for every retained datum `T` (the one
selected by `retainedCompactBreakingFrames` included), from `0 ≤ δ` (the index of the family). -/
theorem compactZeroReadback (hδ : 0 ≤ δ)
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) : CompactZeroReadback T where
  negative input x y w u := zeroReadback hδ (T.negative input x y w u).toBreakingFrameFamily
  positive output x y w u := zeroReadback hδ (T.positive output x y w u).toBreakingFrameFamily

/-- **The record for the retained negative sphere-product family** (no hypothesis on `δ`): at every
neck length `R ≥ start`, a state of the coordinate region of the retained tube about
`negativeBreakingPreglue (Cm x) w u R` whose literal tube map is a native `K`-strip from `input`
to `y` is a zero of the retained restored section. -/
theorem compactNegative_sectionMap_eq_zero_of_native
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp)
    (input : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y)
    (R : ℝ) (hR : (T.negative input x y w u).start ≤ R)
    {b : StripW1p δ ((T.negative input x y w u).frames R hR).planes 4}
    (hb : b ∈ ((T.negative input x y w u).frames R hR).tube.region)
    (v : ContinuationStrip K lower upper input y.val)
    (hv : ((T.negative input x y w u).frames R hR).tube.map b = v.map) :
    ((T.negative input x y w u).frames R hR).sectionMap b = 0 :=
  sectionMap_eq_zero_of_native ((T.negative input x y w u).frames R hR) hb v hv

/-- **The record for the retained positive sphere-product family** (no hypothesis on `δ`): at every
neck length `R ≥ start`, a state of the coordinate region of the retained tube about
`positiveBreakingPreglue (Cp x) w u R` whose literal tube map is a native `K`-strip from `y` to
`output` is a zero of the retained restored section. -/
theorem compactPositive_sectionMap_eq_zero_of_native
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp)
    (output : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x)
    (R : ℝ) (hR : (T.positive output x y w u).start ≤ R)
    {b : StripW1p δ ((T.positive output x y w u).frames R hR).planes 4}
    (hb : b ∈ ((T.positive output x y w u).frames R hR).tube.region)
    (v : ContinuationStrip K lower upper y.val output)
    (hv : ((T.positive output x y w u).frames R hR).tube.map b = v.map) :
    ((T.positive output x y w u).frames R hR).sectionMap b = 0 :=
  sectionMap_eq_zero_of_native ((T.positive output x y w u).frames R hR) hb v hv

end RetainedCompact

/-! ## One edge-first datum -/

section RetainedMoving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

-- the instances of the statement of the retained frames (ContinuationBreakingFrames/Paper.lean)
attribute [local instance] paperMovingBaseNormedGroup paperMovingBaseNormedSpace
  paperMovingFeatureNormedSpace paperMovingFeatureDerivativeNormedSpace paperMovingJetNormedSpace
  paperMovingJetProper

-- (types spelled out: a local notation is hygienic inside `variable`)
variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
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

/-- **The zero readback of the retained frames of one edge-first datum**: for every negative and every
positive matched pair `(w, u)`, the zero readback (`ZeroReadback`) of the retained family of that
pair, at every neck length beyond its start. -/
structure MovingZeroReadback
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) : Prop where
  /-- Every negative matched pair. -/
  negative : ∀ (input : C(ChordInterval, Target)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    ZeroReadback (T.negative input x y w u).toBreakingFrameFamily
  /-- Every positive matched pair. -/
  positive : ∀ (output : C(ChordInterval, Target)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    ZeroReadback (T.positive output x y w u).toBreakingFrameFamily

/-- **The zero readback of retained edge-first frames**, for every retained datum `T` (the one selected
by `retainedMovingBreakingFrames` included), from `0 ≤ δ` (the index of the family). -/
theorem movingZeroReadback (hδ : 0 ≤ δ)
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) : MovingZeroReadback T where
  negative input x y w u := zeroReadback hδ (T.negative input x y w u).toBreakingFrameFamily
  positive output x y w u := zeroReadback hδ (T.positive output x y w u).toBreakingFrameFamily

/-- **The record for the retained negative edge-first family** (no hypothesis on `δ`): at every neck
length `R ≥ start`, a state of the coordinate region of the retained tube about
`negativeBreakingPreglue (Cm x) w u R` whose literal tube map is a native `K`-strip from `input`
to `y` is a zero of the retained restored section. -/
theorem movingNegative_sectionMap_eq_zero_of_native
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp)
    (input : C(ChordInterval, Target)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y)
    (R : ℝ) (hR : (T.negative input x y w u).start ≤ R)
    {b : StripW1p δ ((T.negative input x y w u).frames R hR).planes 4}
    (hb : b ∈ ((T.negative input x y w u).frames R hR).tube.region)
    (v : ContinuationStrip K lower upper input y.val)
    (hv : ((T.negative input x y w u).frames R hR).tube.map b = v.map) :
    ((T.negative input x y w u).frames R hR).sectionMap b = 0 :=
  sectionMap_eq_zero_of_native ((T.negative input x y w u).frames R hR) hb v hv

/-- **The record for the retained positive edge-first family** (no hypothesis on `δ`): at every neck
length `R ≥ start`, a state of the coordinate region of the retained tube about
`positiveBreakingPreglue (Cp x) w u R` whose literal tube map is a native `K`-strip from `y` to
`output` is a zero of the retained restored section. -/
theorem movingPositive_sectionMap_eq_zero_of_native
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp)
    (output : C(ChordInterval, Target)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x)
    (R : ℝ) (hR : (T.positive output x y w u).start ≤ R)
    {b : StripW1p δ ((T.positive output x y w u).frames R hR).planes 4}
    (hb : b ∈ ((T.positive output x y w u).frames R hR).tube.region)
    (v : ContinuationStrip K lower upper y.val output)
    (hv : ((T.positive output x y w u).frames R hR).tube.map b = v.map) :
    ((T.positive output x y w u).frames R hR).sectionMap b = 0 :=
  sectionMap_eq_zero_of_native ((T.positive output x y w u).frames R hR) hb v hv

end RetainedMoving

end JainFirst.Unconditional.ContinuationBreakingZeroReadback
