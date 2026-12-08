module

public import JainFirst.Unconditional.ContinuationBreakingFrames.PaperCompact
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper

/-!
# The recorded statement for every required continuation problem, and the retained choice (R6)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`):
"For each allowed breaking, retain one family of boundary-compatible spatial tubes and framed
physical sections F_b,R about the preglues, with tube radius and background bounds fixed before R.
The source is the published StripW1p δ planes 4 on the original s-coordinate and the target is
StripLp 4; on smooth states the section is exp(δ|s|) times the framed original K residual. The full
endpoint paths and physical boundary tracks are those of K."

* `paperAdmissibleFrames`: for every weight `δ ≥ 0` and EVERY required selected continuation problem
  (all nine constructors of `PaperContinuation`), every member of its stored family, both sides and
  every matched pair `(w, u)`, an admissible retained family of the compact class
  (`NegativeCompactFrames` / `PositiveCompactFrames`, eight constructors) or of the moving class
  (`NegativeMovingFrames` / `PositiveMovingFrames`, `selectedMoving`) exists, about the literal
  preglue families of `continuation-maps--breaking-preglue` in the coordinates of
  `PaperBreakingPreglue`. No hypothesis beyond the parameters of `PaperContinuation` (`hQ`, `W`, the
  problem) and `0 ≤ δ`.
* `paperBreakingFrames`: the recorded statement `PaperBreakingFrames` (same coverage), by
  `PaperAdmissibleFrames.toFrames`; `paperBreakingFrames_toPreglue`: same witnesses as the preglue.
* **The retained choice** ("retain one family … the same chosen family is used in the continuity,
  inverse and nonlinear estimates"): `RetainedCompactBreakingFrames` / `RetainedMovingBreakingFrames`
  hold, for one continuation datum, ONE admissible family of the STRENGTHENED type per matched pair;
  `retainedCompactBreakingFrames` / `retainedMovingBreakingFrames` select it by `Nonempty.some` from
  the strengthened statement (independent of its proof, `rfl`). Every retained property is a FIELD
  of the selected family: the fixed readout and feature set with its frame bound, the features and
  the readout identity, the true first-jet background, the retained ambient frame (`features_eq`:
  the ambient frame of the spliced rotation field), the fixed transports and alignments with the O3
  identities, the `R`-uniform derivative bounds, and `core_of_native`. Consequences ABOUT THE RETAINED
  FAMILY: `RetainedCompactBreakingFrames.negative_frame_beyond` / `_central`,
  `positive_frame_central` / `_beyond`, `negative_features_frame`, `*_core_of_native`,
  `*_ambientFrame_bound`, `*_lower_fibre` / `*_upper_fibre`, and the moving analogues
  `RetainedMovingBreakingFrames.negative_frame_beyond` / `_central`, …, `*_core_of_native`,
  `*_ambient_bound`, `*_lower_fibre` / `*_upper_fibre`. The certificates of the fixed transports are
  fields (`spliced.Tu_certified`, `spliced.Tw_certified`; moving `Tu_certified`, `Tw_certified`). `RetainedPaperFrames` (a
  `Type`-valued `match` mirroring `PaperBreakingFrames` branch by branch) is the retained data of one
  required problem; `retainedPaperFrames` selects it from `paperAdmissibleFrames`;
  `RetainedPaperFrames.toAdmissible` / `.toFrames` / `retainedPaperFrames_toPreglue` check the
  branches against the strengthened and the recorded statements and the preglue.
* **Admissible families, per-`R` choice.** The sections at each neck length are a per-`R` choice; NO
  continuity in `R` is stated. Following the stage precedent (`strip-gluing--stage-neck-continuous-
  frames`), `continuation-maps--breaking-equation-continuity` may re-select a neck-continuous member of
  the same types; every datum other than the per-`R` tube and section is fixed before `R`. Only
  thresholds may increase: `NegativeBreakingFrames.mono`, `NegativeCompactFrames.mono`,
  `NegativeMovingFrames.mono` and positive analogues.
* **The weight.** The frames hold at every `δ ≥ 0`; `δ` is an index of every statement and consumers
  instantiate it at the original retained weight. That weight is NOT a term of the published
  statements: the published regularity
  (`NativeSelectedContinuationRegularity.residual_paperContinuation_regular`) is stated at any `δ`
  with `OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ`, and the common weight
  (`continuation-analysis--common-weight`) provides it only existentially.
* **Which frame is retained (coordinator decision O3).** The retained frame is the ambient frame of
  the spliced rotation field (`features_eq`). Off the splice window that field is the (chord-flow
  rotation times the) FIXED certified transport of the (straightened) piece times a constant `SO(3)`
  alignment: gauge-equivalent to, not equal to, the frame of `w`'s `RetainedNativeChart`.
* **Scope of the generic theorems.** The class theorems need the sphere-product (resp. edge-first)
  target, Lagrangian branes, a rotation (resp. identity) chord flow, nondegenerate ends and bounded
  first jets of the pieces; for the nine required problems all of these are discharged from
  published facts (PaperCompact.lean, MovingPaper.lean).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "mid" => stripTransportMidpoint
local notation "S₀" => Floer.closedStrip

/-! ## The retained choice for one compact continuation datum -/

section RetainedCompact

variable {D : Type} [Fintype D]

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

set_option synthInstance.maxHeartbeats 160000 in
/-- The compact jet space is proper (finite-dimensional). -/
local instance paperCompactJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

/-- **The retained frames of one sphere-product continuation datum**: ONE admissible family of the
compact class for every negative matched pair (`NegativeCompactFrames`) and ONE for every positive
matched pair (`PositiveCompactFrames`), about the preglues in the coordinates `Cm`, `Cp`. Per-`R`
choice of the sections; no continuity in `R`. -/
structure RetainedCompactBreakingFrames {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
    (K : ContinuationData form) (lower upper : ChordInterval → Set (D → UnitSphere))
    (lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere))
    (δ : ℝ) (Pm Pp : StripData form) (L₀m L₁m L₀p L₁p : Set (D → UnitSphere))
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp) where
  /-- The retained family of the negative breaking `(w, u)`. -/
  negative : ∀ (input : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    NegativeCompactFrames lowerBrane upperBrane δ (Cm x) w u
  /-- The retained family of the positive breaking `(w, u)`. -/
  positive : ∀ (output : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    PositiveCompactFrames lowerBrane upperBrane δ (Cp x) w u

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- **The retained choice for one sphere-product datum**: ONE admissible family per breaking,
selected by `Nonempty.some` from the strengthened statement `CompactBreakingFramesOf`. -/
def retainedCompactBreakingFrames
    (h : CompactBreakingFramesOf K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) :
    RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp where
  negative input x y w u := (h.1 input x y w u).some
  positive output x y w u := (h.2 output x y w u).some

/-- **One chosen family.** The selection does not depend on the proof of the statement it is chosen
from (proof irrelevance). -/
theorem retainedCompactBreakingFrames_proof_irrel
    (h h' : CompactBreakingFramesOf K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) :
    retainedCompactBreakingFrames h = retainedCompactBreakingFrames h' :=
  rfl

namespace RetainedCompactBreakingFrames

variable (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p
  L₁p Cm Cp)

include T in
/-- The retained frames give back the strengthened statement they were chosen from. -/
theorem toFramesOf :
    CompactBreakingFramesOf K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp :=
  ⟨fun input x y w u ↦ ⟨T.negative input x y w u⟩, fun output x y w u ↦ ⟨T.positive output x y w u⟩⟩

include T in
/-- The retained frames carry the preglue statement of `continuation-maps--breaking-preglue` in the
same coordinates. -/
theorem toPreglues : BreakingPreglues K lower upper Pm Pp L₀m L₁m L₀p L₁p Cm Cp :=
  T.toFramesOf.toFramesOf.toPreglues

/-- **The centre of the retained negative sections is the published preglue** at the retained
coordinates, at every neck length `R ≥ start`. -/
theorem negative_centre (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) :
    ((T.negative input x y w u).frames R hR).tube.map 0 = negativeBreakingPreglue (Cm x) w u R :=
  ((T.negative input x y w u).frames R hR).centre_map

/-- **The centre of the retained positive sections is the published preglue.** -/
theorem positive_centre (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) :
    ((T.positive output x y w u).frames R hR).tube.map 0 = positiveBreakingPreglue (Cp x) w u R :=
  ((T.positive output x y w u).frames R hR).centre_map

/-- **O3 for the retained negative family, beyond the splice** (`s ≤ -R/2 - 1`): the rotation field
whose ambient frame is retained is the chord-flow rotation times the FIXED certified transport of the
straightened endpoint strip `û(· + R)` times a constant `SO(3)` alignment. -/
theorem negative_frame_beyond (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (d : D) (z : Point)
    (hz : z ∈ S₀) (hzR : z.1 ≤ -(R / 2) - 1) :
    ((T.negative input x y w u).spliced.field R ((T.negative input x y w u).spliced_le R hR)).matrix
      d (stripParameter z.1, chordParameter z.2) =
      (T.negative input x y w u).flow.rot d z.2 *
        stripMap ((T.negative input x y w u).spliced.Tu d).matrix (z.1 + R, z.2) *
          (T.negative input x y w u).spliced.leftAlign R
            ((T.negative input x y w u).spliced_le R hR) d :=
  (T.negative input x y w u).frame_beyond R hR d z hz hzR

/-- **O3 for the retained negative family, central region** (`s ≥ -R/2 + 1`): the chord-flow
rotation times the FIXED certified transport of the straightened `K`-strip `ŵ` times a constant
alignment. -/
theorem negative_frame_central (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (d : D) (z : Point)
    (hz : z ∈ S₀) (hzR : -(R / 2) + 1 ≤ z.1) :
    ((T.negative input x y w u).spliced.field R ((T.negative input x y w u).spliced_le R hR)).matrix
      d (stripParameter z.1, chordParameter z.2) =
      (T.negative input x y w u).flow.rot d z.2 *
        stripMap ((T.negative input x y w u).spliced.Tw d).matrix z *
          (T.negative input x y w u).spliced.rightAlign R
            ((T.negative input x y w u).spliced_le R hR) d :=
  (T.negative input x y w u).frame_central R hR d z hz hzR

/-- **O3 for the retained positive family, central region** (`s ≤ R/2 - 1`): the chord-flow
rotation times the FIXED certified transport of the straightened `K`-strip `ŵ` times a constant
alignment. -/
theorem positive_frame_central (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (d : D) (z : Point)
    (hz : z ∈ S₀) (hzR : z.1 ≤ R / 2 - 1) :
    ((T.positive output x y w u).spliced.field R ((T.positive output x y w u).spliced_le R hR)).matrix
      d (stripParameter z.1, chordParameter z.2) =
      (T.positive output x y w u).flow.rot d z.2 *
        stripMap ((T.positive output x y w u).spliced.Tw d).matrix z *
          (T.positive output x y w u).spliced.leftAlign R
            ((T.positive output x y w u).spliced_le R hR) d :=
  (T.positive output x y w u).frame_central R hR d z hz hzR

/-- **O3 for the retained positive family, beyond the splice** (`s ≥ R/2 + 1`): the chord-flow
rotation times the FIXED certified transport of the straightened endpoint strip `û(· - R)` times a
constant alignment. -/
theorem positive_frame_beyond (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (d : D) (z : Point)
    (hz : z ∈ S₀) (hzR : R / 2 + 1 ≤ z.1) :
    ((T.positive output x y w u).spliced.field R ((T.positive output x y w u).spliced_le R hR)).matrix
      d (stripParameter z.1, chordParameter z.2) =
      (T.positive output x y w u).flow.rot d z.2 *
        stripMap ((T.positive output x y w u).spliced.Tu d).matrix (z.1 - R, z.2) *
          (T.positive output x y w u).spliced.rightAlign R
            ((T.positive output x y w u).spliced_le R hR) d :=
  (T.positive output x y w u).frame_beyond R hR d z hz hzR

/-- **The retained negative frame matrix** is `readMap (w(½,½))` of the spliced rotation matrices. -/
theorem negative_features_frame (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (q : Square) :
    (((T.negative input x y w u).frames R hR).features q).2.2.2 =
      RotationField.readMap (w.map (mid, mid)) (((T.negative input x y w u).spliced.field R
        ((T.negative input x y w u).spliced_le R hR)).matrixMap q) :=
  (T.negative input x y w u).features_frame R hR q

/-- **The retained positive frame matrix** is `readMap (w(½,½))` of the spliced rotation matrices. -/
theorem positive_features_frame (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (q : Square) :
    (((T.positive output x y w u).frames R hR).features q).2.2.2 =
      RotationField.readMap (w.map (mid, mid)) (((T.positive output x y w u).spliced.field R
        ((T.positive output x y w u).spliced_le R hR)).matrixMap q) :=
  (T.positive output x y w u).features_frame R hR q

/-- **Native maps are smooth states in the retained negative sections** (`core_of_native`). -/
theorem negative_core_of_native (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R)
    (b : StripW1p δ ((T.negative input x y w u).frames R hR).planes 4)
    (hb : b ∈ ((T.negative input x y w u).frames R hR).tube.region)
    (v : ContinuationStrip K lower upper input y.val)
    (hv : ((T.negative input x y w u).frames R hR).tube.map b = v.map) :
    b ∈ ((T.negative input x y w u).frames R hR).tube.core :=
  ((T.negative input x y w u).frames R hR).core_of_native b hb v hv

/-- **Native maps are smooth states in the retained positive sections** (`core_of_native`). -/
theorem positive_core_of_native (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R)
    (b : StripW1p δ ((T.positive output x y w u).frames R hR).planes 4)
    (hb : b ∈ ((T.positive output x y w u).frames R hR).tube.region)
    (v : ContinuationStrip K lower upper y.val output)
    (hv : ((T.positive output x y w u).frames R hR).tube.map b = v.map) :
    b ∈ ((T.positive output x y w u).frames R hR).tube.core :=
  ((T.positive output x y w u).frames R hR).core_of_native b hb v hv

/-- **The retained negative ambient frame has a derivative bound fixed before `R`**:
`‖readMap (w(½,½))‖` times the spliced frame bound. -/
theorem negative_ambientFrame_bound (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (z : Point)
    (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (stripMap ((T.negative input x y w u).spliced.field R
      ((T.negative input x y w u).spliced_le R hR)).ambientFrame.matrix) S₀ z‖ ≤
      ‖RotationField.readMap (w.map (mid, mid))‖ * (T.negative input x y w u).spliced.frameBound :=
  (T.negative input x y w u).ambientFrame_bound R hR z hz

/-- **The retained positive ambient frame has a derivative bound fixed before `R`.** -/
theorem positive_ambientFrame_bound (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (z : Point)
    (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (stripMap ((T.positive output x y w u).spliced.field R
      ((T.positive output x y w u).spliced_le R hR)).ambientFrame.matrix) S₀ z‖ ≤
      ‖RotationField.readMap (w.map (mid, mid))‖ * (T.positive output x y w u).spliced.frameBound :=
  (T.positive output x y w u).ambientFrame_bound R hR z hz

/-- **Boundary-compatible fibres of the retained negative sections, lower side** (`lower_fibre`). -/
theorem negative_lower_fibre (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (s : ℝ) (v : Fibre)
    (hp : v ∈ ((T.negative input x y w u).frames R hR).planes false s)
    (hv : v ∈ ball (0 : Fibre) (T.negative input x y w u).coefficients.radius) :
    ((T.negative input x y w u).frames R hR).tube.tube ((s, 0), v) ∈ lower (stripParameter s) :=
  ((T.negative input x y w u).frames R hR).lower_fibre s v hp hv

/-- **Boundary-compatible fibres of the retained negative sections, upper side** (`upper_fibre`). -/
theorem negative_upper_fibre (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (s : ℝ) (v : Fibre)
    (hp : v ∈ ((T.negative input x y w u).frames R hR).planes true s)
    (hv : v ∈ ball (0 : Fibre) (T.negative input x y w u).coefficients.radius) :
    ((T.negative input x y w u).frames R hR).tube.tube ((s, 1), v) ∈ upper (stripParameter s) :=
  ((T.negative input x y w u).frames R hR).upper_fibre s v hp hv

/-- **Boundary-compatible fibres of the retained positive sections, lower side** (`lower_fibre`). -/
theorem positive_lower_fibre (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (s : ℝ) (v : Fibre)
    (hp : v ∈ ((T.positive output x y w u).frames R hR).planes false s)
    (hv : v ∈ ball (0 : Fibre) (T.positive output x y w u).coefficients.radius) :
    ((T.positive output x y w u).frames R hR).tube.tube ((s, 0), v) ∈ lower (stripParameter s) :=
  ((T.positive output x y w u).frames R hR).lower_fibre s v hp hv

/-- **Boundary-compatible fibres of the retained positive sections, upper side** (`upper_fibre`). -/
theorem positive_upper_fibre (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (s : ℝ) (v : Fibre)
    (hp : v ∈ ((T.positive output x y w u).frames R hR).planes true s)
    (hv : v ∈ ball (0 : Fibre) (T.positive output x y w u).coefficients.radius) :
    ((T.positive output x y w u).frames R hR).tube.tube ((s, 1), v) ∈ upper (stripParameter s) :=
  ((T.positive output x y w u).frames R hR).upper_fibre s v hp hv

end RetainedCompactBreakingFrames

end RetainedCompact

/-! ## The retained choice for one moving continuation datum -/

section RetainedMoving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "MFibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "MAmb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "MBase" => CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "MFeature" => (Point × (ℝ × CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) ×
  (D → R²)) ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))
local notation "MJet" => ((Point × (ℝ × CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3)))) × (Point →L[ℝ] (Point × (ℝ × CobordismFixedBoundaryFeatures
    ((ℂ × (R² × R²)) × (D → R²)) ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))))

local instance paperMovingBaseNormedGroup : NormedAddCommGroup MBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance paperMovingBaseNormedSpace : NormedSpace ℝ MBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance paperMovingFeatureNormedSpace : NormedSpace ℝ MFeature := Prod.normedSpace
local instance paperMovingFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] MFeature) := by
  let _ : SMulCommClass ℝ ℝ MFeature := smulCommClass_self ℝ MFeature
  exact ContinuousLinearMap.toNormedSpace
local instance paperMovingJetNormedSpace : NormedSpace ℝ MJet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
/-- The moving jet space is proper (finite-dimensional). -/
local instance paperMovingJetProper : ProperSpace MJet := by
  let _ : FiniteDimensional ℝ (MFibre →L[ℝ] MAmb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MJet

variable {rW : ℝ} {hrW : 0 < rW}

/-- **The retained frames of one edge-first continuation datum**: ONE admissible family of the
moving class for every negative matched pair (`NegativeMovingFrames`) and ONE for every positive
matched pair (`PositiveMovingFrames`). Per-`R` choice of the sections; no continuity in `R`. -/
structure RetainedMovingBreakingFrames (W : NativeCylindricalTestWindow hrW) (forward : Bool)
    {form : SmoothTwoForm IM Target}
    (K : ContinuationData form) (lower upper : ChordInterval → Set Target)
    (lowerBrane upperBrane : ChordInterval → BraneData IM Target)
    (δ : ℝ) (Pm Pp : StripData form) (L₀m L₁m L₀p L₁p : Set Target)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp) where
  /-- The retained family of the negative breaking `(w, u)`. -/
  negative : ∀ (input : C(ChordInterval, Target)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    NegativeMovingFrames W forward lowerBrane upperBrane δ (Cm x) w u
  /-- The retained family of the positive breaking `(w, u)`. -/
  positive : ∀ (output : C(ChordInterval, Target)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    PositiveMovingFrames W forward lowerBrane upperBrane δ (Cp x) w u

variable {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- **The retained choice for one edge-first datum**: ONE admissible family per breaking, selected by
`Nonempty.some` from the strengthened statement `MovingBreakingFramesOf`. -/
def retainedMovingBreakingFrames
    (h : MovingBreakingFramesOf W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p
      L₁p Cm Cp) :
    RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p
      L₁p Cm Cp where
  negative input x y w u := (h.1 input x y w u).some
  positive output x y w u := (h.2 output x y w u).some

/-- **One chosen family.** The selection does not depend on the proof (proof irrelevance). -/
theorem retainedMovingBreakingFrames_proof_irrel
    (h h' : MovingBreakingFramesOf W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) :
    retainedMovingBreakingFrames h = retainedMovingBreakingFrames h' :=
  rfl

namespace RetainedMovingBreakingFrames

variable (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m
  L₁m L₀p L₁p Cm Cp)

include T in
/-- The retained frames give back the strengthened statement they were chosen from. -/
theorem toFramesOf :
    MovingBreakingFramesOf W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp :=
  ⟨fun input x y w u ↦ ⟨T.negative input x y w u⟩, fun output x y w u ↦ ⟨T.positive output x y w u⟩⟩

include T in
/-- The retained frames carry the preglue statement of `continuation-maps--breaking-preglue` in the
same coordinates. -/
theorem toPreglues : BreakingPreglues K lower upper Pm Pp L₀m L₁m L₀p L₁p Cm Cp :=
  T.toFramesOf.toFramesOf.toPreglues

/-- **O3 for the retained negative moving family, beyond the splice** (`s ≤ -R/2 - 1`): the rotation
field of the sphere part whose ambient frame is retained is the FIXED certified transport of the
sphere part of `u(· + R)` times a constant `SO(3)` alignment. -/
theorem negative_frame_beyond (input : C(ChordInterval, Target))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (i : Bool ⊕ D)
    (z : Point) (hz : z ∈ S₀) (hzR : z.1 ≤ -(R / 2) - 1) :
    ((T.negative input x y w u).field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap ((T.negative input x y w u).Tu i).matrix (z.1 + R, z.2) *
        (T.negative input x y w u).leftAlign R hR i :=
  (T.negative input x y w u).frame_beyond R hR i z hz hzR

/-- **O3 for the retained negative moving family, central region** (`s ≥ -R/2 + 1`): the FIXED
certified transport of the sphere part of `w` times a constant alignment. -/
theorem negative_frame_central (input : C(ChordInterval, Target))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (i : Bool ⊕ D)
    (z : Point) (hz : z ∈ S₀) (hzR : -(R / 2) + 1 ≤ z.1) :
    ((T.negative input x y w u).field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap ((T.negative input x y w u).Tw i).matrix z *
        (T.negative input x y w u).rightAlign R hR i :=
  (T.negative input x y w u).frame_central R hR i z hz hzR

/-- **O3 for the retained positive moving family, central region** (`s ≤ R/2 - 1`): the FIXED
certified transport of the sphere part of `w` times a constant alignment. -/
theorem positive_frame_central (output : C(ChordInterval, Target))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (i : Bool ⊕ D)
    (z : Point) (hz : z ∈ S₀) (hzR : z.1 ≤ R / 2 - 1) :
    ((T.positive output x y w u).field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap ((T.positive output x y w u).Tw i).matrix z *
        (T.positive output x y w u).leftAlign R hR i :=
  (T.positive output x y w u).frame_central R hR i z hz hzR

/-- **O3 for the retained positive moving family, beyond the splice** (`s ≥ R/2 + 1`): the FIXED
certified transport of the sphere part of `u(· - R)` times a constant alignment. -/
theorem positive_frame_beyond (output : C(ChordInterval, Target))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (i : Bool ⊕ D)
    (z : Point) (hz : z ∈ S₀) (hzR : R / 2 + 1 ≤ z.1) :
    ((T.positive output x y w u).field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap ((T.positive output x y w u).Tu i).matrix (z.1 - R, z.2) *
        (T.positive output x y w u).rightAlign R hR i :=
  (T.positive output x y w u).frame_beyond R hR i z hz hzR

/-- **The retained negative moving frame matrix** is `movingAssemble` (identity on the planar factor,
read rotations on the sphere factors) of the spliced rotation matrices. -/
theorem negative_features_frame (input : C(ChordInterval, Target))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (q : Square) :
    (((T.negative input x y w u).frames R hR).features q).2.2.2.2 =
      movingAssemble (sphereCoords (w.map (mid, mid)))
        (((T.negative input x y w u).field R hR).matrixMap q) :=
  (T.negative input x y w u).features_frame R hR q

/-- **The retained positive moving frame matrix** is `movingAssemble` of the spliced rotation
matrices. -/
theorem positive_features_frame (output : C(ChordInterval, Target))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (q : Square) :
    (((T.positive output x y w u).frames R hR).features q).2.2.2.2 =
      movingAssemble (sphereCoords (w.map (mid, mid)))
        (((T.positive output x y w u).field R hR).matrixMap q) :=
  (T.positive output x y w u).features_frame R hR q

/-- **Native maps are smooth states in the retained negative moving sections** (`core_of_native`). -/
theorem negative_core_of_native (input : C(ChordInterval, Target))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R)
    (b : StripW1p δ ((T.negative input x y w u).frames R hR).planes 4)
    (hb : b ∈ ((T.negative input x y w u).frames R hR).tube.region)
    (v : ContinuationStrip K lower upper input y.val)
    (hv : ((T.negative input x y w u).frames R hR).tube.map b = v.map) :
    b ∈ ((T.negative input x y w u).frames R hR).tube.core :=
  ((T.negative input x y w u).frames R hR).core_of_native b hb v hv

/-- **Native maps are smooth states in the retained positive moving sections** (`core_of_native`). -/
theorem positive_core_of_native (output : C(ChordInterval, Target))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R)
    (b : StripW1p δ ((T.positive output x y w u).frames R hR).planes 4)
    (hb : b ∈ ((T.positive output x y w u).frames R hR).tube.region)
    (v : ContinuationStrip K lower upper y.val output)
    (hv : ((T.positive output x y w u).frames R hR).tube.map b = v.map) :
    b ∈ ((T.positive output x y w u).frames R hR).tube.core :=
  ((T.positive output x y w u).frames R hR).core_of_native b hb v hv

/-- **The retained negative moving ambient frame has a derivative bound fixed before `R`**
(`ambient_bound`). -/
theorem negative_ambient_bound (input : C(ChordInterval, Target))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (z : Point)
    (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (stripMap (movingAmbientFrame
      (planarGaugePullbackCenter W forward (negativeBreakingPreglue (Cm x) w u R))
      (((T.negative input x y w u).field R hR).ofEq
        (sphereCoordsC_pullback W forward _).symm)).matrix) S₀ z‖ ≤
      (T.negative input x y w u).ambientBound :=
  (T.negative input x y w u).ambient_bound R hR z hz

/-- **The retained positive moving ambient frame has a derivative bound fixed before `R`**
(`ambient_bound`). -/
theorem positive_ambient_bound (output : C(ChordInterval, Target))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (z : Point)
    (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (stripMap (movingAmbientFrame
      (planarGaugePullbackCenter W forward (positiveBreakingPreglue (Cp x) w u R))
      (((T.positive output x y w u).field R hR).ofEq
        (sphereCoordsC_pullback W forward _).symm)).matrix) S₀ z‖ ≤
      (T.positive output x y w u).ambientBound :=
  (T.positive output x y w u).ambient_bound R hR z hz

/-- **Boundary-compatible fibres of the retained negative moving sections, lower side**
(`lower_fibre`; the moving lower track at the source position). -/
theorem negative_lower_fibre (input : C(ChordInterval, Target))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (s : ℝ) (v : MFibre)
    (hp : v ∈ ((T.negative input x y w u).frames R hR).planes false s)
    (hv : v ∈ ball (0 : MFibre) (T.negative input x y w u).coefficients.radius) :
    ((T.negative input x y w u).frames R hR).tube.tube ((s, 0), v) ∈ lower (stripParameter s) :=
  ((T.negative input x y w u).frames R hR).lower_fibre s v hp hv

/-- **Boundary-compatible fibres of the retained negative moving sections, upper side**
(`upper_fibre`). -/
theorem negative_upper_fibre (input : C(ChordInterval, Target))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y) (R : ℝ) (hR : (T.negative input x y w u).start ≤ R) (s : ℝ) (v : MFibre)
    (hp : v ∈ ((T.negative input x y w u).frames R hR).planes true s)
    (hv : v ∈ ball (0 : MFibre) (T.negative input x y w u).coefficients.radius) :
    ((T.negative input x y w u).frames R hR).tube.tube ((s, 1), v) ∈ upper (stripParameter s) :=
  ((T.negative input x y w u).frames R hR).upper_fibre s v hp hv

/-- **Boundary-compatible fibres of the retained positive moving sections, lower side**
(`lower_fibre`; the moving lower track at the source position). -/
theorem positive_lower_fibre (output : C(ChordInterval, Target))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (s : ℝ) (v : MFibre)
    (hp : v ∈ ((T.positive output x y w u).frames R hR).planes false s)
    (hv : v ∈ ball (0 : MFibre) (T.positive output x y w u).coefficients.radius) :
    ((T.positive output x y w u).frames R hR).tube.tube ((s, 0), v) ∈ lower (stripParameter s) :=
  ((T.positive output x y w u).frames R hR).lower_fibre s v hp hv

/-- **Boundary-compatible fibres of the retained positive moving sections, upper side**
(`upper_fibre`). -/
theorem positive_upper_fibre (output : C(ChordInterval, Target))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x) (R : ℝ) (hR : (T.positive output x y w u).start ≤ R) (s : ℝ) (v : MFibre)
    (hp : v ∈ ((T.positive output x y w u).frames R hR).planes true s)
    (hv : v ∈ ball (0 : MFibre) (T.positive output x y w u).coefficients.radius) :
    ((T.positive output x y w u).frames R hR).tube.tube ((s, 1), v) ∈ upper (stripParameter s) :=
  ((T.positive output x y w u).frames R hR).upper_fibre s v hp hv

end RetainedMovingBreakingFrames

end RetainedMoving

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

/-- **Action `continuation-maps--breaking-uniform-frames`, strengthened form.** For every weight
`δ ≥ 0` and EVERY required selected continuation problem (all nine constructors of
`PaperContinuation`), every member of its stored family (the selected regular member included),
every negative and every positive matched breaking `(w, u)` carries an admissible retained family of
the compact class (eight constructors) or of the moving class (`selectedMoving`) about the literal
preglue family of `continuation-maps--breaking-preglue`, in exactly the coordinates of
`PaperBreakingPreglue`. No hypothesis beyond the parameters of `PaperContinuation` and `0 ≤ δ`. -/
theorem paperAdmissibleFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ problem :=
  paperAdmissibleFrames_of_moving hQ W hδ
    (fun s he p bCyl forward Kf ↦
      paperAdmissibleFrames_moving hQ W ordinaryAxes F aL hδ s he p bCyl forward Kf) problem

/-- **Action `continuation-maps--breaking-uniform-frames`.** For every weight `δ ≥ 0` and EVERY
required selected continuation problem (all nine constructors of `PaperContinuation`), every member of
its stored family (the selected regular member included), every negative and every positive matched
breaking `(w, u)` carries ONE retained family of boundary-compatible spatial tubes and framed physical
sections about the literal preglue family of `continuation-maps--breaking-preglue`, in exactly the
coordinates of `PaperBreakingPreglue`, with `K`'s full end paths and boundary tracks, the actual
branes, source `StripW1p δ planes 4` on the original `s`-coordinate, target `StripLp 4`, the physical
form `exp(δ|s|) · frame · K residual` on smooth states, the fixed readout over a fixed compact set of
actual frame features with its frame bound, the true first-jet background, `core_of_native`, and tube
radius, coefficient domain and maps and background set fixed before the neck length. No hypothesis
beyond the parameters of `PaperContinuation` and `0 ≤ δ`. -/
theorem paperBreakingFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperBreakingFrames hQ W ordinaryAxes F aL δ problem :=
  PaperAdmissibleFrames.toFrames hQ W ordinaryAxes F aL δ problem
    (paperAdmissibleFrames hQ W ordinaryAxes F aL hδ problem)

/-- **Same witnesses.** `PaperBreakingFrames.toPreglue` applied to `paperBreakingFrames`: the frames
statement at any weight `δ ≥ 0` gives back `PaperBreakingPreglue` for the same problem, in the same
coordinates. -/
theorem paperBreakingFrames_toPreglue (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperBreakingPreglue hQ W ordinaryAxes F aL problem :=
  PaperBreakingFrames.toPreglue hQ W ordinaryAxes F aL δ problem
    (paperBreakingFrames hQ W ordinaryAxes F aL hδ problem)

/-- **The retained data of one required problem**: for every member, ONE admissible family of the
STRENGTHENED type for every negative and every positive breaking (`RetainedCompactBreakingFrames` /
`RetainedMovingBreakingFrames`), with branch by branch EXACTLY the datum, tracks, branes, end data and
coordinates of `PaperBreakingFrames` (checked by `RetainedPaperFrames.toAdmissible` and
`RetainedPaperFrames.toFrames`). Per-`R` choice of the sections; no continuity in `R`. -/
def RetainedPaperFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) : Type :=
  match problem with
  | .ordinary Pm Pp s Kf => ∀ b,
      RetainedCompactBreakingFrames (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ edgeStage s) (fun _ ↦ B₀) (fun _ ↦ nativeStageBrane s) δ (Pm.data s) (Pp.data s)
        G.vertexConstraint (edgeStage s) G.vertexConstraint (edgeStage s)
        (stageCoordinates G φ Pm s) (stageCoordinates G φ Pp s)
  | .compactPhysical i Kf => ∀ b,
      RetainedCompactBreakingFrames (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y i).support) (fun _ ↦ B₀) (fun _ ↦ Y i) δ (Physical i) (Physical i)
        G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support
        (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
        (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
  | .compactFinal i Kf => ∀ b,
      RetainedCompactBreakingFrames (Kf.family.data b)
        (fun _ ↦ chordFinalLower (Physical i) G.vertexConstraint) (fun _ ↦ (Y i).support)
        (fun _ ↦ ContinuationWeight.chordFinalLowerBrane (Physical i) B₀) (fun _ ↦ Y i) δ
        (originalFinalData hRef Up hUp a i) (originalFinalData hRef Up hUp a i)
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
        (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
        (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
  | .ordinaryToIncoming Pord s Kf => ∀ b,
      RetainedCompactBreakingFrames (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Pord.data s) (Physical (s, false))
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
        (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))
  | .incomingToOrdinary Pord s Kf => ∀ b,
      RetainedCompactBreakingFrames (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Physical (s, false)) (Pord.data s)
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
  | .selectedCompact pminus pplus i Kf => ∀ b,
      RetainedCompactBreakingFrames (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y i).support) (fun _ ↦ B₀) (fun _ ↦ Y i) δ (Q.data pminus i) (Q.data pplus i)
        G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support
        (cylCompactCoordinates G φ hR small edge _ i (hQ pminus i).2.2.2.2.2.1)
        (cylCompactCoordinates G φ hR small edge _ i (hQ pplus i).2.2.2.2.2.1)
  | .ordinaryToSelectedIncoming Pord s p Kf => ∀ b,
      RetainedCompactBreakingFrames (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Pord.data s) (Q.data p (s, false))
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
        (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
  | .selectedIncomingToOrdinary Pord s p Kf => ∀ b,
      RetainedCompactBreakingFrames (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Q.data p (s, false)) (Pord.data s)
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
  | .selectedMoving s he p bCyl forward Kf => ∀ c,
      RetainedMovingBreakingFrames WB forward (Kf.family.data c)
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


/-- **The retained choice for one required problem**: for every member, both sides and every matched
pair, the ONE admissible family of the strengthened type selected (`retainedCompactBreakingFrames` /
`retainedMovingBreakingFrames`) from `paperAdmissibleFrames` at the weight `δ ≥ 0`. The selection
depends on neither proof (`hδ`, the statement), so it is the same family in every consumer
(continuity, inverse and nonlinear estimates); every retained property is a field of it. -/
def retainedPaperFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem :=
  match problem with
  | .ordinary Pm Pp s Kf => fun b ↦ retainedCompactBreakingFrames
      (paperAdmissibleFrames hQ W ordinaryAxes F aL hδ (.ordinary Pm Pp s Kf) b)
  | .compactPhysical i Kf => fun b ↦ retainedCompactBreakingFrames
      (paperAdmissibleFrames hQ W ordinaryAxes F aL hδ (.compactPhysical i Kf) b)
  | .compactFinal i Kf => fun b ↦ retainedCompactBreakingFrames
      (paperAdmissibleFrames hQ W ordinaryAxes F aL hδ (.compactFinal i Kf) b)
  | .ordinaryToIncoming Pord s Kf => fun b ↦ retainedCompactBreakingFrames
      (paperAdmissibleFrames hQ W ordinaryAxes F aL hδ (.ordinaryToIncoming Pord s Kf) b)
  | .incomingToOrdinary Pord s Kf => fun b ↦ retainedCompactBreakingFrames
      (paperAdmissibleFrames hQ W ordinaryAxes F aL hδ (.incomingToOrdinary Pord s Kf) b)
  | .selectedCompact pminus pplus i Kf => fun b ↦ retainedCompactBreakingFrames
      (paperAdmissibleFrames hQ W ordinaryAxes F aL hδ (.selectedCompact pminus pplus i Kf) b)
  | .ordinaryToSelectedIncoming Pord s p Kf => fun b ↦ retainedCompactBreakingFrames
      (paperAdmissibleFrames hQ W ordinaryAxes F aL hδ (.ordinaryToSelectedIncoming Pord s p Kf) b)
  | .selectedIncomingToOrdinary Pord s p Kf => fun b ↦ retainedCompactBreakingFrames
      (paperAdmissibleFrames hQ W ordinaryAxes F aL hδ (.selectedIncomingToOrdinary Pord s p Kf) b)
  | .selectedMoving s he p bCyl forward Kf => fun c ↦ retainedMovingBreakingFrames
      (paperAdmissibleFrames hQ W ordinaryAxes F aL hδ (.selectedMoving s he p bCyl forward Kf) c)

/-- **Same statement.** The retained data of a problem give back the strengthened statement
`PaperAdmissibleFrames` for that problem (a check that type-checks only because every branch of
`RetainedPaperFrames` has literally its datum, tracks, branes, end data and coordinates). -/
theorem RetainedPaperFrames.toAdmissible (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ problem := by
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b ↦ (T b).toFramesOf
  | compactPhysical i Kf => exact fun b ↦ (T b).toFramesOf
  | compactFinal i Kf => exact fun b ↦ (T b).toFramesOf
  | ordinaryToIncoming Pord s Kf => exact fun b ↦ (T b).toFramesOf
  | incomingToOrdinary Pord s Kf => exact fun b ↦ (T b).toFramesOf
  | selectedCompact pminus pplus i Kf => exact fun b ↦ (T b).toFramesOf
  | ordinaryToSelectedIncoming Pord s p Kf => exact fun b ↦ (T b).toFramesOf
  | selectedIncomingToOrdinary Pord s p Kf => exact fun b ↦ (T b).toFramesOf
  | selectedMoving s he p bCyl forward Kf => exact fun c ↦ (T c).toFramesOf

/-- **Same statement.** The retained data of a problem give back the recorded statement
`PaperBreakingFrames` for that problem. -/
theorem RetainedPaperFrames.toFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperBreakingFrames hQ W ordinaryAxes F aL δ problem :=
  PaperAdmissibleFrames.toFrames hQ W ordinaryAxes F aL δ problem
    (RetainedPaperFrames.toAdmissible hQ W ordinaryAxes F aL δ problem T)

/-- **The retained choice is about the published preglues.** `PaperBreakingFrames.toPreglue` applied
to the retained data of a problem gives `PaperBreakingPreglue` for that problem, in the same
coordinates. -/
theorem retainedPaperFrames_toPreglue (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperBreakingPreglue hQ W ordinaryAxes F aL problem :=
  PaperBreakingFrames.toPreglue hQ W ordinaryAxes F aL δ problem
    (RetainedPaperFrames.toFrames hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hδ problem))

end Paper

end JainFirst.Unconditional.ContinuationBreakingFrames
