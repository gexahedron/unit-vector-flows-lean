module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Interfaces
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport

/-!
# Uniform frames of the literal preglue family: statements

Blueprint action `strip-gluing--stage-uniform-frames` ("Frame the restored preglues uniformly in the
neck length"), frozen as `Nonlinear.FramedRestoredPreglueExists` and reduced there to the package
statements `Nonlinear.UniformPreglueJets` (this file and `Assembly.lean`) and
`Nonlinear.UniformFramedCoefficientSections` (folder `Sections/`).

## The construction (plan `research/agents/stage_gluing/frames/sfa/PLAN.md`)

Fix a stage `s`, a chord triple, a matching broken pair `(u, v)`, axes `a` whose round Hamiltonian
is the stage Hamiltonian, and rotation transports `Tu`, `Tv` of the two straightened strips
`ũ := (ofStrip u).straightened a`, `ṽ := (ofStrip v).straightened a` with bounded true jets. The
straightened literal preglue `U_R` equals `ũ(· + R)` on `s ≤ -1` and `ṽ(· - R)` on `s ≥ 1`
(`preglue_straightened_left/right`, every stage). Its transport is, per dart,

`T_R(q) = Frame(U_R(q), g_R(q)) · Frame(c, f₀)ᵀ · Π_R`,

where `c = middle.val chordStart` (the straightened middle chord), `f₀ ⊥ c` a fixed unit vector,
`Π_R = spherePairRotationMatrix (U_R(mid)) c`, `Frame(x, y) = [x | y | x ⨯₃ y]`, and `g_R` is the
normalized tangent projection of `(1 - β) Tu(· + R) Euᵀ f₀ + β Tv(· - R) Evᵀ f₀` with a fixed cutoff
`β` (`0` on `s ≤ -1`, `1` on `s ≥ 1`) and the constant end matrices `Eu = Tu(+∞)`, `Ev = Tv(-∞)`.
Off the window `|s| ≤ 1` the formula is exactly `Tu(· + R) · (Euᵀ Π_R)` resp.
`Tv(· - R) · (Evᵀ Π_R)`; on the window the denominators are bounded below and every first
derivative is bounded by those of `U_R`, `Tu`, `Tv` and `β`, uniformly in `R`.

## Packages

* **N0a** (stage-dependent analysis of the literal preglue): `PreglueNeckControl` (uniform `C¹`
  bound and convergence to `c` of the straightened literal preglue on the window `|s| ≤ 1`), stage
  form `UniformPreglueNeckControl`; and `FixedStripFrames` (certified transports of the fixed
  strips with bounded true jet).
* **N0b** (stage-independent construction): `SplicedPreglueFrames`: neck control and any two
  transports of the fixed strips with bounded jets give a `PreglueFrameFamily`.
* **Exported record** `PreglueFrameFamily u v a Tu Tv`: the literal preglue map and certificate for
  every `R ≥ start`, the spliced transport, its alignments and its clauses; stage form
  `UniformPreglueFrames`.
* **N0c strengthening for later actions**: `RetainedFramedCoefficientSections` (the frozen N0c with
  the axes and the transport of the restored preglue retained); it implies the frozen
  `UniformFramedCoefficientSections` (`uniformFramedCoefficientSections_of_retained`).

The only proved statements here are `eventually_exists_originalConstruction`,
`exists_stageAxes` and `uniformFramedCoefficientSections_of_retained`; the assemblies are in
`Assembly.lean`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Nonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-! ## The literal preglue exists for all large necks, at every stage -/

/-- The literal original construction (chart preglue at a height stage, vertex packet at the base
stage) exists for all sufficiently large necks. Only proved inputs are used
(`eventually_selectedPhysicalPreglue`, `eventually_basePregluePacket`). -/
theorem eventually_exists_originalConstruction {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    ∀ᶠ R : ℝ in atTop, ∃ m : C(ChordInterval × ChordInterval, Dart E → UnitSphere),
      OriginalConstruction G φ P s input middle output u v R m := by
  by_cases hs : s = ∅
  · subst hs
    filter_upwards [eventually_basePregluePacket G φ P input middle output u v] with R hR
    obtain ⟨B⟩ := hR
    exact ⟨B.map, .base B⟩
  · filter_upwards [eventually_selectedPhysicalPreglue G φ P hs input middle output u v]
      with R hR
    obtain ⟨m, hm⟩ := hR
    exact ⟨m, .height hs hm⟩

/-- Axes whose round Hamiltonian is the stage Hamiltonian exist at every stage carrying a chord:
the member's axes at a height stage (`P.height`), `baseAxes` at the base stage (`base_height`). -/
theorem exists_stageAxes {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (middle : mixedStageChord G (P.data s) s) :
    ∃ a : Dart E → Vec3, (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian := by
  by_cases hs : s = ∅
  · subst hs
    exact ⟨baseAxes G φ ε, base_height G φ P⟩
  · exact ⟨axes, P.height s (heightStage_of_chord G φ P hs middle)⟩

/-! ## N0a: the literal preglue on the neck window, and the fixed strips -/

/-- **N0a, part 1 (per pair).** Uniform `C¹` control of the straightened literal preglue on the
closed neck window `{z ∈ closedStrip | |z.1| ≤ 1}`: for every certificate of the original
construction at every large neck,

* the first derivative (within the closed strip) of the raw straightened preglue
  `w ↦ (d ↦ ofLp (U_R w d))` — exactly the position slot of the true jet — is bounded by one
  constant `Λ₁` chosen before the neck length;
* the straightened preglue converges, uniformly on the window, to the straightened middle chord
  point `middle.val chordStart`.

Outside the window the straightened preglue is a translate of a fixed straightened strip
(`preglue_straightened_left/right`), so nothing is asked there. -/
def PreglueNeckControl {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (a : Dart E → Vec3) : Prop :=
  (∃ Λ₁ : ℝ, ∀ᶠ R : ℝ in atTop,
    ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
      (h : OriginalConstruction G φ P s input middle output u v R m),
      ∀ z ∈ Floer.closedStrip, |z.1| ≤ 1 →
        ‖fderivWithin ℝ (fun w : ℝ × ℝ ↦ fun d : Dart E ↦ WithLp.ofLp
            (stripMap ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a) w d : Vec3))
          Floer.closedStrip z‖ ≤ Λ₁) ∧
  ∀ η > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
    ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
      (h : OriginalConstruction G φ P s input middle output u v R m),
      ∀ z ∈ Floer.closedStrip, |z.1| ≤ 1 →
        dist (stripMap ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a) z)
          (middle.val chordStart) ≤ η

/-- **N0a, part 1 (stage form).** Neck control for every member with its weight, every stage (the
base stage included), every chord triple, every matching pair and all axes with the stage
Hamiltonian. Height stages: `exists_weightedPhysicalPreglue` (`stripMap m = chordFlowChartTube η` on
the buffer `|s| ≤ 2`, `‖η‖ + ‖Dη‖ ≤ C e^{-κR}` on the window) and `eventually_chordFlowPreglue_coordinate_buffer`.
Base stage: `BasePregluePacket.map_formula`, the same facts for the local preglues in the vertex
charts `baseChart`, and `base_chordFlow_local`. -/
def UniformPreglueNeckControl {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
      (a : Dart E → Vec3),
      (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
      PreglueNeckControl G φ P s input middle output u v a

/-- The true jet of a fixed strip `w` (its straightened core in the transport `T`) is bounded by `Λ`
on the closed strip. -/
def StripFrameJetBound {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {i o : mixedStageChord G A stage} (w : Strip A i o) (a : Dart E → Vec3)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
    (Λ : ℝ) : Prop :=
  ∀ z ∈ Floer.closedStrip,
    ‖mixedStageCompatibleCoreSpatialJetAt G a (MixedStageCompatibleCoreMap.ofStrip G w) T z‖ ≤ Λ

/-- **N0a, part 2 (fixed strips).** Every strip of every stage has a certified rotation transport of
its straightened core whose true jet is bounded on the closed strip
(`exists_stripProductTransport_certified`, `exists_jetBackground_of_raw_tails`; raw tail decay from
`StageWeight` at height stages, from the local strips at the base stage). No neck parameter occurs. -/
def FixedStripFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (i o : mixedStageChord G (P.data s) s) (w : Strip (P.data s) i o)
      (a : Dart E → Vec3),
      (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
      ∃ (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
        (Λ : ℝ),
        (∀ d : Dart E, SphereStripCertifiedTails
          (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) d)
          (T.coords d).matrix) ∧
        StripFrameJetBound G w a T Λ

/-! ## The exported record: the spliced transport family -/

/-- **The retained family (output of N0b).** For the broken pair `(u, v)`, axes `a` and fixed
transports `Tu`, `Tv` of the two straightened strips: from the neck length `start` on, the literal
preglue `map R` with its original-construction certificate, and a rotation transport `transport R`
of its straightened core such that

* `jet_le`: the true jet is bounded by `bound` on the closed strip (the shape of
  `Nonlinear.UniformPreglueJets` and of the hypothesis of `Nonlinear.UniformFramedCoefficientSections`);
* `left_eq` / `right_eq` (spliced form): off the fixed window, i.e. on `s ≤ -1` resp. `s ≥ 1`, the
  transport is the translated fixed transport `Tu(· + R)` resp. `Tv(· - R)` times a constant
  alignment `leftAlign R`, `rightAlign R ∈ SO(3)` (per dart);
* `rightAlign_eq`: the right alignment is the left one carried through the two constant end
  matrices `Eu = Tu(chordFinish, ·)`, `Ev = Tv(chordStart, ·)`: `rightAlign = Evᵀ Eu leftAlign`;
* `leftAlign_tendsto`: `leftAlign R → Euᵀ` as `R → ∞` (so `Eu · leftAlign R → 1`);
* `window_tendsto`: on the window `|s| ≤ 1` the transport converges uniformly to the identity.

The exterior patches `s < -R/16`, `s > R/16` of `RightInverse.SplicedFrameData` lie in `s ≤ -1`,
`s ≥ 1` for `R ≥ 16`. -/
structure PreglueFrameFamily {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (a : Dart E → Vec3)
    (Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a))
    (Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a)) where
  /-- The neck length from which the family is defined. -/
  start : ℝ
  /-- The jet bound, fixed before the neck length. -/
  bound : ℝ
  /-- The literal preglue (meaningful for `R ≥ start`). -/
  map : ℝ → C(ChordInterval × ChordInterval, Dart E → UnitSphere)
  /-- Its original-construction certificate. -/
  construction : ∀ R : ℝ, start ≤ R → OriginalConstruction G φ P s input middle output u v R (map R)
  /-- The spliced rotation transport of its straightened core. -/
  transport : ∀ (R : ℝ) (hR : start ≤ R), StripProductTransport
    ((FullPhysicalPreglue.core G ((construction R hR).physical G φ P)).straightened a)
  /-- The left alignment (per dart). -/
  leftAlign : ℝ → Dart E → Matrix (Fin 3) (Fin 3) ℝ
  /-- The right alignment (per dart). -/
  rightAlign : ℝ → Dart E → Matrix (Fin 3) (Fin 3) ℝ
  /-- The true jet is bounded uniformly in the neck length. -/
  jet_le : ∀ (R : ℝ) (hR : start ≤ R), ∀ z ∈ Floer.closedStrip,
    ‖mixedStageCompatibleCoreSpatialJetAt G a
      (FullPhysicalPreglue.core G ((construction R hR).physical G φ P)) (transport R hR) z‖ ≤ bound
  /-- The left alignments are rotations. -/
  leftAlign_mem : ∀ (R : ℝ) (d : Dart E), start ≤ R →
    leftAlign R d ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  /-- The right alignment is the left one carried through the two constant end matrices. -/
  rightAlign_eq : ∀ (R : ℝ) (d : Dart E), start ≤ R →
    rightAlign R d = Matrix.transpose ((Tv.coords d).matrix (chordStart, stripTransportMidpoint)) *
      (Tu.coords d).matrix (chordFinish, stripTransportMidpoint) * leftAlign R d
  /-- Left of the window the transport is the translated left transport times the alignment. -/
  left_eq : ∀ (R : ℝ) (hR : start ≤ R) (d : Dart E), ∀ z ∈ Floer.closedStrip, z.1 ≤ -1 →
    stripMap ((transport R hR).coords d).matrix z =
      stripMap (Tu.coords d).matrix (z.1 + R, z.2) * leftAlign R d
  /-- Right of the window the transport is the translated right transport times the alignment. -/
  right_eq : ∀ (R : ℝ) (hR : start ≤ R) (d : Dart E), ∀ z ∈ Floer.closedStrip, 1 ≤ z.1 →
    stripMap ((transport R hR).coords d).matrix z =
      stripMap (Tv.coords d).matrix (z.1 - R, z.2) * rightAlign R d
  /-- The left alignment converges to the inverse of the left end matrix. -/
  leftAlign_tendsto : ∀ d : Dart E, Tendsto (fun R ↦ leftAlign R d) atTop
    (𝓝 (Matrix.transpose ((Tu.coords d).matrix (chordFinish, stripTransportMidpoint))))
  /-- On the window the transport converges uniformly to the identity. -/
  window_tendsto : ∀ η > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ (hR : start ≤ R) (d : Dart E),
    ∀ z ∈ Floer.closedStrip, |z.1| ≤ 1 →
      ‖stripMap ((transport R hR).coords d).matrix z - 1‖ ≤ η

/-- **N0b.** The spliced transport family: for a broken pair with neck control (N0a) and any two
rotation transports of the straightened fixed strips with bounded true jets, the family exists.
Stage-independent: no weight, regularity or chart premise; the base stage is included. The fixed
transports are arbitrary rotation transports with bounded true jets. The retained family
`retainedFrames` (`Retained.lean`, `Main.lean`) uses certified transports chosen with it; later
actions build their exterior models on those transports, or re-bind all consumers together to a
family built from other transports. -/
def SplicedPreglueFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (a : Dart E → Vec3),
    (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
    PreglueNeckControl G φ P s input middle output u v a →
    ∀ (Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a))
      (Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a))
      (Λu Λv : ℝ), StripFrameJetBound G u a Tu Λu → StripFrameJetBound G v a Tv Λv →
      Nonempty (PreglueFrameFamily u v a Tu Tv)

/-- **Exported statement.** Every broken pair of every stage of every member with its weight carries
a spliced transport family, for axes with the stage Hamiltonian and certified transports of the two
fixed strips. Later actions use the retained family `retainedFrames` (`Main.lean`), which contains
one such `PreglueFrameFamily`. -/
def UniformPreglueFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ (a : Dart E → Vec3)
        (Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a))
        (Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a)),
        (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian ∧
        (∀ d : Dart E, SphereStripCertifiedTails
          (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a) d)
          (Tu.coords d).matrix) ∧
        (∀ d : Dart E, SphereStripCertifiedTails
          (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a) d)
          (Tv.coords d).matrix) ∧
        Nonempty (PreglueFrameFamily u v a Tu Tv)

/-! ## N0c with the transport retained -/

/-- **N0c, retained form.** The frozen `UniformFramedCoefficientSections` with the restored
preglue's transport retained: its transport has the matrices of the given `T` (its auxiliary axes
are `a` by `UniformlyFramed`). The section package's sharper lemma (restored preglue built on the given
certificate, axes and transport) gives this form; later actions (the uniform right inverse) need it
to use the spliced form of `T` on the restored equation. -/
def RetainedFramedCoefficientSections {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (a : Dart E → Vec3) (Λ : ℝ),
      (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
      ∃ r₀ > (0 : ℝ),
        ∀ (input middle output : mixedStageChord G (P.data s) s)
          (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) (R : ℝ)
          (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
          (h : OriginalConstruction G φ P s input middle output u v R m)
          (T : StripProductTransport ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a)),
          (∀ z ∈ Floer.closedStrip,
            ‖mixedStageCompatibleCoreSpatialJetAt G a
              (FullPhysicalPreglue.core G (h.physical G φ P)) T z‖ ≤ Λ) →
          ∃ B : RestoredPreglue G φ P u v R δ, B.map = m ∧
            (∀ (d : Dart E) (q : ChordInterval × ChordInterval),
              (B.transport.coords d).matrix q = (T.coords d).matrix q) ∧
            UniformlyFramed G φ a Λ r₀ B

/-- The retained form implies the frozen package statement. -/
theorem uniformFramedCoefficientSections_of_retained {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (h : RetainedFramedCoefficientSections G φ) : UniformFramedCoefficientSections G φ := by
  intro axes ε F aL P δ hw s a Λ hH
  obtain ⟨r₀, hr₀, hB⟩ := h P hw s a Λ hH
  refine ⟨r₀, hr₀, fun input middle output u v R m hm T hT ↦ ?_⟩
  obtain ⟨B, hMap, -, hFramed⟩ := hB input middle output u v R m hm T hT
  exact ⟨B, hMap, hFramed⟩

end JainFirst.Unconditional.StageGluing.Frames
