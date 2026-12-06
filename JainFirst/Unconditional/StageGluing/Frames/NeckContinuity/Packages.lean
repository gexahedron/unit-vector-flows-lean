module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Interfaces
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Main

/-!
# Neck continuity of the retained frames: package statements (B0, N1–N5a)

Acceptance statements of the proof packages of `ExistsNeckContinuousRetainedFrames`
(`Interfaces.lean`), plan `research/agents/stage_gluing/neck_continuity/PLAN.md` §6. Statements only;
the texts are those of the architect's typechecked scratch
`research/agents/stage_gluing/neck_continuity/scratch/B0aPackages.lean`.

| package | statement | consumed by |
|---|---|---|
| N1  | `OriginalConstructionUnique`        | none (proved in `Unique.lean`; N3 holds for every ray of certificates) |
| N2  | `SplicedFormula`, `ExistsSplicedFormulaFamily` | N4, N5, N6 |
| N3a | `LiteralPreglueJointlySmooth`       | N3 (window part), N5 (middle band) |
| N3  | `OriginalConstructionContinuous`    | N4 (hypothesis `map`), N6 (clause `map`) |
| N4  | `SplicedMatricesContinuous`         | N6 (clauses `matrix`, `leftAlign`, `rightAlign`), N5 (alignments) |
| N5a | `FixedJetTranslationContinuous`     | N5 (exterior parts) |
| N5  | `SplicedJetsContinuous` (`familyJet`) | N6 (clause `jet`) |

N6 is the checked implication `Assembly.lean`: N2, N3, N4, N5 give
`ExistsNeckContinuousRetainedFrames G φ`, closed in `Main.lean`. This module does not import
`Frames.Main`, which imports the closing theorem for the re-choice of `retainedFrames`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- **N1.** The literal preglue of the original construction is unique at every neck (height
stages: `PhysicalPreglue` pins `stripMap m = chordFlowChartPreglue …` on the closed strip; base stage:
`BasePregluePacket.map_formula`; both determine the compactified map by density).

Proved in `Unique.lean` (`originalConstructionUnique`) and used by no other package: N3 is stated and
proved for every ray of certificates, since the explicit formulas hold for every certificate. -/
def OriginalConstructionUnique {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R : ℝ}
    {m m' : C(ChordInterval × ChordInterval, Dart E → UnitSphere)},
    OriginalConstruction G φ P s input middle output u v R m →
      OriginalConstruction G φ P s input middle output u v R m' → m = m'

/-- **N3.** From some neck `N₀` on, every ray of literal preglues is continuous in the neck
(compact-open topology on the compactified square).

Proof route: the exterior translation formula with the joint continuity of `lengthShift`, and N3a on
the window; both hold for every certificate, so N1 is not needed. Consumed by N4 (its hypothesis on the map) and by N6 (clause `map` of
`NeckContinuousFrames`). -/
def OriginalConstructionContinuous {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
    ∃ N₀ : ℝ, ∀ (N : ℝ), N₀ ≤ N → ∀ (m : ℝ → C(ChordInterval × ChordInterval, Dart E → UnitSphere)),
      (∀ R : ℝ, N ≤ R → OriginalConstruction G φ P s input middle output u v R (m R)) →
        Continuous fun R : Ici N ↦ m R.val

section Spliced

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {a : Dart E → Vec3}

/-- **N2 (formula clauses).** The family is the explicit splice: the splice is well defined at every
neck of the ray, the transport matrices are those of `Transport.splicedTransport`, and the left
alignment is `(endLeft Tu)ᵀ · Π_R` with `Π_R = spherePairRotationMatrix (U_R(½,½)) c`.

Produced by N2 (`ExistsSplicedFormulaFamily`); hypothesis of N4 and N5. -/
def SplicedFormula (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian)
    {Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a)}
    {Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a)}
    (W : PreglueFrameFamily u v a Tu Tv) : Prop :=
  ∃ hgood : ∀ (R : ℝ) (hR : W.start ≤ R),
      Transport.AllGood Tu Tv ((W.construction R hR).physical G φ P),
    (∀ (R : ℝ) (hR : W.start ≤ R) (d : Dart E),
      ((W.transport R hR).coords d).matrix =
        ((Transport.splicedTransport hH Tu Tv ((W.construction R hR).physical G φ P)
          (hgood R hR)).coords d).matrix) ∧
    ∀ (R : ℝ) (hR : W.start ≤ R) (d : Dart E),
      W.leftAlign R d = Matrix.transpose (Transport.endLeft (Tu.coords d)) *
        (Transport.spliceDataAt G a ((W.construction R hR).physical G φ P) d).align
          (middle.val chordStart d)

/-- The true jet of a frame family at a neck of its ray (same object as `neckJet` for a retained
family whose frame family is `W` and whose axes are `a`). Used in N5. -/
abbrev familyJet {Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a)}
    {Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a)}
    (W : PreglueFrameFamily u v a Tu Tv) (R : Ici W.start) (z : ℝ × ℝ) :
    RoundGraphSpatialJetFeatures E :=
  mixedStageCompatibleCoreSpatialJetAt G a
    (FullPhysicalPreglue.core G ((W.construction R.val R.property).physical G φ P))
    (W.transport R.val R.property) z

end Spliced

/-- **N2 (existence).** Strengthening of `Transport.splicedPreglueFrames` that keeps its explicit
witness: neck control and two transports with bounded jets give, from any prescribed neck `N₀` on, a
family with `SplicedFormula`.

Consumed by N6, which chooses `N₀` above the thresholds of N3 and N5. -/
def ExistsSplicedFormulaFamily {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (a : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian),
    PreglueNeckControl G φ P s input middle output u v a →
    ∀ (Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a))
      (Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a))
      (Λu Λv : ℝ), StripFrameJetBound G u a Tu Λu → StripFrameJetBound G v a Tv Λv →
      ∀ N₀ : ℝ, ∃ W : PreglueFrameFamily u v a Tu Tv, N₀ ≤ W.start ∧ SplicedFormula hH W

/-- **N4.** For a family with the spliced formula and a continuous literal preglue, the transport
matrices and both alignments are continuous on the neck ray.

Proof route: continuity of straightening in `C(Square, ·)`, `spliceFrame` on `spliceOpen` (`Good`),
`spherePairRotationMatrix` off the antipode (`Good`, second clause), `continuous_lengthShift`;
`rightAlign` by `rightAlign_eq`. Consumed by N6 (clauses `matrix`, `leftAlign`, `rightAlign`) and by
N5 (alignments in the exterior parts). -/
def SplicedMatricesContinuous {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {a : Dart E → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian)
    {Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a)}
    {Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a)}
    (W : PreglueFrameFamily u v a Tu Tv), SplicedFormula hH W →
    (Continuous fun R : Ici W.start ↦ W.map R.val) →
      (∀ d : Dart E, Continuous fun R : Ici W.start ↦ ((W.transport R.val R.property).coords d).matrix) ∧
      (∀ d : Dart E, Continuous fun R : Ici W.start ↦ W.leftAlign R.val d) ∧
      (∀ d : Dart E, Continuous fun R : Ici W.start ↦ W.rightAlign R.val d)

/-- **N5.** For a family with the spliced formula over certified transports of the two fixed strips
of a pair of the class (weight `δ`), starting after a threshold `N₀` of the pair, the true jets
converge uniformly on the closed strip at every base neck.

Proof route: cover the closed strip by `s < -1`, `|s| ≤ 2`, `s > 1`; exteriors by N5a and the
alignments (N4), the middle band by joint `C¹` of the explicit formulas (N3a, `spliceFrame`) on compact
sets. Consumed by N6 (clause `jet`). -/
def SplicedJetsContinuous {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ {s : Finset E} {input middle output : mixedStageChord G (P.data s) s}
      {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {a : Dart E → Vec3}
      (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian)
      {Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a)}
      {Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a)},
      (∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a) d)
        (Tu.coords d).matrix) →
      (∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a) d)
        (Tv.coords d).matrix) →
      ∃ N₀ : ℝ, ∀ (W : PreglueFrameFamily u v a Tu Tv), N₀ ≤ W.start → SplicedFormula hH W →
        ∀ R₀ : Ici W.start,
          TendstoUniformlyOn (fun R : Ici W.start ↦ familyJet W R) (familyJet W R₀) (𝓝 R₀)
            Floer.closedStrip

/-- **N3a (shared lemma).** On the middle band `|s| ≤ 2` the raw straightened literal preglue is one
jointly smooth function of the neck length and the strip point (height stages: the chart blend
`chordFlowChartPreglue` of the selected chart; base stage: the vertex assembly of the local chart
blends, `basePreglueFormula`).

Consumed by N3 (window part of the map) and by N5 (middle band of the jets). -/
def LiteralPreglueJointlySmooth {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (a : Dart E → Vec3), (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
    ∃ N : ℝ, ∃ Φ : ℝ × (ℝ × ℝ) → (Dart E → Fin 3 → ℝ),
      ContDiffOn ℝ ∞ Φ (Ici N ×ˢ {z : ℝ × ℝ | z ∈ Floer.closedStrip ∧ |z.1| ≤ 2}) ∧
      ∀ (R : ℝ), N ≤ R → ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
        (h : OriginalConstruction G φ P s input middle output u v R m),
        ∀ z ∈ Floer.closedStrip, |z.1| ≤ 2 →
          Transport.rawMap G a (FullPhysicalPreglue.core G (h.physical G φ P)) z = Φ (R, z)

/-- **N5a (shared lemma).** The true jet of a fixed straightened strip of the class in a certified
transport is uniformly continuous under longitudinal translation on the closed strip (its value and
first-derivative slots have limits at both ends: raw `C¹` tail decay of the strip, certified tails of
the transport).

Consumed by N5 (exterior parts `s < -1`, `s > 1`, where the jet is the translated fixed jet times the
alignment). -/
def FixedJetTranslationContinuous {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (i o : mixedStageChord G (P.data s) s) (w : Strip (P.data s) i o)
      (a : Dart E → Vec3), (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
      ∀ T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a),
        (∀ d : Dart E, SphereStripCertifiedTails
          (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) d)
          (T.coords d).matrix) →
        ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
          ‖mixedStageCompatibleCoreSpatialJetAt G a (MixedStageCompatibleCoreMap.ofStrip G w) T
              (z + (r, 0)) -
            mixedStageCompatibleCoreSpatialJetAt G a (MixedStageCompatibleCoreMap.ofStrip G w) T z‖ ≤ η

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
