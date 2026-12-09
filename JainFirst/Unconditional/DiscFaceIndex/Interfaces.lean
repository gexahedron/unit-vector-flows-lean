module

public import JainFirst.Pairwise.NativeSelectedStageRelativeIndex
public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.Floer.DiscPotential
public import JainFirst.Floer.V4.Cards.PotentialGeometry

/-!
# Minimal-disc smoothing index at a selected stage: statements (no proofs)

Blueprint action `local-index-gluing--disc-face-index` ("Compute the minimal-disc smoothing
index"): every genuine native smoothing at a required stationary-main Maslov-two disc face has
retained full strip Fredholm index two. Survey only; see
`research/agents/disc_face_index/survey/PLAN.md`.

For a member `P` of `OrdinaryStageFamily`, a weight `δ` with `StageWeight G φ P δ` and a stage
`s ≠ ∅`, the objects are:

* the face: one chord `z : mixedStageChord G (P.data s) s` (both ends equal, so the main is the
  actual stationary strip `chordStationaryStrip (P.data s) z : Strip (P.data s) z z`) and one
  element `a` of the original Maslov-two evaluation fibre at the start point of `z` on the vertex
  brane (lower side) or at its finish point on the stage brane (upper side). The fibre is taken
  for `potentialProductStructure` and the Maslov map `mixedStageDiscMaslov G φ none` resp.
  `mixedStageDiscMaslov G φ (some s)`: exactly the fibres covered by `round-minimal-disc-charts`
  (`GraphVertexDiscEndpointCoverage`, `GraphStageDiscEndpointCoverage`), and exactly the
  normalisation of the relative index formula of `local-index-gluing--proper-stage`.
* the retained full index of a strip `g : Strip (P.data s) z z`: the index of the derivative at
  zero of `(selectedSection G φ P hw hs g).chart.sectionMap`, as in `degree-energy-bound` and
  `local-index-gluing--proper-stage`.

There is no Lean object for "a genuine native smoothing supplied by the correction family"
(`face-pregluing`, `face-pregluing--disc-corrections` are Open and define nothing). The target is
therefore recorded for a supplied family `smoothing : T → Strip (P.data s) z z` (`DiscFaceIndexFor`)
together with the one geometric property of the family that the index computation needs
(`LowerDiscFaceSmoothingClass`, `UpperDiscFaceSmoothingClass`): the original integral class of
every smoothing is the stationary class plus the class of the attached disc. That property is not
supplied by any proved node.

Every `def … : Prop` here is a statement; nothing is proved in this file.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscFaceIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "𝔛" => TopCat.of (Dart E → UnitSphere)
local notation "K" s:max => stripLabels G.vertexConstraint (edgeStage s)

local instance discFaceIndexExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The original Maslov-two evaluation fibre on the vertex brane at the start point of `z`. -/
abbrev LowerFaceFibre {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    (z : mixedStageChord G A s) :=
  MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
    (mixedStageDiscMaslov G φ none) ⟨z.val chordStart, z.property.1⟩

/-- The original Maslov-two evaluation fibre on the stage brane at the finish point of `z`. -/
abbrev UpperFaceFibre {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    (z : mixedStageChord G A s) :=
  MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
    (mixedStageDiscMaslov G φ (some s)) ⟨z.val chordFinish, z.property.2.1⟩

/-- **Package A (provable now).** The retained full index of every stationary strip of every
stage `s ≠ ∅` is zero. The route of `surjective_linearization_of_not_nonstationary`
(`StageRegularity/Stationary/Main.lean:78`) conjugates the retained linearization to an invertible
constant end model; that proof currently exports only surjectivity. -/
def StationaryRetainedIndexZero : Prop :=
  ∀ (axes : Dt → Vec3) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ)
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s ≠ ∅)
    (i o : mixedStageChord G (P.data s) s) (u : Strip (P.data s) i o), ¬ u.Nonstationary →
      (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index = 0

/-- **Package B (provable now, the largest honest sub-result).** At a lower disc face, every
actual same-ended strip whose original class is the stationary class plus the class of the
attached Maslov-two vertex disc has retained full index two. -/
def LowerDiscFaceClassIndexTwo : Prop :=
  ∀ (axes : Dt → Vec3) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ)
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s ≠ ∅)
    (z : mixedStageChord G (P.data s) s) (a : LowerFaceFibre G φ z)
    (g : Strip (P.data s) z z),
    g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K s) false a.1.val →
    (fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index = 2

/-- **Package B, upper side.** The same at an upper (stage-brane) disc face. -/
def UpperDiscFaceClassIndexTwo : Prop :=
  ∀ (axes : Dt → Vec3) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ)
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s ≠ ∅)
    (z : mixedStageChord G (P.data s) s) (a : UpperFaceFibre G φ z)
    (g : Strip (P.data s) z z),
    g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K s) true a.1.val →
    (fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index = 2

/-- **The target at one face, for a supplied family.** Every member of the supplied family of
smoothings has retained full index two. The action asks this for the genuine smoothings of the
correction family of `face-pregluing--disc-corrections`, which has no Lean definition yet. -/
def DiscFaceIndexFor {axes : Dt → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : s ≠ ∅) {z : mixedStageChord G (P.data s) s} {T : Type}
    (smoothing : T → Strip (P.data s) z z) : Prop :=
  ∀ t, (fderiv ℝ (selectedSection G φ P hw hs (smoothing t)).chart.sectionMap 0).index = 2

/-- **Missing input (not supplied by any proved node).** The original class of every smoothing at
a lower face is the stationary class plus the class of the same attached vertex disc. -/
def LowerDiscFaceSmoothingClass {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {z : mixedStageChord G A s} {T : Type} (smoothing : T → Strip A z z)
    (a : LowerFaceFibre G φ z) : Prop :=
  ∀ t, (smoothing t).polygonClass = (chordStationaryStrip A z).polygonClass +
    PolygonClass.disc (X := 𝔛) (K s) false a.1.val

/-- **Missing input, upper side.** -/
def UpperDiscFaceSmoothingClass {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {z : mixedStageChord G A s} {T : Type} (smoothing : T → Strip A z z)
    (a : UpperFaceFibre G φ z) : Prop :=
  ∀ t, (smoothing t).polygonClass = (chordStationaryStrip A z).polygonClass +
    PolygonClass.disc (X := 𝔛) (K s) true a.1.val

end JainFirst.Unconditional.DiscFaceIndex
