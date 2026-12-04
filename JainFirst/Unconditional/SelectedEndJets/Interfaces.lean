module

public import JainFirst.Unconditional.SelectedWeight.Interfaces
public import JainFirst.NativeInterface.Ends
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Selected chord-end jets: statements (no proofs)

Blueprint action `mixed-regularity--selected-end-jets`: "Every actual native strip of every height
stage of P (every stage s ≠ ∅) has all-order exponential jets toward its original parametrized end
chords at a rate greater than the retained δ, common to each entire fixed-ended stratum."

`P` is any member of the class `OrdinaryStageFamily G φ a F aL` (node `ordinary-stage-data`); the
member is selected later, so every statement holds for **every** member. The retained weight is any
`δ` with `StageWeight G φ P δ` (node `mixed-regularity--selected-weight`), which holds for every
`δ` below the cap of the axes (`stageWeight_of_cap`).

For a chord pair `(i, o)` of a stage `s ≠ ∅` of `P` one rate `rate > δ` is chosen before the strip
(`PairEndJets`), and for that rate:

* `ChartEndJets`: at each end one chart centred at the end chord, chosen before the strip, in which
  every strip from `i` to `o`, straightened by the actual chord flow, has all derivatives of every
  order `k` bounded by `C · exp (-rate · |x|)` on a tail `x ≥ R` (input) or `x ≤ -R` (output);
  `C` and `R` depend on the strip and on `k`;
* `AmbientEndJets`: the same bounds for the difference between the strip and its original
  parametrized end chord in the ambient sphere-product inclusion (the premise `hEnd` of the
  translation-orbit consumers);
* `NativeEndJets`: the native predicate `NativeInterface.ExponentialChordAsymptotics`.

At the full stage with disjoint final supports there are no chords, so the statement for every
`s ≠ ∅` is the statement for the height stages. The base stage `∅` is not included (the retained
weight and the round ends exist only for `s ≠ ∅`).

Every `def … : Prop` is a statement; the proofs are in `Main.lean`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.SelectedEndJets

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "W" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "ι" => sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sq" => Set.prod (univ : Set ℝ) Width
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

/-! ## Jets of one chord pair at one rate -/

/-- All-order jets in charts chosen before the strip. At each end (`out = false`: the input `i`,
tail `x → +∞`; `out = true`: the output `o`, tail `x → -∞`) there is one chart centred at the start
point of the end chord such that every strip from `i` to `o`, straightened by the actual chord flow,
has its `k`-th within-derivative on the closed strip bounded by `C · exp (-rate · |x|)` for
`|x| ≥ R` on that tail. `C` and `R` may depend on the strip and on `k`. -/
def ChartEndJets (A : StripData σ) (s : Finset E) (i o : mixedStageChord G A s) (rate : ℝ) :
    Prop :=
  ∀ out : Bool, ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Pt W ∞,
    (if out then o else i).val chordStart ∈ ψ.source ∧
    ψ ((if out then o else i).val chordStart) = 0 ∧
    ∀ (u : Strip A i o) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ x t, t ∈ Width →
      (if out then x ≤ -R else R ≤ x) →
      ‖iteratedFDerivWithin ℝ k (ψ ∘ (v u)) Sq (x, t)‖ ≤ C * Real.exp (-rate * |x|)

/-- All-order jets toward the original parametrized end chords in the ambient sphere-product
inclusion: for every strip from `i` to `o`, every end and every order `k`, the `k`-th
within-derivative of `ι ∘ u - ι ∘ (end chord)` on the closed strip is bounded by
`C · exp (-rate · |x|)` on the tail. This is the premise `hEnd` of
`exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets` and
`mixedStageCompatibleCoreTranslationSliceAt_of_fredholm_and_ambientChordJets`. -/
def AmbientEndJets (A : StripData σ) (s : Finset E) (i o : mixedStageChord G A s) (rate : ℝ) :
    Prop :=
  ∀ (u : Strip A i o) (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ x t, t ∈ Width →
    (if out then x ≤ -R else R ≤ x) →
    ‖iteratedFDerivWithin ℝ k (fun z : ℝ × ℝ ↦ ι (stripMap u.map z) -
      ι ((if out then o else i).val (chordParameter z.2))) Floer.closedStrip (x, t)‖ ≤
      C * Real.exp (-rate * |x|)

/-- The native predicate: every strip from `i` to `o` has exponential chord asymptotics of all
orders at `rate`, in every ambient chart, toward its original parametrized end chords. -/
def NativeEndJets (A : StripData σ) (s : Finset E) (i o : mixedStageChord G A s) (rate : ℝ) :
    Prop :=
  ∀ u : Strip A i o, NativeInterface.ExponentialChordAsymptotics A u rate

/-! ## The action -/

/-- The chord pair `(i, o)` of the stage `s` of the member `P` has end jets at one rate strictly
above `δ`, chosen before the strip and common to all strips from `i` to `o`, in the three forms
above. -/
def PairEndJets {a : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ)
    (s : Finset E) (i o : mixedStageChord G (P.data s) s) : Prop :=
  ∃ rate : ℝ, 0 < rate ∧ δ < rate ∧ ChartEndJets G (P.data s) s i o rate ∧
    AmbientEndJets G (P.data s) s i o rate ∧ NativeEndJets G (P.data s) s i o rate

/-- Every chord pair of every stage `s ≠ ∅` of the member `P` has end jets above `δ`. -/
def MemberEndJets {a : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ) :
    Prop :=
  ∀ s : Finset E, s ≠ ∅ → ∀ i o : mixedStageChord G (P.data s) s, PairEndJets G φ P δ s i o

/-- Action `mixed-regularity--selected-end-jets`: for every member of every class and every
retained weight of that member, the member has end jets above the weight at every stage
`s ≠ ∅`. -/
def SelectedEndJetsAction : Prop :=
  ∀ (a : D → Vec3) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ),
    StageWeight G φ P δ → MemberEndJets G φ P δ

/-- From the cap: for generic axes there is a cap `ε` such that every `δ ∈ (0, ε)` is the weight of
every member of every class over the axes and every such member has end jets above `δ`. -/
def EndJetsBelowCap : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∃ ε : ℝ, HeightWeightCap G φ a ε ∧
    ∀ δ : ℝ, 0 < δ → δ < ε →
      ∀ {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
        (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL),
        StageWeight G φ P δ ∧ MemberEndJets G φ P δ

/-- The order of choices: axes `a` → cap `ε` → local selection at the cap (weight `δ < ε` and
packet `F`, `aL` with the selector's whole conclusion `R`, as in `SelectedWeightOrder`) → every
member `P` → every stage `s ≠ ∅` → every chord pair → one rate above `δ` → every strip. -/
def EndJetsOrder : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∃ ε : ℝ, HeightWeightCap G φ a ε ∧
    ∀ {εL : ℝ} (R : ℝ → ℝ → TrineAmbient.TrineKleinHilbertHeightFamily εL →
        JainFirst.Analysis.HilbertParameters → Prop),
      (∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
          (aL : JainFirst.Analysis.HilbertParameters), R rate δ F aL) →
      ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < ε ∧
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
          (aL : JainFirst.Analysis.HilbertParameters),
          R rate δ F aL ∧ ∀ P : OrdinaryStageFamily G φ a F aL,
            StageWeight G φ P δ ∧ MemberEndJets G φ P δ

end JainFirst.Unconditional.SelectedEndJets
