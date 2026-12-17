module

public import JainFirst.Unconditional.OrdinaryStage.Interfaces
public import JainFirst.Pairwise.MixedStageCompatibleCoreFredholm
public import JainFirst.Pairwise.MixedStageEndWeights

/-!
# Selected-stage analysis weight: statements (no proofs)

Blueprint action `mixed-regularity--selected-weight`: "Choose one positive weight δ admissible for
every full original chord pair of the same selected ordinary-stage family P."

The family is a member of the class `OrdinaryStageFamily G φ a F aL` of node `ordinary-stage-data`;
the member is chosen only later (node `mixed-regularity`, inside the class), so every statement here
holds for **every** member. A member has three kinds of stages.

* Height stages (`HeightStage G s`): the common height Hamiltonian of `mixedStageRoundData a` and the
  round structure near every chord graph. The chords, their end operators and their end models are
  those of the reference datum `mixedStageRoundData a`, for every member.
* The full stage when the final supports are disjoint: no chords.
* The base stage `∅`: the literal vertex product of the local datum `F.data aL`. No end operator,
  nondegeneracy or spectral statement for its product chords exists in Lean; its analysis is per
  factor, at the weight accepted by the local selector
  `TrineAmbient.exists_trineKleinHilbertHeight_accepted_whole_sourceGluing` (node
  `varying-vertex-data`), which takes a positive cap `β` and returns its weight below `β`.

"δ admissible for a chord" at a height stage is the conjunction of the three per-chord properties
used downstream (`HeightChordAdmissible`): the native admissible weight below an actual realized
end spectral gap (the meaning of `NativeInterface.AdmissibleWeight`), invertibility of the weighted
constant end model (the Fredholm interval of the compatible-core theorems) and a common C¹ end-decay
rate above `δ` (manuscript, tex 2714–2716: "below this gap and the end-decay bounds … fixed for the
whole family").

Order of choices (`SelectedWeightOrder`): axes `a` → cap `ε(a)` → local selector with cap `ε(a)`
(weight `δ < ε(a)`, packet `F`, `aL`) → every member `P` of the class → `δ`.

Every `def … : Prop` is a statement; proofs are in `EndDecay.lean`, `Spectral.lean`, `Main.lean`.
`BaseStageNativeAdmissible` is stated for the record and is **not** proved.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.SelectedWeight

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Unconditional.OrdinaryStage
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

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
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "W" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "J₀" => potentialProductStructure D
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sq" => Set.prod (univ : Set ℝ) Width
local notation "tail" b => (ite (b = true) (atBot : Filter ℝ) atTop)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## Per-chord admissibility at a height stage -/

/-- `δ` is admissible for the actual chord `g` of the datum `A` at stage `s`:

1. native admissibility: `0 < δ < gap` for an actual realized spectral gap of the end operator of
   `g`, framed by the actual flow and the actual branes (`NativeInterface.AdmissibleWeight`,
   `EndSpectralRealization`; the shape of `PairRegularityAcceptance` and of node `common-weight`);
2. Fredholm admissibility: in a normalized chart straightening both actual supports at the start of
   `g`, the constant weighted end model is invertible at every weight of absolute value `≤ δ` (the
   end models of `exists_mixedStageCompatibleCore_uniform_endModels`);
3. below the end-decay bounds: a rate bound `γ > δ` and, at each end, one chart centred at the start
   of `g` in which every actual strip of `A` with that end, straightened by the actual flow, has C¹
   decay at every rate below `γ` (the input `hC1` of `exists_autonomous_tail_allOrders_exp`).

Charts and `γ` are chosen before the strip. -/
def HeightChordAdmissible (A : StripData σ) (s : Finset E) (g : mixedStageChord G A s) (δ : ℝ) :
    Prop :=
  (∃ gap : ℝ, NativeInterface.AdmissibleWeight δ gap ∧
      EndSpectralRealization A B₀ (nativeStageBrane s) (chordFlow A 0) g gap) ∧
  (∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) Pt Fibre ∞) (_ : g.val chordStart ∈ ψ.source)
      (c : StripTransverseModel Fibre),
      ψ (g.val chordStart) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint c.lowerPlane ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow A 0 1 ⁻¹' edgeStage s) c.upperPlane ∧
      (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0 ∧
      ∀ δ' : ℝ, |δ'| ≤ δ → (stripConstantPrincipal (c.principal 0) δ' c.planes 4).IsInvertible) ∧
  ∃ γ : ℝ, δ < γ ∧ ∀ out : Bool,
    ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Pt W ∞,
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ∀ (other : mixedStageChord G A s)
        (u : Strip A (if out then other else g) (if out then g else other))
        (rate : ℝ), 0 < rate → rate < γ →
        ∃ C > (0 : ℝ), ∀ᶠ x in tail out, ∀ t ∈ Width,
          (v u) (x, t) ∈ ψ.source ∧ ‖ψ ((v u) (x, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ (v u)) Sq (x, t)‖ ≤ C * Real.exp (-rate * |x|)

/-- `δ` is admissible for the chord pair `(i, o)`: for both of its chords. -/
def HeightChordPairAdmissible (A : StripData σ) (s : Finset E) (i o : mixedStageChord G A s)
    (δ : ℝ) : Prop :=
  HeightChordAdmissible G φ A s i δ ∧ HeightChordAdmissible G φ A s o δ

/-! ## One cap for all height stages of all members -/

/-- `ε` is a uniform cap for the axes `a`: every `δ ∈ (0, ε)` is admissible for every chord pair of
every height stage of every member of every class `𝒫(a, F, aL)` (any local packet), and every actual
strip of such a pair has the realized weighted section of the compatible-core theorem at `δ`, with
Fredholm derivative of the round-model index (`MixedStageCompatibleCoreFredholmAt`). The cap does not
depend on the local packet or on the member. -/
def HeightWeightCap (a : D → Vec3) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
    ∀ {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
      (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL)
      (s : Finset E), HeightStage G s →
      ∀ i o : mixedStageChord G (P.data s) s,
        HeightChordPairAdmissible G φ (P.data s) s i o δ ∧
          ∀ u : Strip (P.data s) i o, MixedStageCompatibleCoreFredholmAt G φ a u δ

/-- Height-stage part of the action: generic axes have a uniform cap. -/
def HeightSelectedWeight : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∃ ε : ℝ, HeightWeightCap G φ a ε

/-- The full stage with disjoint final supports has no chords, so nothing is required there. -/
def FinalStageChordless : Prop :=
  ∀ (a : D → Vec3) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL),
    FinalDisjoint G → IsEmpty (mixedStageChord G (P.data Finset.univ) Finset.univ)

/-! ## The weight of one member at all stages -/

/-- `δ` is the analysis weight of the member `P` at its height stages and at the full stage. The
base stage is not mentioned: its datum is the product of the local packet, analysed per factor at
the local packet's own weight (see `SelectedWeightOrder`). -/
def StageWeight {a : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ) :
    Prop :=
  0 < δ ∧
    (∀ s : Finset E, HeightStage G s → ∀ i o : mixedStageChord G (P.data s) s,
      HeightChordPairAdmissible G φ (P.data s) s i o δ ∧
        ∀ u : Strip (P.data s) i o, MixedStageCompatibleCoreFredholmAt G φ a u δ) ∧
    (FinalDisjoint G → IsEmpty (mixedStageChord G (P.data Finset.univ) Finset.univ))

/-- The order of choices of the action. For generic axes `a` there is a cap `ε` (chosen from `a`
alone) such that any local selection of the shape of the selector of node `varying-vertex-data`
(for every positive cap `β` a weight `δ ∈ (0, β)`, a rate and a packet `F`, `aL` with property
`R rate δ F aL`), applied at the cap `ε`, yields one weight `δ < ε` that keeps the selector's whole
conclusion `R` for the same packet and is the weight of every member of `𝒫(a, F, aL)`
(`StageWeight`). Instantiating `R` with the conclusion of
`TrineAmbient.exists_trineKleinHilbertHeight_accepted_whole_sourceGluing εL hε hπ` gives the base
stage its per-factor acceptance `PairRegularityAcceptance (F.data aL) … 4 δ …` at the same `δ`. -/
def SelectedWeightOrder : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∃ ε : ℝ, HeightWeightCap G φ a ε ∧
    ∀ {εL : ℝ} (R : ℝ → ℝ → TrineAmbient.TrineKleinHilbertHeightFamily εL →
        JainFirst.Analysis.HilbertParameters → Prop),
      (∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
          (aL : JainFirst.Analysis.HilbertParameters), R rate δ F aL) →
      ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < ε ∧
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
          (aL : JainFirst.Analysis.HilbertParameters),
          R rate δ F aL ∧ ∀ P : OrdinaryStageFamily G φ a F aL, StageWeight G φ P δ

/-! ## Not proved: the base stage in the native sense -/

/-- **Not proved.** Native admissibility of `δ` for every chord of the base stage of every member.
It needs nondegeneracy of the product chords (`OrdinaryStage.StageNondegenerate` at `∅`) and a
realized spectral gap of the product end operator bounded below in terms of the local gaps; neither
exists in Lean. No consumer of this action uses it (base counts are per factor). -/
def BaseStageNativeAdmissible (a : D → Vec3) {εL : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (δ : ℝ) : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (g : mixedStageChord G (P.data ∅) ∅),
    ∃ gap : ℝ, NativeInterface.AdmissibleWeight δ gap ∧
      EndSpectralRealization (P.data ∅) B₀ (nativeStageBrane ∅) (chordFlow (P.data ∅) 0) g gap

end JainFirst.Unconditional.SelectedWeight
