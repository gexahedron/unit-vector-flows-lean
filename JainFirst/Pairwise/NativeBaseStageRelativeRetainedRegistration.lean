module

public import JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket

/-!
# Register the base relative-index law on the shared original chart

The registration takes one fixed named product family from the original
regularity producer. The original paper datum, packet, common weight, exact
chart and centre are all unchanged. The returned evidence can accompany
that very family to regularity, isolation and relative-index consumers.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket

open Floer Floer.V4 GraphCoefficients TrineAmbient NativeInterface.V2
open Unconditional.OrdinaryStage NativeBaseStage NativeSelectedStageChain
open NativeBaseStageRelativeEnergyMaslov

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance retainedRegistrationExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)
  {rate δ : ℝ}

local notation "D" => (F.data aL)
local notation "Chord" => mixedStageChord G (P.data ∅) ∅
local notation "Choice" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

/-- The extra relative evidence is indexed by the very chart family it
concerns. It does not carry an existential slot for another chart. -/
structure RetainedBaseRelativeEvidence
    (Q : ∀ (i o : Chord) (u : Strip (P.data ∅) i o), Choice i o u) : Prop where
  regular : ∀ (i o : Chord) (u : Strip (P.data ∅) i o),
    let A := Q i o u
    A.chart.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅) ∧
      A.center ∈ A.chart.core ∧ A.chart.map A.center = u.map ∧ A.chart.sectionMap A.center = 0 ∧
      HasFDerivAt A.chart.sectionMap (fderiv ℝ A.chart.sectionMap A.center) A.center ∧
      Surjective (fderiv ℝ A.chart.sectionMap A.center)
  fredholm : ∀ (i o : Chord) (u : Strip (P.data ∅) i o),
    (fderiv ℝ (Q i o u).chart.sectionMap (Q i o u).center).IsFredholm
  relative : ∀ (input output : Chord) (source : Strip (P.data ∅) input output) (N : ℕ)
    (inputs outputs : Fin (N + 1) → Chord)
    (u : ∀ i, Strip (P.data ∅) (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input),
    (fderiv ℝ (Q input output source).chart.sectionMap (Q input output source).center).index -
      ∑ i, (fderiv ℝ (Q (inputs i) (outputs i) (u i)).chart.sectionMap
        (Q (inputs i) (outputs i) (u i)).center).index =
      mixedStageClosedDeterminantMaslov G φ
        (stageClosedDifference G source inputs outputs u hOut hMatch hIn)

/-- Register the base relative-index law on a caller's existing selection.
Every statement refers to Q itself, including the original regularity
clauses. The same Q is available to isolation without reselection. -/
theorem registerRetainedBaseRelativeEvidence
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt D δ)
    (Q : ∀ (i o : Chord) (u : Strip (P.data ∅) i o), Choice i o u) :
    RetainedBaseRelativeEvidence G φ F aL P Q := by
  obtain ⟨hFred, hRel⟩ :=
    retainedProductChoices_relativeIndices_of_originalLocalPacket G φ F aL P hPacket hRelative Q
  exact ⟨fun i o u ↦ (Q i o u).spec, hFred, hRel⟩

/-- The initial product family's ordinary regularity and native relative
index law are attached to the same named family. The hypotheses are all
at the supplied existing member and weight. In an initial selector the
same `retainedBaseProductChoice ... hAcc hOff` can also be fed straight to
its isolation consumer. -/
theorem registerInitialBaseProductChoiceRelativeEvidence
    {gap : HamiltonianChord D globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance D ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow D 0) gap)
    (hOff : ∀ (i o : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D i o), u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ))
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt D δ) :
    RetainedBaseRelativeEvidence G φ F aL P
      (fun i o u ↦ retainedBaseProductChoice G φ F aL P hAcc hOff i o u) :=
  registerRetainedBaseRelativeEvidence G φ F aL P hPacket hRelative _

end JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket.registerRetainedBaseRelativeEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket.registerRetainedBaseRelativeEvidence

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket.registerInitialBaseProductChoiceRelativeEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket.registerInitialBaseProductChoiceRelativeEvidence
