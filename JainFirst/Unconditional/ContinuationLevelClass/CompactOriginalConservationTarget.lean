module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalNearestExtraction
public import JainFirst.Unconditional.ContinuationChordMatching.Chain
public import JainFirst.Pairwise.ContinuationNativeLabelledClass
public import JainFirst.Unconditional.ContinuationBubbles.ContinuationBubblePaperClassData

/-! The literal compact family class-conservation target. Its constants
are chosen before the original sequence and energy bound. The output
records the same original level packet, actual packing, nearest forest,
complete frozen payloads and original selector, together with its matched
levels and exact fixed-pair class identity. This declaration alone is a
target, not an assertion that the required family producer is proved. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationData
  ContinuationCentralEquationPassage ContinuationRemovable
  ContinuationChordMatching ContinuationBubbles

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

variable {E : Type} [Fintype E]

/-- The original compact all-site extraction with its complete class
identity. Root labels, full payload correspondence and original indices
are recorded separately; equality of the root label map is not used as
a substitute for payload preservation. -/
abbrev CompactOriginalForestClassConservationFor
    {Pminus Pplus : StripData (sphereProductForm (Dart E))}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (L₀ L₁ : Set (Dart E → UnitSphere)) : Prop :=
  ∃ δc > 0, ∃ δe > 0, ∃ χ > 0,
    ∀ {input : HamiltonianChord Pplus L₀ L₁} {output : HamiltonianChord Pminus L₀ L₁}
      (u : ℕ → ContinuationStrip (F.family.data b)
        (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
      {B : ℝ}, (∀ n,(u n).energy ≤ B) →
      ∃ W : CompactForestLevelReadback Pminus Pplus u δc δe B χ,
        ∃ X : CompactOriginalAllSiteExtraction W,
          NativeForestNearestRows X.trees.forest ∧
          X.trees.forest.root = X.chosen.payload.root ∧
          HEq X.trees.forest.bubble
            (fun j ↦ (X.chosen.payload.terminal j).payload) ∧
          X.chosen.packing.subsequence =
            W.ordered.subsequence ∘ X.chosen.τ ∘ X.chosen.retains.select ∧
          ∃ C : MatchedLevelChain (compactForestSignedEnd Pminus Pplus)
            (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ)
            u W.ordered δc δe B χ W.centralPunctures W.centralLimit,
            C.Matched ∧
            ∃ σ : ℕ → ℕ,StrictMono σ ∧
              StrictMono (X.chosen.packing.subsequence ∘ σ) ∧
              ∀ᶠ n in atTop,
                (u (X.chosen.packing.subsequence (σ n))).polygonClass =
                  (∑ j : Fin (W.length+1),
                    if h : j = W.ordered.zeroIndex then C.central.strip.polygonClass
                    else (C.level ⟨j,h⟩).strip.polygonClass) +
                  X.trees.fixedPairBubbleClasses (fun _ ↦ rfl) (fun _ ↦ rfl)

end JainFirst.Unconditional.ContinuationLevelClass

#print axioms JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalForestClassConservationFor
