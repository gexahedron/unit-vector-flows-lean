module

public import JainFirst.Unconditional.SelectedSection.ConsumerFit

/-!
# Represented translation jet of the retained section: statements (no proofs)

Blueprint actions `mixed-regularity--represented-translation-jet` ("For every actual strip u of P,
construct the element orbitᵤ of the retained weighted domain of Cᵤ whose jet is exactly the
physical longitudinal vector in the retained frame Fᵤ") and `mixed-regularity--translation-jet-nonzero`
("For every nonstationary actual strip u of P, the same represented element orbitᵤ is nonzero").

`P` is any member of `OrdinaryStageFamily G φ a F aL`, `δ` any weight with `StageWeight G φ P δ`,
`s ≠ ∅` any stage (the retained section `selectedSection` is defined only for `s ≠ ∅`; the base stage
`∅` is outside its scope), `(i, o)` any chord pair and `u` any strip. `Cᵤ` is
`selectedSection G φ P hw hs u` (SelectedSection/Main.lean:95).

The jet identity is the one concluded by the orbit theorem
`exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets`
(Pairwise/MixedStageCompatibleCoreTranslationOrbit.lean:56): almost everywhere on the open strip, the
element is the weighted jet `stripJet δ` (StripSpaces.lean:21: `e^{δ|s|}` times value, `∂ₛ` and `∂ₜ`
within the closed strip) of the longitudinal vector `∂ₛu = mfderiv (stripMap u.map) z (1, 0)` read
in the **tube frame at the centre** `Cᵤ.tube.frame 0 z`. That frame is determined by the retained
frame `Fᵤ = Cᵤ.frame` through the canonical compact tube (`compactTube_eq`): on the open strip the
same vector is `mixedStageCompatibleCoreTranslationField G φ a u Fᵤ`, which is defined from `Fᵤ`
alone (TranslationField.lean:55, :136). Both forms are proved in `Main.lean`.

* `sectionTranslationJet C`: the target jet, for any completed physical section `C`.
* `SectionTranslationRepresented C x`: `x` has exactly that jet (a.e. on the open strip, for the
  measure of the domain `StripW1p δ C.planes 4`).
* `RepresentedTranslationJetAction`: for every member, weight, stage `s ≠ ∅`, chord pair and **every**
  strip, there is exactly one represented element in the retained domain.

The definition `selectedOrbit` and the statement of the second action refer to it; they are in
`Main.lean` (after the existence proof, as for `selectedSection`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.SelectedTranslation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
-- The proper-space instance of the jet feature space has a long derivation.
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Section

variable {G φ}

/-- The weighted jet of the physical longitudinal vector `∂ₛu` of the centre `u` of `C`, read in
the tube frame of `C` at the centre state `0`: exactly the right-hand side of the jet identity of
`exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets`. -/
def sectionTranslationJet {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) : Point → Fibre × Fibre × Fibre :=
  stripJet δ (fun z ↦ (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
    (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0)))

/-- `x` in the weighted domain of `C` has exactly the jet `sectionTranslationJet C`, almost
everywhere on the open strip (the measure of the domain). -/
def SectionTranslationRepresented {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (x : StripW1p δ C.planes 4) : Prop :=
  (x.val : Point → Fibre × Fibre × Fibre) =ᵐ[(volume : Measure Point).restrict Floer.openStrip]
    sectionTranslationJet C

end Section

/-- **Action `mixed-regularity--represented-translation-jet`.** For every member `P`, every weight
`δ` of it, every stage `s ≠ ∅`, every chord pair and every strip `u` (stationary or not), the retained
weighted domain of `Cᵤ = selectedSection G φ P hw hs u` contains exactly one element whose jet is the
physical longitudinal vector of `u` in the retained (centre tube) frame. -/
def RepresentedTranslationJetAction : Prop :=
  ∀ (a : D → Vec3) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ)
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) i o),
    ∃! x : StripW1p δ (selectedSection G φ P hw hs u).planes 4,
      SectionTranslationRepresented (selectedSection G φ P hw hs u) x

end JainFirst.Unconditional.SelectedTranslation
