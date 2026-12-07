module

public import JainFirst.Pairwise.NativeOrdinaryDiscBoundaryCore
public import JainFirst.Pairwise.NativeSelectedStageDiscConservationSelection
public import JainFirst.Pairwise.GraphOrdinaryDiscPotential
import all JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.GraphVertexRoundWeights
import all JainFirst.Pairwise.GraphStageDiscDegrees

/-!
# Actual ordinary disc limits in the original potential fibres

The conserved physical first disc is inserted into the existing marked
Maslov-two fibre at its proved principal node. Its coefficient is evaluation
by the original coefficient-image graph brane on the same integral class,
with the lower and upper labels retained separately. The source coefficient
is the original principal coefficient times precisely that fibre coefficient.

The proper-stage constructor starts with the original selected index-two
profiles, rather than a supplied bubble or class identity. These are native
limit and weight statements; a compactification, disc smoothing collar, and
identification of the entire compactified boundary are not constructed here.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryDiscBoundary

open Floer Floer.V4 GraphCoefficients StripCompactness NativeInterface.V2
  NativeSelectedStageFirstDisc
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [instDecidableEqE : DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local instance ordinaryDiscBoundaryExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The two original coefficient-image branes, only retyped by the
physical Boolean boundary label. The common background is unchanged. -/
def boundaryBrane {K : Type} [Field K] (stage : Finset E) (f : E → Kˣ)
    (upper : Bool) :
    BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of (Ambient E))
        (if upper then edgeStage stage else G.vertexConstraint))
      (ModuleCat.of ℤ (Additive Kˣ)) (unitBackground f) := by
  cases upper
  · exact unitBranes G φ f none
  · exact unitBranes G φ f (some stage)

/-- The original determinant index, on the same physical disc label. -/
def boundaryMaslov (stage : Finset E) (upper : Bool)
    (B : DiscClass (if upper then edgeStage stage else G.vertexConstraint)) : ℤ := by
  cases upper
  · exact mixedStageDiscMaslov G φ none B
  · exact mixedStageDiscMaslov G φ (some stage) B

omit instDecidableEqE in
/-- Evaluation by the already fixed graph brane equals the exponent of
the literal boundary-disc insertion, for every full integral class. -/
theorem boundaryBrane_evaluate [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {K : Type} [Field K]
    (stage : Finset E) (f : E → Kˣ) (upper : Bool)
    (B : DiscClass (if upper then edgeStage stage else G.vertexConstraint)) :
    ((boundaryBrane G φ stage f upper).evaluate B).toMul =
      stripWeight f (stageExponent G φ stage (stageBoundaryDiscClass G stage upper B)) := by
  cases upper
  · exact unitBranes_vertex_weight G φ stage f B
  · exact unitBranes_stage_weight G φ stage f B

variable {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
  {input output : mixedStageChord G (P.data stage) stage}
  {u : ℕ → Strip (P.data stage) input output}
  (C : CriticalBoundaryProfile G u)

/-- Finiteness is derived for the full original marked fibre of the same
ordinary member, including its protected base stage. -/
instance boundaryFibre_finite (upper : Bool)
    (p : ↥(if upper then edgeStage stage else G.vertexConstraint)) :
    Finite (MaslovTwoEvaluationFiber
      ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0))
      (boundaryMaslov G φ stage upper) p) := by
  cases upper
  · exact OrdinaryNativePotentials.lowerFibre_finite G φ axes F aL P stage p
  · exact OrdinaryNativePotentials.upperFibre_finite G φ axes F aL P stage p

variable {upper : Bool}
  (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
    upper C.point (2 * Real.pi))
  (d : HolomorphicDisc (sphereProductModel (Dart E))
    (if upper then edgeStage stage else G.vertexConstraint)
    ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0)))
  (hd : w.component = Sum.inr d)

/-- The actual principal value at the retained node lies on the actual
disc boundary. Its membership follows from the proved geometric attachment. -/
def principalNode : ↥(if upper then edgeStage stage else G.vertexConstraint) :=
  ⟨C.principalStrip.map (stripParameter C.point.re, chordParameter C.point.im), by
    rw [C.physicalFirstDisc_attachment (φ := φ) w d hd]
    exact d.val.boundary (by simp)⟩

@[simp] theorem principalNode_val :
    (principalNode G φ P C w d hd : Ambient E) =
      C.principalStrip.map (stripParameter C.point.re, chordParameter C.point.im) := rfl

include C w hd in
/-- The Maslov-two calibration applies to this very physical witness,
not to a newly selected representative of its class. -/
theorem firstDisc_maslov_two : boundaryMaslov G φ stage upper d.val.relClass = 2 := by
  obtain ⟨d', hd', _, _, hμ⟩ := physicalFirstBubble_is_minimal_disc G φ w
  have hSame : d' = d := Sum.inr.inj (hd'.symm.trans hd)
  subst d'
  cases upper <;> exact hμ

/-- The same extracted disc is now an element of the existing native
potential fibre at exactly its proved original principal node. -/
def firstDiscFibre :
    MaslovTwoEvaluationFiber
      ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0))
      (boundaryMaslov G φ stage upper) (principalNode G φ P C w d hd) :=
  fibreAtNode (boundaryMaslov G φ stage upper) d
    (firstDisc_maslov_two G φ P C w d hd) (principalNode G φ P C w d hd)
    (C.physicalFirstDisc_attachment (φ := φ) w d hd)

@[simp] theorem firstDiscFibre_class :
    (firstDiscFibre G φ P C w d hd).1.val = d.val.relClass := rfl

/-- The original unshifted coefficient has the paper's principal-times-disc
form, with the disc term read from its actual native potential fibre and
the already fixed brane. No coefficient conservation premise is supplied. -/
theorem firstDisc_source_coefficient {K : Type} [Field K] (f : E → Kˣ) :
    ∀ᶠ n in atTop,
      stageStripWeight G φ f (u (C.subsequence (w.sub n))) =
        stageStripWeight G φ f C.principalStrip *
          Additive.toMul (α := Kˣ)
            ((boundaryBrane G φ stage f upper).evaluate
              (firstDiscFibre G φ P C w d hd).1.val) := by
  filter_upwards [C.physicalFirstDisc_source_nativeWeight G φ P f w d hd] with n hn
  have hEvaluate :
      Additive.toMul (α := Kˣ)
        ((boundaryBrane G φ stage f upper).evaluate
          (firstDiscFibre G φ P C w d hd).1.val) =
        stripWeight f
          (stageExponent G φ stage (stageBoundaryDiscClass G stage upper d.val.relClass)) :=
    boundaryBrane_evaluate G φ stage f upper d.val.relClass
  exact hn.trans
    ((congrArg₂ (fun a b : Kˣ ↦ a * b)
      (stageStripWeight_stationary G φ f C.principalStrip C.principalStrip_stationary)
      hEvaluate).trans (one_mul _)).symm

/-- A concentrating original index-two selection constructs the same
physical disc, marked native fibre element and exact coefficient identity,
while retaining the original subsequence, shift and principal profile. -/
theorem selected_indexTwo_disc_coefficient
    {K : Type} [Field K] (f : E → Kˣ) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    (hs : stage ≠ ∅) (u : ℕ → Strip (P.data stage) input output)
    (hk : ∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = 2)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : NativeSelectedProfilesAlong G χ u σ c p)
    (hConcentration : ∃ i, (p i).concentration.Nonempty) :
    ∃ C : CriticalBoundaryProfile G u,
      C.subsequence = σ ∧ C.shift = c 0 ∧ C.profile.strip.map = (p 0).strip.map ∧
      ∃ (upper : Bool)
        (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
          upper C.point (2 * Real.pi))
        (d : HolomorphicDisc (sphereProductModel (Dart E))
          (if upper then edgeStage stage else G.vertexConstraint)
          ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0)))
        (hd : w.component = Sum.inr d),
        ∀ᶠ n in atTop,
          stageStripWeight G φ f (u (C.subsequence (w.sub n))) =
            stageStripWeight G φ f C.principalStrip *
              Additive.toMul (α := Kˣ)
                ((boundaryBrane G φ stage f upper).evaluate
                  (firstDiscFibre G φ P C w d hd).1.val) := by
  obtain ⟨C, hσ, hc, hp⟩ := criticalBoundaryProfile_of_selected G φ P hw hRegular hs
    u hk hχ p hLevels hConcentration
  obtain ⟨upper, w, _, d, hd, _, _, _⟩ := C.exists_physicalFirstDisc φ
  exact ⟨C, hσ, hc, hp, upper, w, d, hd, firstDisc_source_coefficient G φ P C w d hd f⟩

end JainFirst.Pairwise.NativeOrdinaryDiscBoundary
