module

public import JainFirst.Unconditional.StagePerturbation.Main
public import JainFirst.Pairwise.MixedStageCompatibleCoreFredholm
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeCutoffTails
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# Consumer fit of the height-stage family (part C)

The template's consumer (`RoundGraphRelativeGenericStrips.lean`: `residual_roundGraphRelative_regularPairs`,
`exists_roundGraphRelativeJointCenters`, `surjective_roundGraphRelativeJoint_partials`) takes from the
family: the same Hamiltonian and the chord equivalence, the open set of frozen chord graphs on which all
parameters agree, the cutoff window on the strip tails, the round chord-graph neighbourhoods, the
Fredholm spatial section chart at every parameter, and the visits. This module gives the mixed-stage
versions of the pieces that need nothing beyond the family:

* `heightStagePerturbation_chordEquiv`: chords of the reference ≃ chords of every family member, at
  every stage, by the identity on the chord map (analogue of `roundGraphRelativeHilbertPair_chordEquiv`);
* `exists_heightStagePerturbation_frozenOpenChords` and `HeightStagePerturbation.eq_of_mem_frozen`:
  one open time–target set containing every chord graph of every stage, off the free target, on which
  all parameters have the same structure (analogue of `exists_roundGraphRelativeHilbertPair_frozenOpenChords`);
* `exists_heightStagePerturbation_cutoffWindow`: the family's cutoff vanishes on both tails of the
  centre of any spatial strip tube of a strip of a family member (analogue of
  `exists_roundGraphRelativeHilbertPair_cutoffWindow`);
* `exists_heightStagePerturbation_fredholm`: the compatible-core Fredholm section charts
  (`exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts`) instantiated at every
  parameter of the family, with one weight cap chosen from the axes.

The remaining consumer steps (the joint section in state and parameter, the parameter derivative and
its ambient action, the surjectivity at a visit, the residual set over the finitely many chord strata
and height stages, and the base stage) belong to `mixed-regularity`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.StagePerturbation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Pt" => (Dart E → UnitSphere)
local notation "hω" =>
  SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))

/-- The unchanged Hamiltonian makes the chords of the reference and of every family member at every
stage equivalent by the identical chord map. -/
def heightStagePerturbation_chordEquiv {a : Dart E → Vec3} {U : Set Pt}
    (fam : HeightStagePerturbation a U) (p : HilbertParameters) (stage : Finset E) :
    mixedStageChord G (mixedStageRoundData a) stage ≃ mixedStageChord G (fam.data p) stage where
  toFun g := ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
    rw [fam.sameHamiltonian p]
    exact g.property.2.2.2 t ht⟩
  invFun g := ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
    rw [← fam.sameHamiltonian p]
    exact g.property.2.2.2 t ht⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem heightStagePerturbation_chordEquiv_val {a : Dart E → Vec3} {U : Set Pt}
    (fam : HeightStagePerturbation a U) (p : HilbertParameters) (stage : Finset E)
    (g : mixedStageChord G (mixedStageRoundData a) stage) :
    (heightStagePerturbation_chordEquiv G fam p stage g).val = g.val :=
  rfl

/-- One open time–target set contains every chord graph of every stage and misses the free
target. -/
theorem exists_heightStagePerturbation_frozenOpenChords {a : Dart E → Vec3} {U : Set Pt}
    (hU : FrozenCollars G a U) :
    ∃ N : Set (ℝ × Pt), IsOpen N ∧
      (∀ (stage : Finset E) (g : mixedStageChord G (mixedStageRoundData a) stage)
        (t : ChordInterval), ((t : ℝ), g.val t) ∈ N) ∧
      ∀ q ∈ N, q ∉ chordFlowFreeTarget (mixedStageRoundData a) U := by
  let f (q : ℝ × Pt) := chordFlow (mixedStageRoundData a) q.1 0 q.2
  have hf : Continuous f := (chordFlow_contMDiff (mixedStageRoundData a) hω).continuous.comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  refine ⟨f ⁻¹' interior U, isOpen_interior.preimage hf, ?_, ?_⟩
  · intro stage g t
    change chordFlow (mixedStageRoundData a) t 0 (g.val t) ∈ interior U
    rw [← chord_eq_flow (mixedStageRoundData a) hω g t,
      chordFlow_trans (mixedStageRoundData a) hω, chordFlow_self]
    exact hU.2 stage g
  · intro q hq hFree
    exact hFree.2 (interior_subset hq)

/-- Off the free target all parameters of the family have the same structure. -/
theorem HeightStagePerturbation.eq_of_mem_frozen {a : Dart E → Vec3} {U : Set Pt}
    (fam : HeightStagePerturbation a U) {N : Set (ℝ × Pt)}
    (hOff : ∀ q ∈ N, q ∉ chordFlowFreeTarget (mixedStageRoundData a) U)
    (p p' : HilbertParameters) (q : ℝ × Pt) (hq : q ∈ N) :
    (fam.data p).complexStructure.tangentEndomorphism q =
      (fam.data p').complexStructure.tangentEndomorphism q :=
  (fam.frozen p q (hOff q hq)).trans (fam.frozen p' q (hOff q hq)).symm

/-- The family's cutoff vanishes on both longitudinal tails of the centre of every spatial strip tube
of a strip of a family member, uniformly in the closed transverse interval. -/
theorem exists_heightStagePerturbation_cutoffWindow {a : Dart E → Vec3} {U : Set Pt}
    (hU : FrozenCollars G a U) (fam : HeightStagePerturbation a U) (p : HilbertParameters)
    {s : Finset E} {input output : mixedStageChord G (fam.data p) s} {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Pt) δ planes)
    (u : Strip (fam.data p) input output) (hmap : SpatialStripTube.map S 0 = u.map) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ w ∈ Floer.closedStrip, T ≤ |w.1| →
      fam.cutoff (w.2, sphereProductInclusion (Dart E) (S.tube (w, 0))) = 0 := by
  obtain ⟨N, hN, hChords, hOff⟩ := exists_heightStagePerturbation_frozenOpenChords G hU
  have hChord (g : mixedStageChord G (fam.data p) s) (t : ChordInterval) :
      ((t : ℝ), g.val t) ∈ N :=
    hChords s ((heightStagePerturbation_chordEquiv G fam p s).symm g) t
  have hEnd (t : ChordInterval) :
      ((t : ℝ), S.map 0 (chordStart, t)) ∈ N ∧ ((t : ℝ), S.map 0 (chordFinish, t)) ∈ N := by
    rw [hmap, u.atOutput, u.atInput]
    exact ⟨hChord output t, hChord input t⟩
  obtain ⟨T, r, hT, hr, hTail⟩ := exists_spatialStripTube_uniformEndWindow S hN hEnd
  refine ⟨T, hT, fun w hw hTw ↦ ?_⟩
  have h0 := hTail 0 S.zero_mem_region (by simpa using hr) w hw hTw
  have hCentre := congrFun (roundGraphSpatialTube_center_eq_stripMap S) w
  change S.tube (w, 0) = stripMap (S.map 0) w at hCentre
  rw [hCentre]
  by_contra hχ
  exact hOff _ h0 ((fam.cutoff_support _).1 hχ)

/-- The compatible-core Fredholm section charts at every parameter of the family: one weight cap,
chosen from the axes before the collar and the family. -/
theorem exists_heightStagePerturbation_fredholm {a : Dart E → Vec3}
    (ha : GenericHeightAxes G φ a) :
    ∃ ε > (0 : ℝ), ∀ {U : Set Pt} (fam : HeightStagePerturbation a U), FrozenCollars G a U →
      ∀ (p : HilbertParameters) (stage : Finset E) (i o : mixedStageChord G (fam.data p) stage)
        (u : Strip (fam.data p) i o) (δ : ℝ), 0 < δ → δ < ε →
        MixedStageCompatibleCoreFredholmAt G φ a u δ := by
  obtain ⟨ε, hε, hF⟩ := exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts G φ a
    (genericHeightAxes_nondegenerate G φ ha) (genericHeightAxes_finite G φ ha)
  exact ⟨ε, hε, fun fam hU p stage i o u δ hδ hδε ↦
    hF (fam.data p) (fam.sameHamiltonian p) (fun st ↦ fam.ends_round G hU.2 p st) stage i o u δ hδ
      hδε⟩

end JainFirst.Unconditional.StagePerturbation
