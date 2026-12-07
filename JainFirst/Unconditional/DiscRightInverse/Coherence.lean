module

public import JainFirst.Unconditional.DiscRightInverse.Selection
import all JainFirst.Unconditional.DiscRightInverse.NodeEvaluationGeneral
import all JainFirst.Unconditional.DiscRightInverse.TrineStrip
import all JainFirst.Unconditional.DiscRightInverse.EndpointChart
import all JainFirst.Unconditional.DiscRightInverse.TrineDisc

/-!
# Coherence of the three scopes of the nodal inverses (lane `disc_right_inverse`, part 2)

Facts found by the statement referee of part 2 (`research/agents/disc_right_inverse/referee2/
Check.lean`), ported into the lane.

* `stripValueReader_unique`: the value reader of the weighted completion is canonical — every
  continuous linear reader that agrees with every smooth field whose weighted jet is the element IS
  `stripValueReader`; the `Classical.choose` in its definition plays no role.
* `trineStationaryChart_indep`: the stationary chart chosen for a chord of the local trine datum
  depends only on the datum, the weight and the chord — not on the end-gap function or on the proof
  of the pair acceptance.
* `TrineFaceChart.exists_reparametrization_fibreRepresentative`: a trine disc chart satisfies the
  published `DiscEndpointChart` of its own representative, which lies in the quotient class of the
  fibre element and differs from the representative `fibreRepresentative b` of the published
  preglue by a disc automorphism. Nothing is transported along it.
* `lowerNodeEvaluation_eq_lowerChartNodeEvaluation`, `upperNodeEvaluation_eq_upperChartNodeEvaluation`:
  at a proper stage the node evaluation of part 1 (through the tube of the retained section) IS the
  general chart node evaluation of the retained chart at its centre `0`. So the three scopes of
  `selectedWeightOrder_nodalInverses` use one node evaluation.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.Gluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance coherenceExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### The value reader is canonical -/

section Reader

variable {Eₘ : Type} [NormedAddCommGroup Eₘ] [NormedSpace ℝ Eₘ] [FiniteDimensional ℝ Eₘ]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Eₘ}

/-- **The value reader is canonical.** Every continuous linear reader of the weighted completion
into `C₀` that agrees with every smooth field whose weighted jet is the element IS
`stripValueReader`. -/
theorem stripValueReader_unique (hδ : 0 ≤ δ)
    (R : StripW1p δ planes 4 →L[ℝ] C₀(ClosedStripDomain, Eₘ))
    (hR : ∀ (ξ : ℝ × ℝ → Eₘ) (v : StripW1p δ planes 4), ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      (v.val : ℝ × ℝ → Eₘ × Eₘ × Eₘ) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      ∀ z : ClosedStripDomain, R v z = ξ z.val) :
    R = stripValueReader δ planes :=
  ext_of_jetGenerators fun ξ x hξ _ _ hjet ↦ by
    ext z
    rw [hR ξ x hξ hjet z, (stripValueReader_spec hδ).1 ξ x hξ hjet z]

end Reader

/-! ### The local trine datum -/

section Trine

open JainFirst.Floer.SplitProduct
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.NativeDiscFacePreglue JainFirst.Analysis
open JainFirst.Unconditional.DiscResidual

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters} {δ : ℝ}

/-- **The chosen stationary chart depends only on the datum, the weight and the chord**: two
acceptances with different end-gap functions (and different proofs) give literally the same
chart. -/
theorem trineStationaryChart_indep
    {gap gap' : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hAcc' : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap')
    (x : HamiltonianChord (F.data aL) globalTrine globalEquators) :
    trineStationaryChart hAcc x = trineStationaryChart hAcc' x :=
  rfl

/-- **The representative of a trine disc chart.** The chart is one choice of the witnesses of the
published `DiscEndpointChart` of its own representative; that representative lies in the quotient
class of the fibre element and is related to the representative `fibreRepresentative b` of the
published preglue by a disc automorphism that carries the mark to the mark. -/
theorem TrineFaceChart.exists_reparametrization_fibreRepresentative
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {upper : Bool} {b : TrineFaceFibre F aL x upper} (c : TrineFaceChart F aL b) :
    DiscEndpointChart (trineArcBrane upper) triangleProductStructure c.disc
        (sideChordPoint x upper) discExponent ∧
      (Quotient.mk _ c.disc : DiscModuli triangleProductStructure 1 b.1.val) = b.2.val ∧
      ∃ f : DiscAutomorphism,
        EqOn c.disc.map.val ((fibreRepresentative b).map.val ∘ f.toFun) Floer.closedDisc ∧
          f.toFun (c.disc.mark 0) = (fibreRepresentative b).mark 0 := by
  refine ⟨discEndpointChart_iff.2 ⟨c.data⟩, c.quotient, ?_⟩
  have h : (Quotient.mk _ c.disc : DiscModuli triangleProductStructure 1 b.1.val) =
      Quotient.mk _ (fibreRepresentative b) :=
    c.quotient.trans (fibreRepresentative_quotient b).symm
  obtain ⟨f, hf, hm⟩ := Quotient.exact h
  exact ⟨f, hf, hm 0⟩

end Trine

/-! ### Agreement with the node evaluation of the proper stages -/

section Agreement

open JainFirst.Pairwise
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}

local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

/-- **One node evaluation for all scopes (lower side).** At a proper stage the node evaluation of
`NodalFaceInverse` (the tube reader of the retained section) IS the general chart node evaluation
of the retained chart at its centre `0`. -/
theorem lowerNodeEvaluation_eq_lowerChartNodeEvaluation (P : OrdinaryStageFamily G φ axes F aL)
    {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (z : mixedStageChord G (P.data s) s) (s₀ : ℝ) {y : (B₀).carrier}
    (hy : (B₀).embedding y = z.val chordStart) :
    lowerNodeEvaluation G φ P hw hs z s₀ y =
      lowerChartNodeEvaluation
        (selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).chart 0 (B₀) s₀ y :=
  lowerChartNodeEvaluation_unique
    (selectedSection_realized G φ P hw hs (chordStationaryStrip (P.data s) z))
    (selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).tube.zero_mem_core
    (vertexBrane_valid G φ) s₀
    (hy.trans (stationarySection_endpoint_lower G φ P hw hs z s₀).symm) _
    (fun ξ x hξ _ _ hjet ↦ lowerNodeEvaluation_smooth G φ P hw hs z s₀ hy ξ x hξ hjet)

/-- **One node evaluation for all scopes (upper side).** -/
theorem upperNodeEvaluation_eq_upperChartNodeEvaluation (P : OrdinaryStageFamily G φ axes F aL)
    {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (z : mixedStageChord G (P.data s) s) (s₀ : ℝ) {y : (nativeStageBrane s).carrier}
    (hy : (nativeStageBrane s).embedding y = z.val chordFinish) :
    upperNodeEvaluation G φ P hw hs z s₀ y =
      upperChartNodeEvaluation
        (selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).chart 0
          (nativeStageBrane s) s₀ y :=
  upperChartNodeEvaluation_unique
    (selectedSection_realized G φ P hw hs (chordStationaryStrip (P.data s) z))
    (selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).tube.zero_mem_core
    (nativeStageBrane_valid s) s₀
    (hy.trans (stationarySection_endpoint_upper G φ P hw hs z s₀).symm) _
    (fun ξ x hξ _ _ hjet ↦ upperNodeEvaluation_smooth G φ P hw hs z s₀ hy ξ x hξ hjet)

end Agreement

end JainFirst.Unconditional.DiscRightInverse
