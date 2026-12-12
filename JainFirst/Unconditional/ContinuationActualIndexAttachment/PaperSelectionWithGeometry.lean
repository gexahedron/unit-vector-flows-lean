module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityPaper

/-! Preserve the actual K index certificate in the original simultaneous
paper selector.  The problem list, all original families and previously
retained members are fixed before the single auxiliary parameter is chosen.
Only the selected-moving regularity predicate is strengthened.  Every other
original paper condition and the prescribed open set or ball are retained.
This does not upgrade a parameter already chosen from an erased predicate,
and the original PaperContinuation type has no finite-H constructor. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  ContinuationData ContinuationWeight OrdinaryStage
open _root_.JainFirst.Pairwise
  Pairwise.NativeSelectedContinuationRegularity
  Pairwise.NativeCylindricalSelectedComparison
open GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
open GraphCoefficients.NativeVertexSupport NativeCylindricalMemberCapAssembly
  NativeCylindricalCommonWeightPicker CylindricalEndData
  CylindricalEndData.Boundary CylindricalAlignedMembers

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR)
  (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)

local notation "Λ" => HilbertParameters

/-- The identical paper problem, retaining the actual chart geometry only
in its selected-moving branch. Every other original branch is unchanged. -/
def PaperFamilyRegularWithGeometry
    (problem : PaperContinuation hQ W ordinaryAxes F aL) (δ : ℝ) (c : Λ) : Prop :=
  match problem with
  | .selectedMoving s _ p b _ heldFamily =>
      SelectedMovingFamilyRegularWithGeometry hQ W s p b heldFamily δ c
  | other => PaperFamilyRegular hQ W ordinaryAxes F aL other δ c

/-- Forget only the added certificate. All original paper regularity
conditions hold at this same auxiliary parameter with the same witnesses. -/
theorem PaperFamilyRegularWithGeometry.regular
    {problem : PaperContinuation hQ W ordinaryAxes F aL} {δ : ℝ} {c : Λ}
    (h : PaperFamilyRegularWithGeometry hQ W ordinaryAxes F aL problem δ c) :
    PaperFamilyRegular hQ W ordinaryAxes F aL problem δ c := by
  cases problem with
  | ordinary Pminus Pplus s K => exact h
  | compactPhysical i K => exact h
  | compactFinal i K => exact h
  | ordinaryToIncoming P s K => exact h
  | incomingToOrdinary P s K => exact h
  | selectedCompact pminus pplus i K => exact h
  | ordinaryToSelectedIncoming P s p K => exact h
  | selectedIncomingToOrdinary P s p K => exact h
  | selectedMoving s he p b forward K =>
      exact SelectedMovingFamilyRegularWithGeometry.regular hQ W s p b K h

/-- The original packet produces the strengthened residual condition on
each stored problem. The original selected member, direction, stage,
family and weight are inputs; none is chosen again during this proof. -/
theorem residual_paperContinuation_regularWithGeometry
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    ∀ᶠ c in residual Λ,
      PaperFamilyRegularWithGeometry hQ W ordinaryAxes F aL problem δ c := by
  cases problem with
  | ordinary Pminus Pplus s K =>
      exact residual_paperContinuation_regular hQ W ordinaryAxes F aL hWeight
        (.ordinary Pminus Pplus s K)
  | compactPhysical i K =>
      exact residual_paperContinuation_regular hQ W ordinaryAxes F aL hWeight
        (.compactPhysical i K)
  | compactFinal i K =>
      exact residual_paperContinuation_regular hQ W ordinaryAxes F aL hWeight
        (.compactFinal i K)
  | ordinaryToIncoming P s K =>
      exact residual_paperContinuation_regular hQ W ordinaryAxes F aL hWeight
        (.ordinaryToIncoming P s K)
  | incomingToOrdinary P s K =>
      exact residual_paperContinuation_regular hQ W ordinaryAxes F aL hWeight
        (.incomingToOrdinary P s K)
  | selectedCompact pminus pplus i K =>
      exact residual_paperContinuation_regular hQ W ordinaryAxes F aL hWeight
        (.selectedCompact pminus pplus i K)
  | ordinaryToSelectedIncoming P s p K =>
      exact residual_paperContinuation_regular hQ W ordinaryAxes F aL hWeight
        (.ordinaryToSelectedIncoming P s p K)
  | selectedIncomingToOrdinary P s p K =>
      exact residual_paperContinuation_regular hQ W ordinaryAxes F aL hWeight
        (.selectedIncomingToOrdinary P s p K)
  | selectedMoving s he p b forward K =>
      exact residual_SelectedMovingFamilyRegularWithGeometry hQ W s p b
        ordinaryAxes F aL hWeight he K

/-- One residual set retains the certificates for every original problem
in the fixed countable list. It retains all complete native endpoint fibres
within each problem, rather than choosing a smaller carrier. -/
theorem residual_paperContinuations_regularWithGeometry
    {ι : Type} [Countable ι]
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL) :
    ∀ᶠ c in residual Λ,
      ∀ i, PaperFamilyRegularWithGeometry hQ W ordinaryAxes F aL (problems i) δ c := by
  exact eventually_countable_forall.mpr fun i ↦
    residual_paperContinuation_regularWithGeometry hQ W ordinaryAxes F aL hWeight (problems i)

/-- The original simultaneous open-set selection, now retaining both its
original regularity conclusion and the selected-moving index certificate.
The same c satisfies every condition for the same fixed problem list. -/
theorem exists_oneParameter_for_paperContinuations_withGeometry_mem_open
    {ι : Type} [Countable ι]
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    {B : Set Λ} (hB : IsOpen B) (hne : B.Nonempty) :
    ∃ c ∈ B,
      (∀ i, PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c) ∧
      (∀ i, PaperFamilyRegularWithGeometry hQ W ordinaryAxes F aL (problems i) δ c) := by
  obtain ⟨c,hc,hGood⟩ := exists_commonRegularParameter_mem_open
    (fun i c ↦ PaperFamilyRegularWithGeometry hQ W ordinaryAxes F aL (problems i) δ c)
    (fun i ↦ residual_paperContinuation_regularWithGeometry
      hQ W ordinaryAxes F aL hWeight (problems i)) hB hne
  exact ⟨c,hc,fun i ↦ PaperFamilyRegularWithGeometry.regular
    hQ W ordinaryAxes F aL (hGood i),hGood⟩

/-- The prescribed curvature-control ball is fixed before the common
parameter is chosen. Every original paper condition and each selected K
certificate hold at the same parameter within that unchanged ball. -/
theorem exists_oneParameter_for_paperContinuations_withGeometry_mem_ball
    {ι : Type} [Countable ι]
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    (centre : Λ) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball centre r,
      (∀ i, PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c) ∧
      (∀ i, PaperFamilyRegularWithGeometry hQ W ordinaryAxes F aL (problems i) δ c) := by
  exact exists_oneParameter_for_paperContinuations_withGeometry_mem_open
    hQ W ordinaryAxes F aL hWeight problems Metric.isOpen_ball ⟨centre,Metric.mem_ball_self hr⟩

end JainFirst.Unconditional.ContinuationActualIndexAttachment

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperFamilyRegularWithGeometry.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperFamilyRegularWithGeometry.regular

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_paperContinuation_regularWithGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_paperContinuation_regularWithGeometry

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_paperContinuations_regularWithGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_paperContinuations_regularWithGeometry

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_oneParameter_for_paperContinuations_withGeometry_mem_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_oneParameter_for_paperContinuations_withGeometry_mem_open

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_oneParameter_for_paperContinuations_withGeometry_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_oneParameter_for_paperContinuations_withGeometry_mem_ball
