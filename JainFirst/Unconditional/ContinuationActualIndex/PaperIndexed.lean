module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexOrdinary
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexSelected
public import JainFirst.Unconditional.ContinuationActualIndex.CompactActualStates
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry

/-! Simultaneous selection with index attachment in every paper branch.
All problems, including their two endpoint data, are fixed first. -/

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
set_option maxHeartbeats 9000000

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

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "A" => Dart E → Vec3
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre A
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
local instance paperIndexedFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

def PaperFamilyIndexed
    (problem : PaperContinuation hQ W ordinaryAxes F aL) (δ : ℝ) (c : Λ) : Prop :=
  match problem with
  | .ordinary Pminus Pplus s heldFamily => OrdinaryFamilyIndexed G φ Pminus Pplus s heldFamily δ c
  | .compactPhysical i heldFamily => CompactPhysicalFamilyIndexed G φ edge hRef Up hUp hR axes i heldFamily δ c
  | .compactFinal i heldFamily => CompactFinalFamilyIndexed G φ edge hRef Up hUp hR axes i heldFamily δ c
  | .ordinaryToIncoming P s heldFamily => OrdinaryToIncomingFamilyIndexed G φ edge hRef Up hUp hR axes P s heldFamily δ c
  | .incomingToOrdinary P s heldFamily => IncomingToOrdinaryFamilyIndexed G φ edge hRef Up hUp hR axes P s heldFamily δ c
  | .selectedCompact pminus pplus i heldFamily => SelectedCompactFamilyIndexed G φ edge pminus pplus i heldFamily δ c
  | .ordinaryToSelectedIncoming P s p heldFamily => OrdinaryToSelectedIncomingFamilyIndexed G φ edge P s p heldFamily δ c
  | .selectedIncomingToOrdinary P s p heldFamily => SelectedIncomingToOrdinaryFamilyIndexed G φ edge P s p heldFamily δ c
  | .selectedMoving s _ p b _ heldFamily => SelectedMovingFamilyRegularWithGeometry hQ W s p b heldFamily δ c

/-- Forget only the added certificate. All original paper regularity
conditions hold at this same auxiliary parameter with the same witnesses. -/
theorem PaperFamilyIndexed.regular
    {problem : PaperContinuation hQ W ordinaryAxes F aL} {δ : ℝ} {c : Λ}
    (h : PaperFamilyIndexed hQ W ordinaryAxes F aL problem δ c) :
    PaperFamilyRegular hQ W ordinaryAxes F aL problem δ c := by
  cases problem with
  | ordinary Pminus Pplus s K =>
      exact fun input output u ↦ IndexedAt.regular (h input output u)
  | compactPhysical i K =>
      exact fun input output u ↦ IndexedAt.regular (h input output u)
  | compactFinal i K =>
      exact fun input output u ↦ IndexedAt.regular (h input output u)
  | ordinaryToIncoming P s K =>
      exact fun input output u ↦ IndexedAt.regular (h input output u)
  | incomingToOrdinary P s K =>
      exact fun input output u ↦ IndexedAt.regular (h input output u)
  | selectedCompact pminus pplus i K =>
      exact fun input output u ↦ IndexedAt.regular (h input output u)
  | ordinaryToSelectedIncoming P s p K =>
      exact fun input output u ↦ IndexedAt.regular (h input output u)
  | selectedIncomingToOrdinary P s p K =>
      exact fun input output u ↦ IndexedAt.regular (h input output u)
  | selectedMoving s he p b forward K =>
      exact SelectedMovingFamilyRegularWithGeometry.regular hQ W s p b K h

theorem residual_paperContinuation_indexed
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    ∀ᶠ c in residual Λ, PaperFamilyIndexed hQ W ordinaryAxes F aL problem δ c := by
  have hPacket := hWeight
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hEndpoints⟩ := hPacket
  have hOrd := hEndpoints.1.2.2.1
  have hCyl := hEndpoints.1.2.2.2.1
  cases problem with
  | ordinary Pminus Pplus s K =>
      exact residual_retainedOrdinaryFamily_indexed G φ hOrd Pminus Pplus s K
  | compactPhysical i K =>
      exact residual_retainedCompactPhysicalFamily_indexed G φ edge hRef Up hUp hR axes i hCyl hQ K
  | compactFinal i K =>
      exact residual_retainedCompactFinalFamily_indexed G φ edge hRef Up hUp hR axes i hCyl hQ K
  | ordinaryToIncoming P s K =>
      exact residual_retainedOrdinaryToIncomingFamily_indexed G φ edge hRef Up hUp hR axes
        hOrd hCyl P s hQ K
  | incomingToOrdinary P s K =>
      exact residual_retainedIncomingToOrdinaryFamily_indexed G φ edge hRef Up hUp hR axes
        hOrd hCyl P s hQ K
  | selectedCompact pminus pplus i K =>
      exact residual_SelectedCompactFamilyIndexed G φ edge hQ W hWeight pminus pplus i K
  | ordinaryToSelectedIncoming P s p K =>
      exact residual_OrdinaryToSelectedIncomingFamilyIndexed G φ edge P s p hQ W hWeight K
  | selectedIncomingToOrdinary P s p K =>
      exact residual_SelectedIncomingToOrdinaryFamilyIndexed G φ edge P s p hQ W hWeight K
  | selectedMoving s he p b forward K =>
      exact residual_SelectedMovingFamilyRegularWithGeometry hQ W s p b ordinaryAxes F aL hWeight he K

theorem residual_paperContinuations_indexed
    {ι : Type} [Countable ι]
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL) :
    ∀ᶠ c in residual Λ,
      ∀ i, PaperFamilyIndexed hQ W ordinaryAxes F aL (problems i) δ c := by
  exact eventually_countable_forall.mpr fun i ↦
    residual_paperContinuation_indexed hQ W ordinaryAxes F aL hWeight (problems i)

/-- The original simultaneous open-set selection, now retaining both its
original regularity conclusion and the actual index certificates.
The same c satisfies every condition for the same fixed problem list. -/
theorem exists_oneParameter_for_paperContinuations_indexed_mem_open
    {ι : Type} [Countable ι]
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    {B : Set Λ} (hB : IsOpen B) (hne : B.Nonempty) :
    ∃ c ∈ B,
      (∀ i, PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c) ∧
      (∀ i, PaperFamilyIndexed hQ W ordinaryAxes F aL (problems i) δ c) := by
  obtain ⟨c,hc,hGood⟩ := exists_commonRegularParameter_mem_open
    (fun i c ↦ PaperFamilyIndexed hQ W ordinaryAxes F aL (problems i) δ c)
    (fun i ↦ residual_paperContinuation_indexed
      hQ W ordinaryAxes F aL hWeight (problems i)) hB hne
  exact ⟨c,hc,fun i ↦ PaperFamilyIndexed.regular
    hQ W ordinaryAxes F aL (hGood i),hGood⟩

/-- The prescribed curvature-control ball is fixed before the common
parameter is chosen. Every original paper condition and each state index
certificate hold at the same parameter within that unchanged ball. -/
theorem exists_oneParameter_for_paperContinuations_indexed_mem_ball
    {ι : Type} [Countable ι]
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    (centre : Λ) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball centre r,
      (∀ i, PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c) ∧
      (∀ i, PaperFamilyIndexed hQ W ordinaryAxes F aL (problems i) δ c) := by
  exact exists_oneParameter_for_paperContinuations_indexed_mem_open
    hQ W ordinaryAxes F aL hWeight problems Metric.isOpen_ball ⟨centre,Metric.mem_ball_self hr⟩

end JainFirst.Unconditional.ContinuationActualIndexAttachment
