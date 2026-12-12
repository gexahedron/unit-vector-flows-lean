module

public import JainFirst.Unconditional.FixedContinuationEnergy.Ordinary
public import JainFirst.Unconditional.FixedContinuationEnergy.Ends
public import JainFirst.Unconditional.FixedContinuationEnergy.Incoming
public import JainFirst.Unconditional.FixedContinuationEnergy.Selected
public import JainFirst.Unconditional.FixedContinuationEnergy.KBound
public import JainFirst.Unconditional.ContinuationActualIndex.PaperIndexed

/-! The energy estimate at the retained member. It holds for every
parameter carrying the adopted certificates. There is no new exceptional
set to remove or parameter to choose. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.FixedContinuationEnergy

open ContinuationActualIndexAttachment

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

def PaperFamilyBounded
    (problem : PaperContinuation hQ W ordinaryAxes F aL) (δ : ℝ) (c : Λ) : Prop :=
  match problem with
  | .ordinary Pminus Pplus s heldFamily => OrdinaryFamilyBounded G φ Pminus Pplus s heldFamily δ c
  | .compactPhysical i heldFamily => CompactPhysicalFamilyBounded G φ edge hRef Up hUp hR axes i heldFamily δ c
  | .compactFinal i heldFamily => CompactFinalFamilyBounded G φ edge hRef Up hUp hR axes i heldFamily δ c
  | .ordinaryToIncoming P s heldFamily => OrdinaryToIncomingFamilyBounded G φ edge hRef Up hUp hR axes P s heldFamily δ c
  | .incomingToOrdinary P s heldFamily => IncomingToOrdinaryFamilyBounded G φ edge hRef Up hUp hR axes P s heldFamily δ c
  | .selectedCompact pminus pplus i heldFamily => SelectedCompactFamilyBounded G φ edge pminus pplus i heldFamily δ c
  | .ordinaryToSelectedIncoming P s p heldFamily => OrdinaryToSelectedIncomingFamilyBounded G φ edge P s p heldFamily δ c
  | .selectedIncomingToOrdinary P s p heldFamily => SelectedIncomingToOrdinaryFamilyBounded G φ edge P s p heldFamily δ c
  | .selectedMoving s _ p b _ heldFamily => SelectedMovingFamilyBounded hQ W s p b heldFamily δ c

theorem paper_bounded
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) (c : Λ)
    (hi : PaperFamilyIndexed hQ W ordinaryAxes F aL problem δ c) :
    PaperFamilyBounded hQ W ordinaryAxes F aL problem δ c := by
  have hPacket := hWeight
  obtain ⟨_,_,_,_,hRate,_,_,_,_,_,hEndpoints⟩ := hPacket
  have hOrd := hEndpoints.1.2.2.1
  have hCyl := hEndpoints.1.2.2.2.1
  cases problem with
  | ordinary Pminus Pplus s K =>
      exact ordinary_bounded G φ hOrd Pminus Pplus s K c hi
  | compactPhysical i K =>
      exact physical_bounded G φ edge hRef Up hUp hR axes i hCyl K c hi
  | compactFinal i K =>
      exact final_bounded G φ edge hRef Up hUp hR axes i hCyl K c hi
  | ordinaryToIncoming P s K =>
      exact ordinaryToIncoming_bounded G φ edge hRef Up hUp hR axes hOrd hCyl P s K c hi
  | incomingToOrdinary P s K =>
      exact incomingToOrdinary_bounded G φ edge hRef Up hUp hR axes hOrd hCyl P s K c hi
  | selectedCompact pminus pplus i K =>
      exact selectedCompact_bounded G φ edge hRate pminus pplus i K c hi
  | ordinaryToSelectedIncoming P s p K =>
      exact ordinaryToSelectedIncoming_bounded G φ edge P s p hOrd hRate K c hi
  | selectedIncomingToOrdinary P s p K =>
      exact selectedIncomingToOrdinary_bounded G φ edge P s p hOrd hRate K c hi
  | selectedMoving s he p b forward K =>
      exact selected_moving_bounded hQ W s p b K δ c ordinaryAxes F aL hWeight he hi

/-- Apply the estimate to a single simultaneous selection. The complete
problem list, the original weights and the ball precede this choice. -/
theorem exists_oneParameter_bounded
    {ι : Type} [Countable ι]
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    (centre : Λ) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball centre r,
      (∀ i, PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c) ∧
      (∀ i, PaperFamilyIndexed hQ W ordinaryAxes F aL (problems i) δ c) ∧
      (∀ i, PaperFamilyBounded hQ W ordinaryAxes F aL (problems i) δ c) := by
  obtain ⟨c,hc,hrg,hi⟩ := exists_oneParameter_for_paperContinuations_indexed_mem_ball
    hQ W ordinaryAxes F aL hWeight problems centre hr
  exact ⟨c,hc,hrg,hi,fun i ↦
    paper_bounded hQ W ordinaryAxes F aL hWeight (problems i) c (hi i)⟩

end JainFirst.Unconditional.FixedContinuationEnergy
