module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityPaper
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutOrdinary
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutCompactEnds
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutIncoming
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutCompactSelected
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutMovingSelected

/-!
# One original parameter retaining the paper's readout geometry

UNCOMPILED SOURCE CANDIDATE. This file is outside production and contribution
manifests. Compiler acceptance and independent source review are pending.

The original PaperContinuation type still stores the original nine kinds of
continuation problem. The strengthened predicate retains exact readout
geometry inside the same chart existential as the off-centre regularity
witness. Each case derives that certificate from its original chart
construction before the property-preserving Sard argument.

One countable collection of problems, fixed in advance, therefore admits one
common auxiliary parameter in the prescribed open set or curvature-control
ball. The forgetful theorem supplies the original regularity predicate at
that same parameter, without choosing a second chart, solution or parameter.

This stronger upstream selection cannot enrich a parameter or weak chart
that was previously fixed using only the original weaker existence theorem.
Every family, selected end member, full endpoint path, boundary track and
positive weight stored by the original problem remains unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationWeight Unconditional.OrdinaryStage
open GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
open GraphCoefficients.NativeVertexSupport NativeCylindricalMemberCapAssembly
  NativeCylindricalCommonWeightPicker Unconditional.CylindricalEndData
  Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => HilbertParameters
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : Λ)

/-- Every solution of every complete original endpoint fibre is regular,
with the original retained section, derivative and exact readout geometry in
one and the same chart witness. -/
def PaperFamilyRegularWithReadout
    (problem : PaperContinuation hQ W ordinaryAxes F aL) (δ : ℝ) (c : Λ) : Prop :=
  match problem with
  | .ordinary Pminus Pplus s K => OrdinaryFamilyRegularWithReadout G φ Pminus Pplus s K δ c
  | .compactPhysical i K => CompactPhysicalFamilyRegularWithReadout G φ edge hRef Up hUp hR a i K δ c
  | .compactFinal i K => CompactFinalFamilyRegularWithReadout G φ edge hRef Up hUp hR a i K δ c
  | .ordinaryToIncoming P s K => OrdinaryToIncomingFamilyRegularWithReadout G φ edge hRef Up hUp hR a P s K δ c
  | .incomingToOrdinary P s K => IncomingToOrdinaryFamilyRegularWithReadout G φ edge hRef Up hUp hR a P s K δ c
  | .selectedCompact pminus pplus i K => SelectedCompactFamilyRegularWithReadout G φ edge pminus pplus i K δ c
  | .ordinaryToSelectedIncoming P s p K => OrdinaryToSelectedIncomingFamilyRegularWithReadout G φ edge P s p K δ c
  | .selectedIncomingToOrdinary P s p K => SelectedIncomingToOrdinaryFamilyRegularWithReadout G φ edge P s p K δ c
  | .selectedMoving s _ p b _ K => SelectedMovingFamilyRegularWithReadout hQ W s p b K δ c

/-- Discard only the geometry certificate, keeping the identical parameter,
problem, chart and represented state in every original regularity witness. -/
theorem PaperFamilyRegularWithReadout.toPaperFamilyRegular
    {problem : PaperContinuation hQ W ordinaryAxes F aL} {δ : ℝ} {c : Λ}
    (h : PaperFamilyRegularWithReadout hQ W ordinaryAxes F aL problem δ c) :
    PaperFamilyRegular hQ W ordinaryAxes F aL problem δ c := by
  cases problem with
  | ordinary Pminus Pplus s K =>
      exact OrdinaryFamilyRegularWithReadout.toOrdinaryFamilyRegular G φ h
  | compactPhysical i K =>
      exact CompactPhysicalFamilyRegularWithReadout.toCompactPhysicalFamilyRegular
        G φ edge hRef Up hUp hR a i h
  | compactFinal i K =>
      exact CompactFinalFamilyRegularWithReadout.toCompactFinalFamilyRegular
        G φ edge hRef Up hUp hR a i h
  | ordinaryToIncoming P s K =>
      exact OrdinaryToIncomingFamilyRegularWithReadout.toOrdinaryToIncomingFamilyRegular
        G φ edge hRef Up hUp hR a P s h
  | incomingToOrdinary P s K =>
      exact IncomingToOrdinaryFamilyRegularWithReadout.toIncomingToOrdinaryFamilyRegular
        G φ edge hRef Up hUp hR a P s h
  | selectedCompact pminus pplus i K =>
      exact SelectedCompactFamilyRegularWithReadout.toSelectedCompactFamilyRegular G φ edge h
  | ordinaryToSelectedIncoming P s p K =>
      exact OrdinaryToSelectedIncomingFamilyRegularWithReadout.toOrdinaryToSelectedIncomingFamilyRegular
        G φ edge P s p h
  | selectedIncomingToOrdinary P s p K =>
      exact SelectedIncomingToOrdinaryFamilyRegularWithReadout.toSelectedIncomingToOrdinaryFamilyRegular
        G φ edge P s p h
  | selectedMoving s he p b forward K =>
      exact SelectedMovingFamilyRegularWithReadout.toSelectedMovingFamilyRegular hQ W s p b h

/-- Residual regularity is derived on each actual stored family from the
original packet weight. All end-jet, spectrum, permitted-visit, countability
and full-endpoint-finiteness inputs are discharged by proved geometry. -/
theorem residual_paperContinuation_regular_withReadoutGeometry
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    ∀ᶠ c in residual Λ, PaperFamilyRegularWithReadout hQ W ordinaryAxes F aL problem δ c := by
  have hPacket := hWeight
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hEndpoints⟩ := hPacket
  have hOrd := hEndpoints.1.2.2.1
  have hCyl := hEndpoints.1.2.2.2.1
  cases problem with
  | ordinary Pminus Pplus s K =>
      exact residual_OrdinaryFamilyRegularWithReadout G φ hOrd Pminus Pplus s K
  | compactPhysical i K =>
      exact residual_CompactPhysicalFamilyRegularWithReadout G φ edge hRef Up hUp hR a i hCyl hQ K
  | compactFinal i K =>
      exact residual_CompactFinalFamilyRegularWithReadout G φ edge hRef Up hUp hR a i hCyl hQ K
  | ordinaryToIncoming P s K =>
      exact residual_OrdinaryToIncomingFamilyRegularWithReadout G φ edge hRef Up hUp hR a
        hOrd hCyl P s hQ K
  | incomingToOrdinary P s K =>
      exact residual_IncomingToOrdinaryFamilyRegularWithReadout G φ edge hRef Up hUp hR a
        hOrd hCyl P s hQ K
  | selectedCompact pminus pplus i K =>
      exact residual_SelectedCompactFamilyRegularWithReadout G φ edge hQ W hWeight pminus pplus i K
  | ordinaryToSelectedIncoming P s p K =>
      exact residual_OrdinaryToSelectedIncomingFamilyRegularWithReadout G φ edge P s p hQ W hWeight K
  | selectedIncomingToOrdinary P s p K =>
      exact residual_SelectedIncomingToOrdinaryFamilyRegularWithReadout G φ edge P s p hQ W hWeight K
  | selectedMoving s he p b forward K =>
      exact residual_SelectedMovingFamilyRegularWithReadout hQ W s p b ordinaryAxes F aL hWeight he K

/-- One identical auxiliary parameter in the prescribed open set works
for all the original paper problems fixed in advance. No endpoint, family,
selected cylindrical member, positive weight or boundary track is replaced. -/
theorem exists_oneParameter_for_paperContinuations_withReadoutGeometry_mem_open
    {ι : Type} [Countable ι]
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    {B : Set Λ} (hB : IsOpen B) (hne : B.Nonempty) :
    ∃ c ∈ B, ∀ i, PaperFamilyRegularWithReadout hQ W ordinaryAxes F aL (problems i) δ c := by
  exact exists_commonRegularParameter_mem_open
    (fun i c ↦ PaperFamilyRegularWithReadout hQ W ordinaryAxes F aL (problems i) δ c)
    (fun i ↦ residual_paperContinuation_regular_withReadoutGeometry hQ W ordinaryAxes F aL hWeight (problems i)) hB hne

/-- Fixing the curvature-control ball before selection is compatible with
simultaneous regularity on every required full native continuation fibre. -/
theorem exists_oneParameter_for_paperContinuations_withReadoutGeometry_mem_ball
    {ι : Type} [Countable ι]
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    (centre : Λ) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball centre r,
      ∀ i, PaperFamilyRegularWithReadout hQ W ordinaryAxes F aL (problems i) δ c := by
  exact exists_oneParameter_for_paperContinuations_withReadoutGeometry_mem_open hQ W ordinaryAxes F aL
    hWeight problems Metric.isOpen_ball ⟨centre,Metric.mem_ball_self hr⟩

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
