module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityOrdinary
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactSelected
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityMovingSelected

/-!
# One original parameter for the paper's retained continuation problems

A problem stores an actual continuation family, its original endpoints and
its prescribed boundary geometry. The constructors cover ordinary
stages, compact physical and final cylindrical pairs, both compact incoming
comparisons, actual selected compact members and either selected moving
comparison. Regularity means every
full original endpoint pair and every native solution, at the same weight.

The packet's already established endpoint weight gives residual regularity
for each problem. Any countable collection fixed in advance therefore has
one common regular parameter in an arbitrarily small prescribed ball.
Neither local charts, countable coverage, endpoint finiteness nor a global
regular member is assumed by the final selection theorem.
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

/-- Actual paper-proximal continuation problems on the one retained
packet. The moving constructor stores the previously selected cylindrical
member; it does not select that member again. -/
inductive PaperContinuation
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : Λ) : Type
  | ordinary (Pminus Pplus : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E)
      (K : CompactContinuationFamily (Pminus.data s) (Pplus.data s))
  | compactPhysical (i : Finset E × Bool) (K : CompactContinuationFamily (Physical i) (Physical i))
  | compactFinal (i : Finset E × Bool) (K : CompactContinuationFamily (Final i) (Final i))
  | ordinaryToIncoming (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E)
      (K : CompactContinuationFamily (P.data s) (Physical (s,false)))
  | incomingToOrdinary (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E)
      (K : CompactContinuationFamily (Physical (s,false)) (P.data s))
  | selectedCompact (pminus pplus : Λ) (i : Finset E × Bool)
      (K : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i))
  | ordinaryToSelectedIncoming (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) (p : Λ)
      (K : CompactContinuationFamily (P.data s) (Q.data p (s,false)))
  | selectedIncomingToOrdinary (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) (p : Λ)
      (K : CompactContinuationFamily (Q.data p (s,false)) (P.data s))
  | selectedMoving (s : Finset E) (he : edge ∉ s) (p b : Λ) (forward : Bool)
      (K : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a
        (retainedData hQ W p s b) forward)

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : Λ)

/-- Every solution of every complete original endpoint fibre is regular,
with the original retained section and derivative witness available. -/
def PaperFamilyRegular
    (problem : PaperContinuation hQ W ordinaryAxes F aL) (δ : ℝ) (c : Λ) : Prop :=
  match problem with
  | .ordinary Pminus Pplus s K => OrdinaryFamilyRegular G φ Pminus Pplus s K δ c
  | .compactPhysical i K => CompactPhysicalFamilyRegular G φ edge hRef Up hUp hR a i K δ c
  | .compactFinal i K => CompactFinalFamilyRegular G φ edge hRef Up hUp hR a i K δ c
  | .ordinaryToIncoming P s K => OrdinaryToIncomingFamilyRegular G φ edge hRef Up hUp hR a P s K δ c
  | .incomingToOrdinary P s K => IncomingToOrdinaryFamilyRegular G φ edge hRef Up hUp hR a P s K δ c
  | .selectedCompact pminus pplus i K => SelectedCompactFamilyRegular G φ edge pminus pplus i K δ c
  | .ordinaryToSelectedIncoming P s p K => OrdinaryToSelectedIncomingFamilyRegular G φ edge P s p K δ c
  | .selectedIncomingToOrdinary P s p K => SelectedIncomingToOrdinaryFamilyRegular G φ edge P s p K δ c
  | .selectedMoving s _ p b _ K => SelectedMovingFamilyRegular hQ W s p b K δ c

/-- Residual regularity is derived on each actual stored family from the
original packet weight. All end-jet, spectrum, permitted-visit, countability
and full-endpoint-finiteness inputs are discharged by proved geometry. -/
theorem residual_paperContinuation_regular
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    ∀ᶠ c in residual Λ, PaperFamilyRegular hQ W ordinaryAxes F aL problem δ c := by
  have hPacket := hWeight
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hEndpoints⟩ := hPacket
  have hOrd := hEndpoints.1.2.2.1
  have hCyl := hEndpoints.1.2.2.2.1
  cases problem with
  | ordinary Pminus Pplus s K =>
      exact residual_retainedOrdinaryFamily_regular G φ hOrd Pminus Pplus s K
  | compactPhysical i K =>
      exact residual_retainedCompactPhysicalFamily_regular G φ edge hRef Up hUp hR a i hCyl hQ K
  | compactFinal i K =>
      exact residual_retainedCompactFinalFamily_regular G φ edge hRef Up hUp hR a i hCyl hQ K
  | ordinaryToIncoming P s K =>
      exact residual_retainedOrdinaryToIncomingFamily_regular G φ edge hRef Up hUp hR a
        hOrd hCyl P s hQ K
  | incomingToOrdinary P s K =>
      exact residual_retainedIncomingToOrdinaryFamily_regular G φ edge hRef Up hUp hR a
        hOrd hCyl P s hQ K
  | selectedCompact pminus pplus i K =>
      exact residual_SelectedCompactFamilyRegular G φ edge hQ W hWeight pminus pplus i K
  | ordinaryToSelectedIncoming P s p K =>
      exact residual_OrdinaryToSelectedIncomingFamilyRegular G φ edge P s p hQ W hWeight K
  | selectedIncomingToOrdinary P s p K =>
      exact residual_SelectedIncomingToOrdinaryFamilyRegular G φ edge P s p hQ W hWeight K
  | selectedMoving s he p b forward K =>
      exact residual_SelectedMovingFamilyRegular hQ W s p b ordinaryAxes F aL hWeight he K

/-- One identical auxiliary parameter in the prescribed open set works
for all the original paper problems fixed in advance. No endpoint, family,
selected cylindrical member, positive weight or boundary track is replaced. -/
theorem exists_oneParameter_for_paperContinuations_mem_open
    {ι : Type} [Countable ι]
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    {B : Set Λ} (hB : IsOpen B) (hne : B.Nonempty) :
    ∃ c ∈ B, ∀ i, PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c := by
  exact exists_commonRegularParameter_mem_open
    (fun i c ↦ PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c)
    (fun i ↦ residual_paperContinuation_regular hQ W ordinaryAxes F aL hWeight (problems i)) hB hne

/-- Fixing the curvature-control ball before selection is compatible with
simultaneous regularity on every required full native continuation fibre. -/
theorem exists_oneParameter_for_paperContinuations_mem_ball
    {ι : Type} [Countable ι]
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    (centre : Λ) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball centre r,
      ∀ i, PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c := by
  exact exists_oneParameter_for_paperContinuations_mem_open hQ W ordinaryAxes F aL
    hWeight problems Metric.isOpen_ball ⟨centre,Metric.mem_ball_self hr⟩

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
