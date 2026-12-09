module

public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Paper
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactSelected
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedEndJets
import all JainFirst.Unconditional.ContinuationEndJets.CompactContinuation

/-!
# End-rate suppliers for all nine original continuation problems

Every supplier is read from the given `OriginalPacketCylindricalWeight`.
The compact selected endpoints use `Q.data p i`; the moving endpoints use
the literal `retainedData hQ W p s b` and the buffered outgoing/incoming
profiles of the stored family.  The resulting rates are above the original
weight, including for the autonomous endpoint strip in a breaking.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.ContinuationEndJets JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

section Compact

/-- Ordinary endpoints, including the protected empty stage, supply the
original rates at every exact continuation collar. -/
theorem ordinary_endpointRateSupplier
    {ordinaryAxes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : Λ}
    (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ) :
    EndpointRateSupplier (P.data s) G.vertexConstraint (edgeStage s) δ := by
  intro K out s₀ hExact lower upper input output hLow hUpperEnd u g hg
  exact ordinaryStage_endJetsAt G φ P s hOrd out hExact hLow hUpperEnd u g hg

/-- The literal original physical cylindrical endpoint supplies its rate. -/
theorem physical_endpointRateSupplier (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef Up hUp hR a δ) :
    EndpointRateSupplier (Physical i) G.vertexConstraint (Y i).support δ := by
  intro K out s₀ hExact lower upper input output hLow hUpperEnd u g hg
  exact cylindricalCompact_physical_endJetsAt G φ edge hRef Up hUp hR a i hCyl
    out hExact hLow hUpperEnd u g hg

/-- The original final-time endpoint supplies its rate on its moved
lower brane, without replacing the complete chord path. -/
theorem final_endpointRateSupplier (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef Up hUp hR a δ) :
    EndpointRateSupplier (Final i)
      (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support δ := by
  intro K out s₀ hExact lower upper input output hLow hUpperEnd u g hg
  exact cylindricalCompact_final_endJetsAt G φ edge hRef Up hUp hR a i hCyl
    out hExact hLow hUpperEnd u g hg

/-- A selected compact endpoint uses the selected member's own witness. -/
theorem selectedCompact_endpointRateSupplier (p : Λ) (i : Finset E × Bool) {δ : ℝ}
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ) :
    EndpointRateSupplier (Q.data p i) G.vertexConstraint (Y i).support δ := by
  intro K out s₀ hExact lower upper input output hLow hUpperEnd u g hg
  exact selectedCompact_endJetsAt G φ edge hRate p i out hExact hLow hUpperEnd u g hg

end Compact

section Moving

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance residualPaperTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR small

local instance residualPaperTraceManifold :
    IsManifold IT ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR small

/-- One actual buffered profile gives a supplier for all exact collars
of its selected moving member, including autonomous endpoint strips. -/
theorem retainedProfile_endpointRateSupplier (s : Finset E) (p b : Λ)
    {profile : ℝ → ℝ} (hp : ContDiff ℝ ∞ profile) {δ : ℝ}
    (hRate : EdgeMemberSpectralRateWeight hQ W s hp δ) :
    EndpointRateSupplier (retainedData hQ W p s b)
      (lowerBrane G φ edge (Physical (∅, false)) hp).support
      (upperBrane edge hR s).support δ := by
  let LB := lowerBrane G φ edge (Physical (∅, false)) hp
  let UB := upperBrane edge hR s
  let _ : LB.model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ)).prod
      (JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexModel V)).Boundaryless
  let _ : IsManifold LB.model ∞ LB.carrier :=
    lowerBrane_isManifold G φ edge (Physical (∅, false)) hp
  let _ : UB.model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold UB.model ∞ UB.carrier := upperBrane_isManifold edge hR s
  intro K out s₀ hExact lower upper input output hLow hUpperEnd u g hg
  obtain ⟨x, y, hx, hy, Wrate, hδW⟩ := (hRate p b g).2 out
  refine ⟨Wrate.rate, Wrate.rate_pos, hδW, ?_⟩
  exact exists_zeroHContinuation_endJets_of_witness
    (SmoothTwoForm.IsSymplectic.prod GraphTrace.cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic (RemainingDart edge)))
    (retainedData_hamiltonian_zero hQ W s p b) rfl rfl
    (lowerBrane_isLagrangian G φ edge (Physical (∅, false)) hp)
    (upperBrane_isLagrangian edge hR s) out hExact hLow hUpperEnd u g hg hx hy Wrate

/-- Both ordered endpoint suppliers of the actual selected moving
family.  The stored collar identities determine which profile belongs
to each end in either direction. -/
theorem selectedMoving_rateSuppliers (s : Finset E) (p b : Λ) (forward : Bool)
    (K : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a
      (retainedData hQ W p s b) forward) {δ : ℝ}
    (hOut : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (hIn : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    BreakingRateSuppliers (retainedData hQ W p s b) (retainedData hQ W p s b)
      (movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support
      (movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
      (upperBrane edge hR s).support δ := by
  constructor
  · rw [K.lower_negative_collar chordStart (Or.inl rfl)]
    cases forward <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact retainedProfile_endpointRateSupplier hQ W s p b
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) hIn
    · exact retainedProfile_endpointRateSupplier hQ W s p b
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) hOut
  · rw [K.lower_positive_collar chordFinish (Or.inl rfl)]
    cases forward <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact retainedProfile_endpointRateSupplier hQ W s p b
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) hOut
    · exact retainedProfile_endpointRateSupplier hQ W s p b
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) hIn

end Moving

/-- Original endpoint rate suppliers, branch by branch for precisely
the nine stored paper continuation problems.  Family parameters remain
unrestricted, since a supplier applies to every exact-collar member. -/
def PaperRateSuppliers (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) : Prop :=
  match problem with
  | .ordinary Pm Pp s _ =>
      BreakingRateSuppliers (Pm.data s) (Pp.data s)
        G.vertexConstraint (edgeStage s) G.vertexConstraint (edgeStage s) δ
  | .compactPhysical i _ =>
      BreakingRateSuppliers (Physical i) (Physical i)
        G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support δ
  | .compactFinal i _ =>
      BreakingRateSuppliers (Final i) (Final i)
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support δ
  | .ordinaryToIncoming P s _ =>
      BreakingRateSuppliers (P.data s) (Physical (s, false))
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support δ
  | .incomingToOrdinary P s _ =>
      BreakingRateSuppliers (Physical (s, false)) (P.data s)
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support δ
  | .selectedCompact pm pp i _ =>
      BreakingRateSuppliers (Q.data pm i) (Q.data pp i)
        G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support δ
  | .ordinaryToSelectedIncoming P s p _ =>
      BreakingRateSuppliers (P.data s) (Q.data p (s, false))
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support δ
  | .selectedIncomingToOrdinary P s p _ =>
      BreakingRateSuppliers (Q.data p (s, false)) (P.data s)
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support δ
  | .selectedMoving s _ p b forward _ =>
      BreakingRateSuppliers (retainedData hQ W p s b) (retainedData hQ W p s b)
        (movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
        (upperBrane edge hR s).support
        (movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
        (upperBrane edge hR s).support δ

/-- Every original paper continuation problem has the two suppliers at
its original selected weight.  Combining these with the exact collars
and `negative_matchedEndJets` / `positive_matchedEndJets` gives the same
strictly larger decay rate for both pieces of every allowed breaking. -/
theorem paperRateSuppliers (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperRateSuppliers hQ W ordinaryAxes F aL δ problem := by
  obtain ⟨_, _, _, _, hRate, hOut, hIn, _, _, _, hCont⟩ := hWeight
  have hOrd := hCont.1.2.2.1
  have hCyl := hCont.1.2.2.2.1
  cases problem with
  | ordinary Pm Pp s K =>
      exact ⟨ordinary_endpointRateSupplier Pm s (hOrd Pm),
        ordinary_endpointRateSupplier Pp s (hOrd Pp)⟩
  | compactPhysical i K =>
      exact ⟨physical_endpointRateSupplier i hCyl, physical_endpointRateSupplier i hCyl⟩
  | compactFinal i K =>
      exact ⟨final_endpointRateSupplier i hCyl, final_endpointRateSupplier i hCyl⟩
  | ordinaryToIncoming P s K =>
      refine ⟨?_, physical_endpointRateSupplier (s, false) hCyl⟩
      rw [NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s]
      exact ordinary_endpointRateSupplier P s (hOrd P)
  | incomingToOrdinary P s K =>
      refine ⟨physical_endpointRateSupplier (s, false) hCyl, ?_⟩
      rw [NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s]
      exact ordinary_endpointRateSupplier P s (hOrd P)
  | selectedCompact pm pp i K =>
      exact ⟨selectedCompact_endpointRateSupplier pm i hRate,
        selectedCompact_endpointRateSupplier pp i hRate⟩
  | ordinaryToSelectedIncoming P s p K =>
      refine ⟨?_, selectedCompact_endpointRateSupplier p (s, false) hRate⟩
      rw [NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s]
      exact ordinary_endpointRateSupplier P s (hOrd P)
  | selectedIncomingToOrdinary P s p K =>
      refine ⟨selectedCompact_endpointRateSupplier p (s, false) hRate, ?_⟩
      rw [NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s]
      exact ordinary_endpointRateSupplier P s (hOrd P)
  | selectedMoving s he p b forward K =>
      exact selectedMoving_rateSuppliers hQ W s p b forward K (hOut s) (hIn s he)

end JainFirst.Unconditional.ContinuationPreglueResidual
