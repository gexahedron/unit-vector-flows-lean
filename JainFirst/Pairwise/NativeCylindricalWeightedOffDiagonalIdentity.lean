module

public import JainFirst.Pairwise.NativeCylindricalWeightGraphSum
public import JainFirst.Pairwise.NativeCylindricalWeightMatrix
public import JainFirst.Unconditional.CylindricalEndBlocks.Carriers
import all JainFirst.Unconditional.CylindricalEndBlocks.Carriers
import all JainFirst.Unconditional.CrossBlock.CrossIncoming
import all JainFirst.Pairwise.NativeCylindricalWeightGraphSum

/-! The actual off-diagonal block square on the original selected
cylindrical member. The character and the two literal incoming fibres
are unchanged from the paper count and the selected broken weights. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalWeightedBoundary

open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalAlignedChords
  JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Pairwise.NativeCylindricalFactor
  JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional
  JainFirst.Pairwise.NativeCylindricalProfileMassSelected
  JainFirst.Pairwise.NativeCylindricalBroken
  JainFirst.Unconditional.CylindricalEndBlocks
  JainFirst.Unconditional.CrossBlock
  JainFirst.Unconditional.CrossBlock.Confined
  StripCompactness
  JainFirst.Unconditional.CrossBlock.RetainedMember JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeBaseStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalJointCapAssembly
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity
  JainFirst.Unconditional
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Escape
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Aligned

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (T : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow T
local notation "RD" => RemainingDart edge
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "Lower" => compactSupport edge (originalMovedLower G hRef Up hUp a)
set_option quotPrecheck false in
local notation "L₀" => cobordismFixedBoundaryLower (WB).incomingProfile Lower
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
set_option quotPrecheck false in
local notation "hprofile" => contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
local notation "j₀" => lowerEmbedding G φ edge P₀ hprofile
local notation "j₁" s:max => upperEmbedding edge hR s
local notation "hRange₀" => lowerEmbedding_range G φ edge P₀ hprofile
local notation "hRange₁" s:max => upperEmbedding_range edge hR s


local notation "A" p:max s:max b:max => retainedData hQ T p s b
local notation "Chord" p:max s:max b:max => HamiltonianChord (A p s b) L₀ (L₁ s)
local notation "StageChord" p:max s:max =>
  HamiltonianChord (Q.data p (s, false)) G.vertexConstraint (edgeStage s)
local notation "moved" => chordTimeOneHomeomorph P₀ (sphereProductForm_isSymplectic (Dart E))
local notation "movedHomotopy" => chordTimeOneHomotopic P₀ (sphereProductForm_isSymplectic (Dart E))
set_option quotPrecheck false in
local notation:max "originalWeight" s:max => Characters.movingWeight G φ edge moved movedHomotopy hR
  (Fact.out (p := R < 1 / 8)) s (NativeCylindricalTestWindow.incomingProfile WB)

/-- The literal original upper and lower diagonal count blocks and
off-diagonal count, on the two incoming fibres of this selected member. -/
def SelectedIncomingOffDiagonalIdentity {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters) : Prop :=
  ∀ (hs : edge ∉ s) {K : Type} [Field K] [CharP K 2] (f : E → Kˣ),
    ∃ hFinite : ∀ i o : Chord p s b, Finite (IncomingWeightedRigid hQ T S s hs b i o),
      let e := incomingChordSumEquiv hQ T p s hs b
      let U₀ := StageChord p (insert edge s)
      let W₀ := StageChord p s
      let _ : Fintype U₀ := @Fintype.ofFinite _ (member_endChords_finite hQ p (insert edge s, false))
      let _ : Fintype W₀ := @Fintype.ofFinite _ (member_endChords_finite hQ p (s, false))
      let _ : Fintype (Chord p s b) := Fintype.ofEquiv _ e
      let _ : ∀ i o : Chord p s b, Fintype (IncomingWeightedRigid hQ T S s hs b i o) :=
        fun i o ↦ @Fintype.ofFinite _ (hFinite i o)
      let count : Chord p s b → Chord p s b → K := fun i o ↦
        ∑ q : IncomingWeightedRigid hQ T S s hs b i o,
          ((originalWeight s f q.val.polygonClass : Kˣ) : K)
      let dU : Matrix U₀ U₀ K := fun y x ↦ count (e (Sum.inl x)) (e (Sum.inl y))
      let aUW : Matrix U₀ W₀ K := fun y x ↦ count (e (Sum.inr x)) (e (Sum.inl y))
      let dW : Matrix W₀ W₀ K := fun y x ↦ count (e (Sum.inr x)) (e (Sum.inr y))
      dU.mulVecLin.comp aUW.mulVecLin + aUW.mulVecLin.comp dW.mulVecLin = 0

/-- Apply finite boundary parity on the actual native compactification,
then sum by the complete intermediate chord carrier. -/
theorem selected_incoming_offDiagonalIdentity {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters)
    (hReg : SelectedStageParameterRegular hQ T S s b)
    (hComp : SelectedIncomingCompactification hQ T S s b) :
    SelectedIncomingOffDiagonalIdentity hQ T S s b := by
  classical
  intro hs K _ _ f
  obtain ⟨hFinite, hGeom⟩ := selected_incoming_faceWeights_zero hQ T S s hs b hReg hComp f
  refine ⟨hFinite, ?_⟩
  let e := incomingChordSumEquiv hQ T p s hs b
  let U₀ := StageChord p (insert edge s)
  let W₀ := StageChord p s
  let : Fintype U₀ := @Fintype.ofFinite _ (member_endChords_finite hQ p (insert edge s, false))
  let : Fintype W₀ := @Fintype.ofFinite _ (member_endChords_finite hQ p (s, false))
  let : Fintype (Chord p s b) := Fintype.ofEquiv _ e
  let : ∀ i o : Chord p s b, Fintype (IncomingWeightedRigid hQ T S s hs b i o) :=
    fun i o ↦ @Fintype.ofFinite _ (hFinite i o)
  let w : ∀ {i o : Chord p s b}, IncomingWeightedRigid hQ T S s hs b i o → K :=
    fun q ↦ (originalWeight s f q.val.polygonClass : Kˣ)
  apply offDiagonal_comp_eq_zero_of_pair_sums e (IncomingWeightedRigid hQ T S s hs b) w
  intro y x
  have hCross : CrossIncomingEnds WB (e (Sum.inr x)) (e (Sum.inl y)) := by
    exact Or.inl ⟨incomingFullChord_planar hQ T p s hs b 0 x,
      incomingFullChord_planar hQ T p s hs b 1 y⟩
  let : Fintype (IncomingWeightedFace hQ T S s hs b (e (Sum.inr x)) (e (Sum.inl y))) :=
    inferInstanceAs (Fintype (Σ m : Chord p s b,
      IncomingWeightedRigid hQ T S s hs b m (e (Sum.inl y)) ×
      IncomingWeightedRigid hQ T S s hs b (e (Sum.inr x)) m))
  have hz := hGeom hCross
  rw [finsum_eq_sum_of_fintype] at hz
  exact hz

/-- The paper off-diagonal identity on the original once-selected members.
The same package includes the original regularity, concentration and exact boundary. -/
theorem select_originalPacket_regularCylindricalMembers_weighted_identity
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (hEsc : CollarEscapes G edge hRef Up hUp hR a U)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (endAllowed : Set HilbertParameters)
    (hEndOpen : IsOpen endAllowed) (hEndNe : endAllowed.Nonempty)
    (allowed : Finset E → Set HilbertParameters)
    (hOpen : ∀ s, IsOpen (allowed s)) (hNe : ∀ s, (allowed s).Nonempty) :
    ∃ β > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F aL ∧
        OriginalPacketCylindricalWeight hQ T axes F aL δ ∧
        RetainedStationaryRegularAt hQ T δ ∧
        (∀ p : HilbertParameters, RetainedCrossRegularAt hQ T δ p) ∧
        ∃ pStar ∈ endAllowed,
          EndTupleRegular G φ edge hRef Up hUp hR a U Q pStar δ ∧
          SelectedDiagonalLevelRegularAt hQ T pStar δ ∧
          ∃ (S : RetainedSelectionWindows hQ T pStar δ) (bStar : Finset E → HilbertParameters),
            (∀ s, bStar s ∈ allowed s) ∧
            (∀ s, SelectedStageParameterRegular hQ T S s (bStar s)) ∧
            (∀ s, SelectedStageCrossIncomingNoConcentration hQ T S s (bStar s)) ∧
            (∀ s, SelectedStageProfileConcentrationEmpty hQ T S s (bStar s)) ∧
            (∀ s, SelectedIncomingCompactification hQ T S s (bStar s)) ∧
            ∀ s, SelectedIncomingOffDiagonalIdentity hQ T S s (bStar s) := by
  obtain ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
      pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll, hNoConc, hProf, hComp⟩ :=
    select_originalPacket_regularCylindricalMembers_compactification hQ T hU hEsc axes ha hε hπ
      endAllowed hEndOpen hEndNe allowed hOpen hNe
  exact ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
    pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll, hNoConc, hProf, hComp,
    fun s ↦ selected_incoming_offDiagonalIdentity hQ T S s (bStar s) (hAll s) (hComp s)⟩


end JainFirst.Pairwise.NativeCylindricalWeightedBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalWeightedBoundary.selected_incoming_offDiagonalIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalWeightedBoundary.selected_incoming_offDiagonalIdentity

/-- info: 'JainFirst.Pairwise.NativeCylindricalWeightedBoundary.select_originalPacket_regularCylindricalMembers_weighted_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalWeightedBoundary.select_originalPacket_regularCylindricalMembers_weighted_identity

