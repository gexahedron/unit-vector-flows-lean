module

public import JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
public import JainFirst.Pairwise.NativeCylindricalRetainedDiagonalTransfer
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Unconditional.OrdinaryStage.Selection

/-!
# Pick the original local packet at the combined cylindrical cap

Intersect the actual-member endpoint cap, the every-certified-product-frame
window, and the proved diagonal-transfer cap *before* selecting the original
local packet. In particular a bound in one realized frame is never used as
a bound in every frame or below a different existential cap. The given
cylindrical height, end collar, `Q` and family are retained, independently of
the given ordinary-stage axes. The bounded selector is invoked once and its
entire original acceptance is returned.
-/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeBaseStage
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalJointCapAssembly
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeCylindricalRetainedDiagonal
  JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Escape
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Diagonal
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData.Selection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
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
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow T
local notation "RD" => RemainingDart edge
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef Up hUp a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "Fam" => retainedEndFamily (hQ := hQ) (W := T)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

/-- The actual full every-certified-product-frame assertion at this supplied
weight. It is not the weaker choice of one realized chart per strip. -/
def CertifiedProductFrameWeight (δ : ℝ) : Prop :=
  ∀ (p : HilbertParameters) (s : Finset E) (b : HilbertParameters)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (_hprof : profile = (WB).outgoingProfile ∨
      (profile = (WB).incomingProfile ∧ edge ∉ s))
    {input output : HamiltonianChord (retainedData hQ T p s b) (L₀ profile) (L₁ s)}
    (u : Strip (retainedData hQ T p s b) input output),
    ProductFrameFredholmAt RD (retainedData hQ T p s b)
      (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ hprofile)
      (upperEmbedding_range edge hR s) u δ

/-- Only conditional diagonal transfer: the end regularity hypothesis
must still be obtained for the same selected end parameter. -/
def DiagonalTransferWeight (δ : ℝ) : Prop :=
  ∀ p : HilbertParameters, EndsRegular G φ edge hR (Q.data p) δ →
    EndsDiagonalRegular G φ edge hRef Up hUp hR T a Q.data Fam δ p
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) (fun _ ↦ True) ∧
      EndsDiagonalRegular G φ edge hRef Up hUp hR T a Q.data Fam δ p
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) (fun s ↦ edge ∉ s)

/-- All weight-dependent conclusions, on the one supplied packet and the
literal retained cylindrical families. In particular the ordinary
continuation conditions quantify over that same class of ordinary families. -/
def OriginalPacketCylindricalWeight
    (axes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) (δ : ℝ) : Prop :=
  EndTupleWeight G φ edge hR a U Q δ ∧
  JointWindowWeight hQ T δ ∧ BufferedPlanarWeight T δ ∧
  CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ ∧
  CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ ∧
  (∀ s : Finset E, EdgeMemberSpectralRateWeight hQ T s
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ) ∧
  (∀ s : Finset E, edge ∉ s → EdgeMemberSpectralRateWeight hQ T s
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) ∧
  CertifiedProductFrameWeight hQ T δ ∧ DiagonalTransferWeight hQ T δ ∧
  Nonempty (OrdinaryStageFamily G φ axes F aL) ∧
  ContinuationFamilyEndpointsFixed G φ (a := axes) (F := F)
    (aL := aL) edge hRef Up hUp hR T a δ

/-- The full original cap contract, strengthened to make both downstream
bounds explicit at every allowed weight, before choosing a packet. -/
theorem exists_completeCylindricalWeightCap
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      ∀ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        OriginalPacketCylindricalWeight hQ T axes F aL δ := by
  obtain ⟨βA, hβA, hA⟩ := exists_jointRetainedCap_with_memberSpectralRates hQ T hU
    axes ha hε hπ
  obtain ⟨βF, hβF, hF⟩ := retained_productFrame_window hQ T hU
  obtain ⟨βD, hβD, hD⟩ := retainedDiagonalTransfer hQ T hU
  refine ⟨min βA (min βF βD), lt_min hβA (lt_min hβF hβD), fun δ hδ hδβ F aL ↦ ?_⟩
  have hδA : δ < βA := hδβ.trans_le (min_le_left _ _)
  have hδF : δ < βF := hδβ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδD : δ < βD := hδβ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hEnd, hWin, hPlanar, hSpectral, hRate, hOut, hIn, hCont⟩ := hA δ hδ hδA
  exact ⟨hEnd, hWin, hPlanar, hSpectral, hRate, hOut, hIn, hF δ hδ hδF, hD δ hδ hδD,
    ordinaryStageFamilyNonempty G φ ⟨edge⟩ axes ha F aL hε hπ,
    hCont F aL⟩

/-- Invoke the given bounded original packet selector exactly once below
the fully assembled cap. All subsequent deductions use its literal `F`,
`aL` and `δ`; no ordinary family or cylindrical member is replaced. -/
theorem exists_originalPacket_at_completeCylindricalWeight
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (select : ∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F aL) :
    ∃ β > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F aL ∧
        OriginalPacketCylindricalWeight hQ T axes F aL δ := by
  obtain ⟨β, hβ, hCap⟩ := exists_completeCylindricalWeightCap hQ T hU axes ha hε hπ
  obtain ⟨rate, hRate, δ, hδ, hδβ, F, aL, hPacket⟩ := select β hβ
  exact ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hCap δ hδ hδβ F aL⟩

/-- Specialization to the existing unconditional original packet selector. -/
theorem select_originalPacket_at_completeCylindricalWeight
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F aL ∧
        OriginalPacketCylindricalWeight hQ T axes F aL δ :=
  exists_originalPacket_at_completeCylindricalWeight hQ T hU axes ha hε hπ
    (originalLocalPacket_selector ε hε hπ)

/-- The selected weight is already in both end caps. If the retained
collar has the proved escape property, the single residual end-tuple set
at this exact weight also supplies both diagonal regularity consumers,
without a new cap or a parameter selection. -/
theorem endTuple_and_diagonal_residual_of_originalPacketWeight
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (hEsc : CollarEscapes G edge hRef Up hUp hR a U)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ T axes F aL δ) :
    ∀ᶠ p in residual HilbertParameters,
      EndTupleRegular G φ edge hRef Up hUp hR a U Q p δ ∧
      EndsDiagonalRegular G φ edge hRef Up hUp hR T a Q.data Fam δ p
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) (fun _ ↦ True) ∧
      EndsDiagonalRegular G φ edge hRef Up hUp hR T a Q.data Fam δ p
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) (fun s ↦ edge ∉ s) := by
  rcases hWeight with ⟨hEnd, _, _, _, _, _, _, _, hDiag, _, _⟩
  have hResidual := endTupleResidual_of_collarEscapes G φ edge hR a
    (retained_seed_endpoints hQ) (retained_seed_chords_finite hQ) U hU hEsc Q δ hEnd
  filter_upwards [hResidual] with p hp
  exact ⟨hp, hDiag p hp⟩

end JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

/-- info: 'JainFirst.Pairwise.NativeCylindricalCommonWeightPicker.exists_completeCylindricalWeightCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalCommonWeightPicker.exists_completeCylindricalWeightCap

/-- info: 'JainFirst.Pairwise.NativeCylindricalCommonWeightPicker.select_originalPacket_at_completeCylindricalWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalCommonWeightPicker.select_originalPacket_at_completeCylindricalWeight

/-- info: 'JainFirst.Pairwise.NativeCylindricalCommonWeightPicker.endTuple_and_diagonal_residual_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalCommonWeightPicker.endTuple_and_diagonal_residual_of_originalPacketWeight
