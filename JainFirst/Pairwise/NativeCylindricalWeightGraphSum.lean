module

public import JainFirst.Pairwise.NativeCylindricalWeightBoundarySum
public import JainFirst.Pairwise.NativeCylindricalWeightInterior
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
public import JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsRetained
import all JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
import all JainFirst.Pairwise.NativeCylindricalTestConfiguration
import all JainFirst.Pairwise.NativeCylindricalTestProfiles
import all JainFirst.Floer.StripTopologyCore

/-! A zero weighted sum over the actual prescribed cross-incoming
index-two boundary, with the original retained geometry and weight. -/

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
  JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights
  JainFirst.Pairwise.NativeCylindricalBroken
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
local notation "moved" => chordTimeOneHomeomorph P₀ (sphereProductForm_isSymplectic (Dart E))
local notation "movedHomotopy" => chordTimeOneHomotopic P₀ (sphereProductForm_isSymplectic (Dart E))
set_option quotPrecheck false in
local notation:max "originalWeight" s:max => Characters.movingWeight G φ edge moved movedHomotopy hR
  (Fact.out (p := R < 1 / 8)) s (NativeCylindricalTestWindow.incomingProfile WB)

/-- The literal original ambient rigid-orbit carrier used by the
weighted incoming matrix, including equal exterior chord labels. -/
abbrev IncomingWeightedRigid {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (hs : edge ∉ s)
    (b : HilbertParameters) (i o : Chord p s b) :=
  ↥(selectedCylindricalIndexQuotient RD j₀ (j₁ s) hRange₀ (hRange₁ s) (S.inSelect s hs b) i o 1)

/-- The rigid-pair contribution to the chosen original cross-incoming
entry, with the literal inverse-circulation weight on both factors. -/
abbrev IncomingWeightedFace {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (hs : edge ∉ s)
    (b : HilbertParameters) (i o : Chord p s b) :=
  SelectedCylindricalIndexTwoFaces RD j₀ (j₁ s) hRange₀ (hRange₁ s) (S.inSelect s hs b) i o

/-- All required rigid carriers are finite and the original sum of
actual broken-end weights vanishes for every cross-incoming entry. The
given compactification is the verified one for these SAME choices. -/
theorem selected_incoming_faceWeights_zero {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (hs : edge ∉ s) (b : HilbertParameters)
    (hReg : SelectedStageParameterRegular hQ T S s b)
    (hComp : SelectedIncomingCompactification hQ T S s b)
    {K : Type} [Field K] [CharP K 2] (f : E → Kˣ) :
    (∀ i o : Chord p s b, Finite (IncomingWeightedRigid hQ T S s hs b i o)) ∧
    ∀ {input output : Chord p s b}, CrossIncomingEnds WB input output →
      (∑ᶠ pair : IncomingWeightedFace hQ T S s hs b input output,
        ((originalWeight s f pair.2.1.val.polygonClass : Kˣ) : K) *
          ((originalWeight s f pair.2.2.val.polygonClass : Kˣ) : K)) = 0 := by
  classical
  let datum := A p s b
  let selection : RetainedMemberSelection hQ T hprofile p s b
      (S.inRadius s hs) (S.inLimit s hs) := S.inSelect s hs b
  have hC₀ : IsClosed L₀ :=
    Eq.mp (congrArg IsClosed hRange₀)
      (lowerEmbedding_isProperMap G φ edge P₀ hprofile).isClosedMap.isClosed_range
  have hC₁ : IsClosed (L₁ s) :=
    Eq.mp (congrArg IsClosed (hRange₁ s))
      (upperEmbedding_isProperMap edge hR s).isClosedMap.isClosed_range
  have hPL : range (movedLowerEmbedding G φ edge (P₀)) = Lower := by
    rw [originalMovedLower_eq_finalLower G hRef Up hUp a (∅, false)]
    simpa only [movedLowerEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      movedLowerParam_range G φ edge (P₀)
  have hQL : range (remainingEmbedding edge s) = remainingStage edge s := by
    simpa only [remainingEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      remainingParam_range edge s
  have hClosedP := movedLowerEmbedding_range_isClosed G φ edge (P₀)
  have hLagP := (movedLowerParam_isLagrangian G φ edge (P₀)).isLagrangianMap
  have hCost : FrozenBubbleCost RD datum L₀ (L₁ s) := by
    have h := frozenBubbleCost_literal RD hR (Fact.out (p := R < 1 / 8)) hprofile
      (movedLowerEmbedding G φ edge (P₀)) hClosedP
      (by simpa only [movedLowerEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hLagP)
      (remainingEmbedding edge s)
      (movedLower_factorEvenPeriods G φ edge (P₀))
      (remaining_factorEvenPeriods edge s) datum
    simpa only [hPL, hQL, NativeCylindricalTestWindow.incomingProfile, cylindricalTestIncomingProfile] using h

  have hEI : RelativeChainEnergyIndex RD j₀ (j₁ s) hRange₀ (hRange₁ s) selection :=
    retainedData_incoming_relativeChainEnergyIndex hQ T s p b hs selection
  have hK := isCompact_nativeCompactWindow RD WB
  have hZero := retainedData_hamiltonian_zero hQ T s p b
  have hLag₀ := lowerEmbedding_isLagrangian G φ edge P₀ hprofile
  have hLag₁ := upperEmbedding_isLagrangian edge hR s
  have hTrans := retained_incoming_tangent_isCompl G φ edge hR WB hRef Up hUp a
    (retained_seed_endpoints hQ) s hs
  let : Finite (Chord p s b) := retainedData_incoming_chords_finite hQ T s p b hs
  have hFin (i o : Chord p s b) : Finite (IncomingWeightedRigid hQ T S s hs b i o) :=
    (NativeCylindricalRigid.selectedIndexOneQuotient_finite_of_window RD j₀ (j₁ s)
      hRange₀ (hRange₁ s) selection hEI (hReg.2 hs) hK
      (fun z ↦ retained_incoming_range_subset hQ T s p b z) hCost hZero (S.inLimit_le s hs)
      hLag₀ hLag₁ hC₀ hC₁ (retainedData_incoming_chords_finite hQ T s p b hs)
      (fun _ x y hx hy ↦ hTrans x y (hx.trans hy.symm)) (input := i) (output := o)).to_subtype
  refine ⟨hFin, ?_⟩
  intro input output hCross
  let : ∀ i o : Chord p s b, Finite (IncomingWeightedRigid hQ T S s hs b i o) := hFin
  let : Finite (IncomingWeightedFace hQ T S s hs b input output) := by
    change Finite (Σ mid : Chord p s b,
      IncomingWeightedRigid hQ T S s hs b mid output × IncomingWeightedRigid hQ T S s hs b input mid)
    infer_instance
  let : Fintype (IncomingWeightedFace hQ T S s hs b input output) := Fintype.ofFinite _
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  let weight (i o : Chord p s b) (q : Floer.StripModuli i o) : K :=
    (originalWeight s f q.polygonClass : Kˣ)
  have hc : Continuous (weight input output) := by
    apply continuous_quotient_label_of_native_map_close RD
    obtain ⟨ε,hε,hClose⟩ := exists_pos_polygonClass_eq_of_native_map_close RD j₀ (j₁ s)
      hRange₀ (hRange₁ s) hZero hC₀ hC₁ hK
      (fun z : Strip datum input output ↦ retained_incoming_range_subset hQ T s p b z)
    refine ⟨ε,hε,?_⟩
    intro u v hu hv hUV
    change (originalWeight s f (stripPoint datum input output ⟨u,hu⟩).polygonClass : Kˣ).val =
      (originalWeight s f (stripPoint datum input output ⟨v,hv⟩).polygonClass : Kˣ).val
    simp only [NativeInterface.V2.stripPoint, Floer.StripModuli.polygonClass_mk, hClose u v hUV]
  rw [finsum_eq_sum_of_fintype]
  apply sum_native_pair_weights_eq_zero RD j₀ (j₁ s) hRange₀ (hRange₁ s) selection weight
    (hComp hs hCross.ne).2 hc
  intro mid w hw hIndex u v hu hv hBroken
  obtain ⟨_, hWeight⟩ := retained_crossIncoming_original_weights_of_stripBrokenConverges
    hQ T s p b selection hs (hReg.2 hs) hCross w hIndex u v hu hv hBroken f
  filter_upwards [hWeight] with n hn
  exact congrArg Units.val hn

end JainFirst.Pairwise.NativeCylindricalWeightedBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalWeightedBoundary.selected_incoming_faceWeights_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalWeightedBoundary.selected_incoming_faceWeights_zero
