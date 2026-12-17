module

public import JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryDirectionalSignedPhysicalCap
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedSignedPair

/-! The two signed inverses on the literal retained incoming profile.
The uniform cap is included before the one original local-packet selection. -/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Pairwise.NativeCylindricalAlignedChords
  JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

set_option autoImplicit false
set_option linter.unusedSectionVars false

local instance graphSignedFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR)
  (hU : EndCollar G edge hRef upper hUpper hR a U)

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a
local notation "A₀" s:max => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "LowLabel" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "UpLabel" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance alignedStationaryChartedInst : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance alignedStationaryManifoldInst : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance alignedStationaryVec3FactInst : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨by simp [Vec3]⟩

local instance alignedStationarySphereManifoldInst : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local instance alignedStationaryProductManifoldInst {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)


/-- The signed endpoint data for the exact incoming member. -/
abbrev RetainedIncomingPhysicalEnds (s : Finset E) (p b : HilbertParameters) (δ : ℝ) :=
  SelectedCylindricalSignedPhysicalEnds RD
    (lowerEmbedding G φ edge (P (∅, false))
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding edge hR s) (A := retainedData hQ W p s b)
    (L₀ := LowLabel (WB).incomingProfile) (L₁ := UpLabel s) δ

include hU in
/-- Uniform in both parameters before selecting the graph member. -/
theorem retained_incoming_signedPhysical_cap (s : Finset E) (he : edge ∉ s) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, δ < β → ∀ p b : HilbertParameters,
      RetainedIncomingPhysicalEnds hQ W s p b δ := by
  classical
  let hprofile : ContDiff ℝ ∞ (WB).incomingProfile :=
    contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
  let j₀ := lowerEmbedding G φ edge (P (∅, false)) hprofile
  let j₁ := upperEmbedding edge hR s
  have hRange₀ : range j₀ = LowLabel (WB).incomingProfile :=
    lowerEmbedding_range G φ edge (P (∅, false)) hprofile
  have hRange₁ : range j₁ = UpLabel s := upperEmbedding_range edge hR s
  have hZeroA : ∀ t x, (A₀ s).hamiltonian (t, x) = 0 := fun t x ↦
    actualSharedData_hamiltonian edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im) t x
  have : Finite (HamiltonianChord (A₀ s) (LowLabel (WB).incomingProfile) (UpLabel s)) :=
    selectedHeight_incoming_finite G hRef upper hUpper edge WB
      (Fact.out (p := R < 1 / 8)) a (retained_seed_chords_finite hQ) s he
  have hp0 (c : HamiltonianChord (A₀ s) (LowLabel (WB).incomingProfile) (UpLabel s)) :
      ∃ x, j₀ x = c.val chordStart :=
    Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₀ : _ → _) hRange₀ c.property.1)
  have hq0 (c : HamiltonianChord (A₀ s) (LowLabel (WB).incomingProfile) (UpLabel s)) :
      ∃ y, j₁ y = c.val chordStart := by
    obtain ⟨y, hy⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : _ → _) hRange₁ c.property.2.1)
    exact ⟨y, hy.trans
      (Native.Gluing.chord_constant_of_zeroHamiltonian (A₀ s) hZeroA c chordFinish)⟩
  choose x₀ hx₀ using hp0
  choose x₁ hx₁ using hq0
  have hEndK (c : HamiltonianChord (A₀ s) (LowLabel (WB).incomingProfile) (UpLabel s))
      (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      (t, j₀ (x₀ c)) ∉ frozenSet hQ W s := by
    rw [hx₀ c]
    exact incomingChord_not_mem_frozenSet hQ W s hU (A₀ s) hZeroA he c t chordStart
  obtain ⟨β, hβ, models, hModel, hInv, _⟩ :=
    exists_stationaryRegularCap_with_signedPhysicalInverses
      (i := cobordismFixedBoundary_fullAmbientInclusion RD) (A := A₀ s)
      (NativeCylindricalAdmissible.form_isSymplectic RD)
      (stripData_freezeSmooth_compatible (A₀ s) 0)
      (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_isLagrangian edge hR s)
      (norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion RD)
      hRange₀ hRange₁
      (fun k : HilbertParameters × HilbertParameters ↦ retainedData hQ W k.1 s k.2)
      (fun k t x ↦ retainedData_hamiltonian_zero hQ W s k.1 k.2 t x)
      x₀ x₁ (fun c ↦ (hx₀ c).trans (hx₁ c).symm)
      (fun c ↦ retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
        (retained_seed_endpoints hQ) s he (x₀ c) (x₁ c) ((hx₀ c).trans (hx₁ c).symm))
      (fun k g ↦ ⟨(seedChordEquiv hRef upper hUpper
        (retainedFamily hQ W k.1 s) k.2 _ _).symm g, hx₀ _⟩)
      (frozenSet_isClosed hQ W s) hEndK
      (fun k z hz ↦ retainedData_frozen_seed hQ W s k.1 k.2 z hz)
  refine ⟨β, hβ, ?_⟩
  intro δ hδβ p b c
  let c₀ := (seedChordEquiv hRef upper hUpper (retainedFamily hQ W p s) b _ _).symm c
  have hc : j₀ (x₀ c₀) = c.val chordStart := hx₀ c₀
  refine ⟨x₀ c₀, x₁ c₀, hc, (hx₁ c₀).trans ((hx₀ c₀).symm.trans hc), models c₀, ?_, ?_⟩
  · change lowerEmbedding G φ edge (P (∅, false)) hprofile (x₀ c₀) = c.val chordStart at hc
    simpa only [familyEndWeightModel, hc] using hModel c₀ (p, b)
  · intro w hw
    change lowerEmbedding G φ edge (P (∅, false)) hprofile (x₀ c₀) = c.val chordStart at hc
    simpa only [familyEndWeightModel, hc] using hInv w (hw.trans_lt hδβ) c₀ (p, b)

include hU in
/-- One cap across the finitely many incoming stages. -/
theorem retained_incoming_signedPhysical_jointCap :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, δ < β → ∀ (s : Finset E), edge ∉ s →
      ∀ p b : HilbertParameters, RetainedIncomingPhysicalEnds hQ W s p b δ := by
  classical
  let ProperStage := {s : Finset E // edge ∉ s}
  let : Nonempty ProperStage := ⟨⟨∅, Finset.notMem_empty edge⟩⟩
  choose β hβ hInv using fun t : ProperStage ↦
    retained_incoming_signedPhysical_cap hQ W hU t.val t.property
  let cap := Finset.univ.inf' (Finset.univ_nonempty (α := ProperStage)) β
  refine ⟨cap, (Finset.lt_inf'_iff _).2 (fun t _ ↦ hβ t), ?_⟩
  intro δ hδ s hs p b
  exact hInv ⟨s, hs⟩ δ (hδ.trans_le (Finset.inf'_le β (Finset.mem_univ ⟨s, hs⟩))) p b

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

section OriginalJointSelection

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalRegularity.Aligned JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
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
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow T
local notation "RD" => RemainingDart edge
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

theorem select_originalPacket_and_regularCylindricalMembers_with_signedIncoming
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
            ∀ (s : Finset E), edge ∉ s → RetainedIncomingPhysicalEnds hQ T s pStar (bStar s) δ := by
  obtain ⟨βA, hβA, hCap⟩ := exists_completeAllStripPickingCap hQ T hU axes ha hε hπ
  obtain ⟨βI, hβI, hInv⟩ := retained_incoming_signedPhysical_jointCap hQ T hU
  let β := min βA βI
  have hβ : 0 < β := lt_min hβA hβI
  obtain ⟨rate, hRate, δ, hδ, hδβ, F, aL, hPacket⟩ := originalLocalPacket_selector ε hε hπ β hβ
  obtain ⟨hWeight, hStat, hCross⟩ := hCap δ hδ (hδβ.trans_le (min_le_left βA βI)) F aL
  have hEndRes := selectedDiagonalRegularity_residual hQ T hU hEsc hδ hWeight
  obtain ⟨pStar, hpAllowed, hEnds, hDiagonal⟩ :=
    (dense_of_mem_residual hEndRes).inter_open_nonempty endAllowed hEndOpen hEndNe
  obtain ⟨S⟩ := selectionWindows_of_jointWindowWeight hQ T hWeight.2.1 pStar
  obtain ⟨bStar, hbStar, hAll⟩ :=
    select_regularMembers_at_retainedWeight hQ T hδ hWeight pStar hEnds
      hStat (hCross pStar) S allowed hOpen hNe
  refine ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
    pStar, hpAllowed, hEnds, hDiagonal, S, bStar, hbStar, hAll, ?_⟩
  intro s hs
  exact hInv δ (hδβ.trans_le (min_le_right βA βI)) s hs pStar (bStar s)

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

end OriginalJointSelection

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.retained_incoming_signedPhysical_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.retained_incoming_signedPhysical_cap

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.retained_incoming_signedPhysical_jointCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.retained_incoming_signedPhysical_jointCap

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.select_originalPacket_and_regularCylindricalMembers_with_signedIncoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.select_originalPacket_and_regularCylindricalMembers_with_signedIncoming
