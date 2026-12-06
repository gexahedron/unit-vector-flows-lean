module

public import JainFirst.Pairwise.NativeCylindricalIsolatedFiniteness
public import JainFirst.Pairwise.NativeCylindricalRigidAligned
public import JainFirst.Pairwise.NativeCylindricalZeroSelected
public import JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndex

/-!
# Original retained cylindrical isolated-count applications

Both outgoing and incoming applications keep the original retained end
family, datum, buffered window, stage, Hilbert parameters, full chord paths,
positive weight and physical-family selection. Incoming covers exactly
edge ∉ s, including the empty stage. The final applications prove the
local native recovery premise from the same physical family certificate
and the original Lagrangian embeddings, and derive the energy-index
identity for that exact retained member and section selection.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIsolated

open JainFirst.Analysis Floer Floer.V4 GraphTrace NativeInterface.V2
  NativeCylindricalGraph NativeCylindricalReindex NativeCylindricalOriginalEnds
  GraphCoefficients.NativeVertexSupport CylindricalGraphBraneAttachment
  CylindricalGraphFredholm NativeCylindricalFactor
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined
  NativeCylindricalRigid Floer.SplitProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

section SelectedCarrier

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod
  GraphTrace.cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic D))

local instance isolatedCarrierExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D))
  (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

/-- The isolated points of the original cylindrical quotient are exactly
its full-index-one points. Native zero recovery is proved from the original
Lagrangian embeddings and the certified physical translation jet. -/
theorem isolated_set_eq_indexOneQuotient
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hηr : η ≤ r) {δ : ℝ}
    (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (input output : HamiltonianChord A L₀ L₁) :
    {q : Floer.StripModuli input output | IsOpen ({q} : Set (Floer.StripModuli input output))} =
      indexOneQuotient D j₀ j₁ hRange₀ hRange₁ selection input output :=
  isolated_set_eq_indexOneQuotient_of_localRecovery D j₀ j₁ hRange₀ hRange₁ selection
    hZero hηr hReg
    (NativeCylindricalZero.selectedLocalRecovery D j₀ j₁ hRange₀ hRange₁ selection
      hZero hL₀ hL₁ hReg.1) input output

end SelectedCarrier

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
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IA" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel RD))
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a
local notation "Lower" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Rest" => remainingStage edge s
local notation "A" => retainedData hQ W p s b
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile Lower
local notation "L₁" => cobordismFixedBoundaryUpper hR Rest

local instance isolatedAlignedExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance isolatedAlignedTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance isolatedAlignedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The complete original outgoing isolated carrier is finite for the same
retained member and section selection. The local-zero recovery construction
is kept explicit at this intermediate integration boundary. -/
theorem retainedData_outgoing_isolatedStrip_finite_of_localRecovery {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) A r η)
    (hEI : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection)
    {δ : ℝ} (hReg : AllStripsRegular RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection δ)
    (hRecovery : SelectedLocalRecovery RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection δ)
    (hηr : η ≤ r)
    {input output : HamiltonianChord A (L₀ (WB).outgoingProfile) L₁}
    (hEnds : input ≠ output) : Finite (IsolatedStrip input output) := by
  apply isolatedStrip_finite_of_indexOneQuotient_finite RD _ _ _ _ selection
    (retainedData_hamiltonian_zero hQ W s p b) hηr hReg hRecovery
  exact NativeCylindricalRigid.retainedData_outgoing_indexOneQuotient_finite hQ W s p b selection hEI hReg hηr hEnds


/-- The complete original incoming isolated carrier is finite for the same
retained member and section selection. The local-zero recovery construction
is kept explicit at this intermediate integration boundary. -/
theorem retainedData_incoming_isolatedStrip_finite_of_localRecovery (he : edge ∉ s) {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) A r η)
    (hEI : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection)
    {δ : ℝ} (hReg : AllStripsRegular RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection δ)
    (hRecovery : SelectedLocalRecovery RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection δ)
    (hηr : η ≤ r)
    {input output : HamiltonianChord A (L₀ (WB).incomingProfile) L₁}
    (hEnds : input ≠ output) : Finite (IsolatedStrip input output) := by
  apply isolatedStrip_finite_of_indexOneQuotient_finite RD _ _ _ _ selection
    (retainedData_hamiltonian_zero hQ W s p b) hηr hReg hRecovery
  exact NativeCylindricalRigid.retainedData_incoming_indexOneQuotient_finite hQ W s p b he selection hEI hReg hηr hEnds

/-- The complete original outgoing isolated-strip carrier is finite.
The original section certificate and Lagrangian embeddings discharge all
local native recovery assumptions. The retained-member theorem supplies
the energy-index identity for the same selection; the remaining inputs
are original regularity, the selector margin and distinct full chords. -/
theorem retainedData_outgoing_isolatedStrip_finite {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) A r η)
    {δ : ℝ} (hReg : AllStripsRegular RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection δ)
    (hηr : η ≤ r)
    {input output : HamiltonianChord A (L₀ (WB).outgoingProfile) L₁}
    (hEnds : input ≠ output) : Finite (IsolatedStrip input output) := by
  have hEI : RelativeChainEnergyIndex RD _ _ _ _ selection :=
    JainFirst.Unconditional.CrossBlock.RetainedMember.retainedData_outgoing_relativeChainEnergyIndex
      hQ W s p b selection
  have hRecovery : SelectedLocalRecovery RD _ _ _ _ selection δ := NativeCylindricalZero.selectedLocalRecovery RD
    (lowerEmbedding G φ edge (P (∅, false))
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P (∅, false))
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
    (upperEmbedding_range edge hR s) selection
    (retainedData_hamiltonian_zero hQ W s p b)
    (lowerEmbedding_isLagrangian G φ edge (P (∅, false))
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
    (upperEmbedding_isLagrangian edge hR s) hReg.1
  exact retainedData_outgoing_isolatedStrip_finite_of_localRecovery
    hQ W s p b selection hEI hReg hRecovery hηr hEnds


/-- The complete original incoming isolated-strip carrier is finite.
The original section certificate and Lagrangian embeddings discharge all
local native recovery assumptions. The retained-member theorem supplies
the energy-index identity for the same selection; the remaining inputs
are original regularity, the selector margin and distinct full chords. -/
theorem retainedData_incoming_isolatedStrip_finite (he : edge ∉ s) {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) A r η)
    {δ : ℝ} (hReg : AllStripsRegular RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection δ)
    (hηr : η ≤ r)
    {input output : HamiltonianChord A (L₀ (WB).incomingProfile) L₁}
    (hEnds : input ≠ output) : Finite (IsolatedStrip input output) := by
  have hEI : RelativeChainEnergyIndex RD _ _ _ _ selection :=
    JainFirst.Unconditional.CrossBlock.RetainedMember.retainedData_incoming_relativeChainEnergyIndex
      hQ W s p b he selection
  have hRecovery : SelectedLocalRecovery RD _ _ _ _ selection δ := NativeCylindricalZero.selectedLocalRecovery RD
    (lowerEmbedding G φ edge (P (∅, false))
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P (∅, false))
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding_range edge hR s) selection
    (retainedData_hamiltonian_zero hQ W s p b)
    (lowerEmbedding_isLagrangian G φ edge (P (∅, false))
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding_isLagrangian edge hR s) hReg.1
  exact retainedData_incoming_isolatedStrip_finite_of_localRecovery
    hQ W s p b he selection hEI hReg hRecovery hηr hEnds

end JainFirst.Pairwise.NativeCylindricalIsolated
