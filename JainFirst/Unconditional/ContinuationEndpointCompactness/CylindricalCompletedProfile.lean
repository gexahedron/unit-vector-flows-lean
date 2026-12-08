module

public import JainFirst.Unconditional.ContinuationEndpointCompactness.SelectedCylindrical
public import JainFirst.Unconditional.ContinuationEndpointCompactness.CompletedEndpointFilling

/-! The selected original moving cylindrical windows attach to their full
native rigid endpoint compactification without re-extraction. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalIsolated JainFirst.Pairwise.NativeCylindricalRigid
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalEndData.Boundary JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Unconditional.CylindricalEndBlocks JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationEndWindowPassage JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.EquationPassage JainFirst.StripCompactness

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) {p : HilbertParameters} {δ : ℝ}
  (S : RetainedSelectionWindows hQ W p δ) (s : Finset E) (b : HilbertParameters)

local notation "hRefM" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRefM Up hUp a (∅, false)
local notation "Uret" => (upperBrane edge hR s).support
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel RD))
local notation "Bret" => cylindricalCompactPerturbationRegion edge WB

local instance continuationProfileExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance continuationProfileTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance continuationProfileTraceManifold : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable (forward : Bool)

local notation "Lret" => movingLowerTrack G edge hRefM Up hUp WB a forward
local notation "CylFamily" => NativeCylindricalSelectedComparison.Family G φ edge hRefM Up hUp hR WB s a Aret forward

/-- An actually extracted, filled, rigid moving cylindrical endpoint lies
in the finite native compactification at the same p, b and weight. All its
window values and full canonical jets are those of the original sequence
and its original clock, with the readback map now the completed native strip.
Isolation here singles out the required rigid endpoint pieces, not arbitrary
positive-index limits. -/
theorem selected_moving_cylindrical_completed_rigid_profile
    (he : edge ∉ s) (hReg : SelectedStageParameterRegular hQ W S s b)
    (K : CylFamily) (c : HilbertParameters) (positive : Bool)
    {input : HamiltonianChord Aret (Lret chordFinish) Uret}
    {output : HamiltonianChord Aret (Lret chordStart) Uret}
    {u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) input.val output.val}
    {σ : ℕ → ℕ} {shift : ℕ → ℝ} {η B χ : ℝ} {Z : Finset (ℝ × ℝ)}
    {v : ℂ → Target} {Qw : Set (ℝ × ℝ)} {R' : ℝ} {filled : ℝ × ℝ → Target}
    (hProfile : NativeEscapingProfile Aret (Lret (if positive then chordFinish else chordStart))
      Uret Bret u σ shift positive η B χ Z v Qw R')
    (hFill : NativePunctureRemovalOutcome (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) Bret Z (realRead v) filled)
    {i o : HamiltonianChord Aret (Lret (if positive then chordFinish else chordStart)) Uret}
    (w : {w : Strip Aret i o // w.Nonstationary})
    (hw : EqOn (stripMap w.val.map) filled Floer.closedStrip)
    (hIso : IsOpen ({NativeInterface.V2.stripPoint Aret i o w} : Set (StripModuli i o))) :
    IsCompact {q : StripModuli i o | IsOpen ({q} : Set (StripModuli i o))} ∧
    NativeInterface.V2.stripPoint Aret i o w ∈ {q : StripModuli i o | IsOpen ({q} : Set (StripModuli i o))} ∧
    TendstoLocallyUniformlyOn (fun n ↦ shiftedComplexMap (u (σ n)) (shift n))
      w.val.complexMap atTop (complexUnpunctured Z) ∧
    ∀ q k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (extChartAt Iret q ∘ shiftedComplexMap (u (σ n)) (shift n)) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt Iret q ∘ w.val.complexMap) complexStrip) atTop
      (complexUnpunctured Z ∩ w.val.complexMap ⁻¹' (extChartAt Iret q).source) := by
  have hPacket := selected_moving_cylindrical_rigid_end_compactification hQ W S s b forward he hReg K c
  exact ⟨hPacket.isCompact_fibre positive i o, hIso,
    native_completed_convergence_of_original_filling hProfile.limit hFill w.val hw⟩

end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.selected_moving_cylindrical_completed_rigid_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.selected_moving_cylindrical_completed_rigid_profile
