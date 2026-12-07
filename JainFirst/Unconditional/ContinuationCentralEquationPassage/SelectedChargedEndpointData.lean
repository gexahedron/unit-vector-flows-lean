module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ChargedEndpointExtraction
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactEscapingLimits
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedEscapingLimits
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactTailGap
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips

/-! The two literal selected autonomous ends employ a shared allowable
concentration threshold and an original-energy cost for both signs.
Reversing the cylindrical continuation exchanges only the labels. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 JainFirst.Analysis ContinuationData ContinuationEndWindowPassage NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 400000

/-- The selected families are exactly autonomous up to 0 on the negative
side and starting at 1 on the positive side. -/
def selectedContinuationEndpointCut (positive : Bool) : ℝ := if positive then 1 else 0

section Compact

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)

/-- Both exact signed loci for a literal fixed compact continuation,
using the same lower and upper labels on each physical end. -/
theorem compact_selected_signed_collar
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) (L₀ L₁ : Set X) (positive : Bool) :
    (if positive then Ici (selectedContinuationEndpointCut positive) else
      Iic (selectedContinuationEndpointCut positive)) ⊆
      exactEndpointLocus (F.family.data b) (if positive then Ppos else Pneg)
        (fun _ ↦ L₀) (fun _ ↦ L₁) L₀ L₁ := by
  cases positive with
  | false =>
    simpa only [selectedContinuationEndpointCut,Bool.false_eq_true,ite_false] using
      compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b false
  | true =>
    simpa only [selectedContinuationEndpointCut,ite_true] using
      compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b true

/-- The common cap is valid on every strict input subsequence and on both
exact collars of this fixed member with its original Hamiltonians. -/
theorem compact_selected_native_signed_endpoint_extraction
    {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
    [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    {j₀ : N₀ → X} {j₁ : N₁ → X}
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) {L₀ L₁ : Set X}
    (hj₀ : ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate).IsLagrangianEmbedding I₀ j₀)
    (hj₁ : ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate).IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁) (hr₀ : range j₀ = L₀) (hr₁ : range j₁ = L₁) :
    ∃ δ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ δ →
      ∀ {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
        (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
        {A : ℝ}, (∀ n, (u n).energy ≤ A) →
        NativeSignedEndpointExtractionAt (fun positive ↦ if positive then Ppos else Pneg)
          (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) u ε A := by
  obtain ⟨δ₀,hδ₀,hNeg⟩ := compact_selected_escaping_limits F b hj₀ hj₁ hc₀ hc₁ hr₀ hr₁ false
  obtain ⟨δ₁,hδ₁,hPos⟩ := compact_selected_escaping_limits F b hj₀ hj₁ hc₀ hc₁ hr₀ hr₁ true
  refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
  intro ε hε hεδ input output u A hA positive σ a _hσ ha
  cases positive with
  | false =>
    exact hNeg hε (hεδ.trans (min_le_left _ _)) (u ∘ σ) a ha (fun n ↦ hA (σ n))
  | true =>
    exact hPos hε (hεδ.trans (min_le_right _ _)) (u ∘ σ) a ha (fun n ↦ hA (σ n))

/-- The two original fixed-pair compact costs may be combined on the
physical data, without comparing energies in distinct coordinates. -/
theorem compact_signed_tail_cost_of_two
    {Pneg Ppos : StripData Ω} {L₀ L₁ : Set X} {η₀ η₁ : ℝ}
    (hNeg : CompactNativeTailCost Pneg L₀ L₁ η₀) (hPos : CompactNativeTailCost Ppos L₀ L₁ η₁)
    (positive : Bool) :
    CompactNativeTailCost (if positive then Ppos else Pneg) L₀ L₁ (min η₀ η₁) := by
  cases positive with
  | false => exact fun i o w hn ↦ (min_le_left _ _).trans (hNeg i o w hn)
  | true => exact fun i o w hn ↦ (min_le_right _ _).trans (hPos i o w hn)

end Compact

section Ordinary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- An actual fixed ordinary-stage brane pair has one positive energy
cost for either of its already selected physical endpoint Hamiltonians. -/
theorem ordinary_stage_compact_signed_tail_energy_gap
    {a₀ a₁ : Dart E → Vec3} {ε₀ ε₁ : ℝ}
    {F₀ : TrineAmbient.TrineKleinHilbertHeightFamily ε₀}
    {F₁ : TrineAmbient.TrineKleinHilbertHeightFamily ε₁}
    {aL₀ aL₁ : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ a₀ F₀ aL₀) (P₁ : OrdinaryStageFamily G φ a₁ F₁ aL₁)
    (s : Finset E) :
    ∃ η > 0, ∀ positive : Bool,
      CompactNativeTailCost (if positive then P₁.data s else P₀.data s)
        G.vertexConstraint (edgeStage s) η := by
  obtain ⟨η₀,hη₀,hNeg,_⟩ := ordinary_stage_compact_tail_energy_gap G φ P₀ s
  obtain ⟨η₁,hη₁,hPos,_⟩ := ordinary_stage_compact_tail_energy_gap G φ P₁ s
  exact ⟨min η₀ η₁,lt_min hη₀ hη₁,compact_signed_tail_cost_of_two hNeg hPos⟩

include φ in
/-- For the literal ordinary-stage labels, the two selected endpoint
Hamiltonians require no externally supplied brane certificates. -/
theorem ordinary_stage_compact_native_signed_endpoint_extraction
    (s : Finset E) {Pneg Ppos : StripData (sphereProductForm (Dart E))}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters) :
    ∃ δ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ δ →
      ∀ {input : HamiltonianChord Ppos G.vertexConstraint (edgeStage s)}
        {output : HamiltonianChord Pneg G.vertexConstraint (edgeStage s)}
        (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s)
          input.val output.val)
        {A : ℝ}, (∀ n, (u n).energy ≤ A) →
        NativeSignedEndpointExtractionAt (fun positive ↦ if positive then Ppos else Pneg)
          (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) (fun _ ↦ univ) u ε A := by
  let L := graphBranes G φ Floer.V2.Label.vertex
  let U := nativeStageBrane s
  let _ : L.model.Boundaryless := inferInstanceAs (nativeVertexModel V).Boundaryless
  let _ : IsManifold L.model ∞ L.carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : U.model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold U.model ∞ U.carrier := (nativeStageBrane_valid s).1
  let _ : CompactSpace U.carrier := inferInstanceAs (CompactSpace (NativeStageCarrier s))
  have hLagL : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      L.model L.embedding := graphLagrangianObligation G φ Floer.V2.Label.vertex
  have hLagU : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      U.model U.embedding := nativeStageParam_isLagrangianEmbedding s
  have hR₀ : range L.embedding = G.vertexConstraint := graphBranes_support G φ Floer.V2.Label.vertex
  have hR₁ : range U.embedding = edgeStage s := nativeStageBrane_support s
  have hC₁ : IsClosed (edgeStage s) := by
    rw [← hR₁]
    exact (isCompact_range hLagU.isImmersion.contMDiff.continuous).isClosed
  exact compact_selected_native_signed_endpoint_extraction F b hLagL hLagU
    (Floer.V4.isClosed_vertexConstraint G) hC₁ hR₀ hR₁

end Ordinary

section Cylindrical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters) (forward : Bool)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "Lfix" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Ufix" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

/-- The two exact retained cylindrical loci, with their literal outgoing
and incoming labels supplied by the same continuation family. -/
theorem retained_cylindrical_signed_collar
    (K : CylFamily) (c : HilbertParameters) (positive : Bool) :
    (if positive then Ici (selectedContinuationEndpointCut positive) else
      Iic (selectedContinuationEndpointCut positive)) ⊆
      exactEndpointLocus (K.family.data c) Aret Lret (fun _ ↦ Uret)
        (Lret (if positive then chordFinish else chordStart)) Uret := by
  have h := selected_cylindrical_exact_endpoint_ray G φ edge hRef upper hUpper hR WB s a
    Aret forward K c positive
  cases positive with
  | false => simpa only [selectedContinuationEndpointCut,Bool.false_eq_true,ite_false] using h
  | true => simpa only [selectedContinuationEndpointCut,ite_true] using h

/-- The shared allowable concentration threshold for both retained signed
collars, including every strict refinement of the same original family. -/
theorem retained_cylindrical_native_signed_endpoint_extraction
    (K : CylFamily) (c : HilbertParameters) :
    ∃ δ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ δ →
      ∀ {input : HamiltonianChord Aret (Lret chordFinish) Uret}
        {output : HamiltonianChord Aret (Lret chordStart) Uret}
        (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) input.val output.val)
        {A : ℝ}, (∀ n, (u n).energy ≤ A) →
        NativeSignedEndpointExtractionAt (fun _ ↦ Aret)
          (fun positive ↦ Lret (if positive then chordFinish else chordStart))
          (fun _ ↦ Uret) (fun _ ↦ Bret) u ε A := by
  obtain ⟨δ₀,hδ₀,hNeg⟩ := retained_cylindrical_escaping_limits G φ edge hQ W s p b forward K c false
  obtain ⟨δ₁,hδ₁,hPos⟩ := retained_cylindrical_escaping_limits G φ edge hQ W s p b forward K c true
  refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
  intro ε hε hεδ input output u A hA positive σ a' _hσ ha
  cases positive with
  | false =>
    exact hNeg hε (hεδ.trans (min_le_left _ _)) (u ∘ σ) a' ha (fun n ↦ hA (σ n))
  | true =>
    exact hPos hε (hεδ.trans (min_le_right _ _)) (u ∘ σ) a' ha (fun n ↦ hA (σ n))

/-- The original shared cylindrical energy gap, indexed by actual
physical escape sign and the actual direction of continuation. -/
theorem retained_cylindrical_signed_tail_energy_gap
    (K : CylFamily)
    (hBoth : ∃ η > 0,
      (∀ (i o : HamiltonianChord Aret (cobordismFixedBoundaryLower (WB).outgoingProfile Lfix) Ufix)
        (w : Strip Aret i o), w.Nonstationary → η ≤ w.energy) ∧
      (∀ (i o : HamiltonianChord Aret (cobordismFixedBoundaryLower (WB).incomingProfile Lfix) Ufix)
        (w : Strip Aret i o), w.Nonstationary → η ≤ w.energy)) :
    ∃ η > 0, ∀ positive : Bool,
      ∀ (i o : HamiltonianChord Aret (Lret (if positive then chordFinish else chordStart)) Uret)
        (w : Strip Aret i o), w.Nonstationary → η ≤ w.energy := by
  obtain ⟨η,hη,hOut,hIn⟩ := hBoth
  refine ⟨η,hη,?_⟩
  intro positive
  rw [retained_cylindrical_tail_lower_eq G edge hRef upper hUpper WB a forward positive,
    K.upper_support]
  by_cases h : positive = forward
  · have hh : (if positive = forward then (WB).incomingProfile else (WB).outgoingProfile) =
        (WB).incomingProfile := by simp [h]
    rw [hh]
    exact hIn
  · have hh : (if positive = forward then (WB).incomingProfile else (WB).outgoingProfile) =
        (WB).outgoingProfile := by simp [h]
    rw [hh]
    exact hOut

end Cylindrical

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_signed_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_signed_collar

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_native_signed_endpoint_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_native_signed_endpoint_extraction

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_signed_tail_cost_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_signed_tail_cost_of_two

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_compact_signed_tail_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_compact_signed_tail_energy_gap

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_signed_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_signed_collar

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_native_signed_endpoint_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_native_signed_endpoint_extraction

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_signed_tail_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_signed_tail_energy_gap

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_compact_native_signed_endpoint_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_compact_native_signed_endpoint_extraction
