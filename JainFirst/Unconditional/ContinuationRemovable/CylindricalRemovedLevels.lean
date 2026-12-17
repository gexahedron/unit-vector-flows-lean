module

public import JainFirst.Unconditional.ContinuationRemovable.CylindricalRemovedLevelsCore
public import JainFirst.Unconditional.ContinuationRemovable.CylindricalRemovedLevelsBoundary
public import JainFirst.Unconditional.ContinuationRemovable.MovingSelectedBoundaryGerms
public import JainFirst.Unconditional.ContinuationRemovable.InteriorGerm

/-! Smooth filling for the actual selected cylindrical continuation and
both of its signed autonomous limits. Every map, puncture and sign comes
from the already ordered family. This makes no claim about matching
asymptotic chords or accounting for lost bubble energy. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  ContinuationCentralEquationPassage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

private theorem native_cylinder_puncture_cases {z : R2} (hz : z ∈ Floer.closedStrip) :
    z ∈ Floer.openStrip ∨ ∃ top : Bool, z.2 = if top then 1 else 0 := by
  rcases lt_or_eq_of_le hz.1 with hlo | hlo
  · rcases lt_or_eq_of_le hz.2 with hhi | hhi
    · exact Or.inl ⟨hlo,hhi⟩
    · exact Or.inr ⟨true,hhi⟩
  · exact Or.inr ⟨false,hlo.symm⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

/-- For the fixed selected cylindrical problem, fill the exact central
packet and every recorded signed autonomous packet. The theorem handles
interior and boundary punctures of the original real strip, for either
continuation direction, without extracting a second family. -/
theorem retained_cylindrical_fill_ordered_puncture_packets
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) {δe B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → Target}
    (hPackets : OrderedPunctureRemovalPackets (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) Bret u S δe B χ Zc vc) :
    OrderedFilledPunctureLevels (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) Bret u S δe B χ Zc vc := by
  let hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsSymplectic :=
    cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)
  let e := cobordismFixedBoundary_fullAmbientInclusion RD
  have he := (isometry_id : Isometry (id : R2 → R2)).prodMap
    (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD)
  have heS := (source_graph_embedding_isImmersion e.isImmersion).contMDiff
  refine fill_ordered_native_puncture_packets hω.isNondegenerate (fun _ ↦ Aret)
    (fun positive ↦ Lret (if positive then chordFinish else chordStart))
    (fun _ ↦ Uret) (fun _ ↦ Bret) Bret u S hPackets ?_ ?_
  · intro z
    rcases native_cylinder_puncture_cases (hPackets.1.punctures_in_strip z.2) with hp | ⟨top,hp⟩
    · exact native_interior_puncture_germ hω he.isEmbedding heS hPackets.1 hp
    · exact selected_moving_cylindrical_boundary_germ G φ edge hRef upper hUpper hR WB
        s a (K.family.data c) forward hPackets.1 top hp
  · intro positive Z v hInput z
    rcases native_cylinder_puncture_cases (hInput.punctures_in_strip z.2) with hp | ⟨top,hp⟩
    · exact native_interior_puncture_germ hω he.isEmbedding heS hInput hp
    · exact retained_cylindrical_autonomous_boundary_germ hQ W s p b K positive top hInput hp

/-- Lift the existing selected cylindrical ordered theorem to its filled
limits without changing the distinguished zero, other centres, or the
original residual-mass statement. -/
theorem retained_cylindrical_ordered_removed_levels
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ}
    (hOrdered : OrderedNativeSelectedContinuationLevels (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u δc δe B χ) :
    ∃ (N : ℕ) (F : ContinuationCentreFamily
        (NativeChargedEscapingProfile (fun _ ↦ Aret)
          (fun positive ↦ Lret (if positive then chordFinish else chordStart))
          (fun _ ↦ Uret) (fun _ ↦ Bret) u δe B χ) N)
      (S : OrderedCentreRefinement F) (Zc : Finset ℂ) (vc : R2 → Target),
      (N : ℝ) * χ ≤ B ∧ OrderedCentralLevelOn u S.subsequence δc B Zc vc ∧
      OrderedFilledPunctureLevels (fun _ ↦ Aret)
        (fun positive ↦ Lret (if positive then chordFinish else chordStart))
        (fun _ ↦ Uret) (fun _ ↦ Bret) Bret u S δe B χ Zc vc ∧
      ∀ V : Set R2, IsCompact V → V ⊆ Floer.closedStrip →
        ∀ a : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
          Tendsto (fun n ↦ continuationNativeWindowMass u V (S.subsequence n) (a n))
            atTop (𝓝 0) := by
  obtain ⟨N,F,S,Zc,vc,hCost,hCentral,hPackets,hResidual⟩ :=
    retained_cylindrical_puncture_removal_inputs hQ W s p b K c u hOrdered
  exact ⟨N,F,S,Zc,vc,hCost,hCentral,
    retained_cylindrical_fill_ordered_puncture_packets hQ W s p b K c u S hPackets,hResidual⟩

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.retained_cylindrical_fill_ordered_puncture_packets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.retained_cylindrical_fill_ordered_puncture_packets

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.retained_cylindrical_ordered_removed_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.retained_cylindrical_ordered_removed_levels
