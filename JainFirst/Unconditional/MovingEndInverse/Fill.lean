module

public import JainFirst.Unconditional.MovingEndInverse.Seen
import all JainFirst.Unconditional.ContinuationRemovable.CylindricalRemovedLevels
public import JainFirst.Unconditional.ContinuationRemovable.FiniteNeckLimitInput
public import JainFirst.Unconditional.MovingHomotopyLevels.Graph

/-! Fill every admissible window in the original compact carrier. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingEndInverse

open MovingHomotopyLevels

open ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, R2)

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationCentralSmallEnergy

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
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

set_option quotPrecheck false
local notation "Lfix" => cobordismFixedBoundaryLower (WB).outgoingProfile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "Lend" => (fun b' : Bool ↦ Lret (if b' then chordFinish else chordStart))
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)

open Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving

variable
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef upper hUpper WB a forward
local notation "Lrev" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a (!forward)

variable {T : ℕ → ℝ}


open ContinuationRemovable

def CanFill (D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD))
    (l : ChordInterval → Set M) : Prop :=
  ∀ {Z : Finset R2} {v : R2 → M},
    NativePunctureRemovalInput D (l ∘ stripParameter) (fun _ ↦ Uret) Bret Z v →
    ∃ w, NativePunctureRemovalOutcome D (l ∘ stripParameter) (fun _ ↦ Uret) Bret Z v w

theorem finite_fill (t : ℝ) :
    CanFill (edge := edge) W s (datum t) (track t) :=
  fun h ↦ finiteNeck_native_puncture_removal_outcome G φ edge hRef upper hUpper hR WB s a
    (datum t) forward t h

theorem single_fill :
    CanFill (edge := edge) W s (Kfirst.family.data bfirst) Lret := by
  intro Z v h
  let hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsSymplectic :=
    cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)
  let e := cobordismFixedBoundary_fullAmbientInclusion RD
  have he := (isometry_id : Isometry (id : R2 → R2)).prodMap
    (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD)
  have heS := (source_graph_embedding_isImmersion e.isImmersion).contMDiff
  refine exists_native_puncture_removal_outcome hω.isNondegenerate h fun q ↦ ?_
  rcases native_cylinder_puncture_cases (h.punctures_in_strip q.2) with hp | ⟨top,hp⟩
  · exact native_interior_puncture_germ hω he.isEmbedding heS h hp
  exact selected_moving_cylindrical_boundary_germ G φ edge hRef upper hUpper hR WB
    s a (Kfirst.family.data bfirst) forward h top hp

include Kfirst in
theorem end_fill (positive : Bool) :
    CanFill (edge := edge) W s (ContinuationData.ofStripData Aret) (fun _ ↦ Lend positive) := by
  intro Z v h
  let hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsSymplectic :=
    cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)
  let e := cobordismFixedBoundary_fullAmbientInclusion RD
  have he := (isometry_id : Isometry (id : R2 → R2)).prodMap
    (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD)
  have heS := (source_graph_embedding_isImmersion e.isImmersion).contMDiff
  refine exists_native_puncture_removal_outcome hω.isNondegenerate h fun q ↦ ?_
  rcases native_cylinder_puncture_cases (h.punctures_in_strip q.2) with hp | ⟨top,hp⟩
  · exact native_interior_puncture_germ hω he.isEmbedding heS h hp
  exact retained_cylindrical_autonomous_boundary_germ hQ W s p b Kfirst positive top h hp

end JainFirst.Unconditional.MovingEndInverse
