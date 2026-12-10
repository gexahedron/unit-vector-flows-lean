module

public import JainFirst.Unconditional.ContinuationUnbrokenConvergence.Main
public import JainFirst.Unconditional.ContinuationChordMatching.Cylindrical

/-!
# Unbroken convergence for the same selected moving continuation members

The actual selected cylindrical datum, lower moving track, fixed upper
brane, full endpoints, compact confinement region, and ordered refinement
are retained.  The existing selected escaping limits and exact endpoint
rays discharge the generic whole-square convergence inputs.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationUnbrokenConvergence

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

local notation "R2" => (ℝ × ℝ)

section Cylinder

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

/-- Whole-square convergence to the literal supplied central map of a
selected moving continuation problem, on its original ordered refinement. -/
theorem cylindrical_converges_of_matched_central_only
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s)
    (hLLE : ∀ positive : Bool, LimitLevelsComplete (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret) Aret Aret
      (Lret (if positive then chordFinish else chordStart)) Uret
      (Lret (if positive then chordFinish else chordStart)) Uret)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    {Fam : ContinuationCentreFamily (NativeChargedEscapingProfile (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u δe B χ) 0}
    (S : OrderedCentreRefinement Fam) {vc : R2 → Target}
    (C : MatchedLevelChain (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u S δc δe B χ ∅ vc)
    (hC : C.Matched)
    (hres : ∀ V' : Set R2, IsCompact V' → V' ⊆ Floer.closedStrip → ∀ a' : ℕ → ℝ,
      (∀ j, Tendsto (fun n ↦ |a' n - S.centre j n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u V' (S.subsequence n) (a' n)) atTop (𝓝 0)) :
    ∃ w : ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val,
      w.map = C.central.strip.map ∧
      (∀ z ∈ Floer.closedStrip, stripMap w.map z = vc z) ∧
      Tendsto (fun n ↦ (u (S.subsequence n)).map) atTop (𝓝 w.map) := by
  have hf : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  refine converges_of_matched_central_only hf (fun _ ↦ Aret)
    (fun positive ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret)
    (fun _ ↦ Bret) hLLE
    (fun _ ↦ NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB)
    (fun positive ↦ ?_) (rN := 0) (rP := 1) ?_ ?_
    (fun positive ↦ retained_cylindrical_tail_finite_chords hQ W s p b K he positive)
    u hB S C hC hres
  · obtain ⟨δ, hδ, h⟩ := retained_cylindrical_escaping_limits G φ edge hQ W s p b forward K c
      positive
    refine ⟨δ, hδ, ?_⟩
    intro w a' ha A hA
    obtain ⟨σ, Z, v, hσ, -, -, hconc, hlim⟩ := h hδ le_rfl w a' ha hA
    exact ⟨σ, Z, v, hσ, hconc, hlim⟩
  · simpa using selected_cylindrical_exact_endpoint_ray G φ edge hRef upper hUpper hR WB s a Aret
      forward K c false
  · simpa using selected_cylindrical_exact_endpoint_ray G φ edge hRef upper hUpper hR WB s a Aret
      forward K c true

/-- The topological unbroken statement for every supplied central-only
matched extraction of the same selected moving member. -/
def CylindricalUnbrokenConverges (K : CylFamily) (c : HilbertParameters) : Prop :=
  ∀ {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ}, (∀ n, (u n).energy ≤ B) →
    ∀ {Fam : ContinuationCentreFamily (NativeChargedEscapingProfile (fun _ ↦ Aret)
        (fun positive ↦ Lret (if positive then chordFinish else chordStart))
        (fun _ ↦ Uret) (fun _ ↦ Bret) u δe B χ) 0}
      (S : OrderedCentreRefinement Fam) {vc : R2 → Target}
      (C : MatchedLevelChain (fun _ ↦ Aret)
        (fun positive ↦ Lret (if positive then chordFinish else chordStart))
        (fun _ ↦ Uret) (fun _ ↦ Bret) u S δc δe B χ ∅ vc),
      C.Matched →
      (∀ V' : Set R2, IsCompact V' → V' ⊆ Floer.closedStrip → ∀ a' : ℕ → ℝ,
        (∀ j, Tendsto (fun n ↦ |a' n - S.centre j n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u V' (S.subsequence n) (a' n))
          atTop (𝓝 0)) →
      ∃ w : ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val,
        w.map = C.central.strip.map ∧
        (∀ z ∈ Floer.closedStrip, stripMap w.map z = vc z) ∧
        Tendsto (fun n ↦ (u (S.subsequence n)).map) atTop (𝓝 w.map)

/-- The retained moving data discharge every analytic input of the
topological unbroken statement at the original member and both directions. -/
theorem cylindricalUnbrokenConverges (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s)
    (hLLE : ∀ positive : Bool, LimitLevelsComplete (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret) Aret Aret
      (Lret (if positive then chordFinish else chordStart)) Uret
      (Lret (if positive then chordFinish else chordStart)) Uret) :
    CylindricalUnbrokenConverges hQ W s p b K c := by
  intro i o u δc δe B χ hB Fam S vc C hC hres
  exact cylindrical_converges_of_matched_central_only hQ W s p b K c he hLLE
    u hB S C hC hres

end Cylinder

end JainFirst.Unconditional.ContinuationUnbrokenConvergence
