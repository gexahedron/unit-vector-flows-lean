module

public import JainFirst.Unconditional.ContinuationLevelClass.ConfinedBubbleFreeMatchedClass
public import JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts
public import JainFirst.Unconditional.ContinuationChordMatching.Paper
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract

/-!
# The actual moving comparison conserves its concentration-free class

The selected cylindrical member, its original moving lower track, full
outer chords, compact confinement window and already matched levels are
fixed throughout. The coefficient view is the existing common labelled
square. All compactness, chord finiteness, end-regime and tubular-retract
inputs of the confined sewing theorem are supplied by the retained
comparison geometry. Only absence of concentration in the given profiles
is additional to their published matching output.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a Uref}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "Low" => movingCoefficientLower G edge hRef Up hUp a
local notation "hLow" => selectedTrack_subset_movingCoefficientLower G edge hRef Up hUp a WB forward
local notation "CylFamily" => Family G φ edge hRef Up hUp hR WB s a Aret forward

/-- The selected moving K problem has eventual equality of the original
integral coefficient class with the sum of the same matched native levels,
on one further strict original subsequence, whenever these profiles have
no concentration points. No compact ambient, replacement datum, new
matched chain, neck-control premise, or class equality is assumed. -/
theorem selectedMoving_eventually_coefficientClass_of_no_punctures
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ} (hB : ∀ n, (u n).energy ≤ B) {N : ℕ}
    {Fam : ContinuationCentreFamily (NativeChargedEscapingProfile (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u δe B χ) N}
    (S : OrderedCentreRefinement Fam) {Zc : Finset ℂ} {vc : R2 → Target}
    (hres : ∀ V' : Set R2, IsCompact V' → V' ⊆ Floer.closedStrip → ∀ a' : ℕ → ℝ,
      (∀ j, Tendsto (fun n ↦ |a' n - S.centre j n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u V' (S.subsequence n) (a' n)) atTop (𝓝 0))
    (C : MatchedLevelChain (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u S δc δe B χ Zc vc)
    (hMatch : C.Matched) (hZc : Zc = ∅)
    (hZe : ∀ j : {j : Fin (N + 1) // j ≠ S.zeroIndex}, (C.level j).Z = ∅) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᶠ n in atTop, (coefficientView hLow (u (S.subsequence (τ n)))).polygonClass =
        ∑ j : Fin (N + 1), if h : j = S.zeroIndex then
          (coefficientView hLow C.central.strip).polygonClass
        else (coefficientView (fun _ ↦ hLow
          (if (C.level ⟨j,h⟩).sign then chordFinish else chordStart))
          (C.level ⟨j,h⟩).strip.toContinuation).polygonClass := by
  have hLo : Low.Nonempty := ⟨o.val chordStart,hLow chordStart o.property.1⟩
  have hHi : Uret.Nonempty := ⟨o.val chordFinish,o.property.2.1⟩
  obtain ⟨ret⟩ := nonempty_movingCoefficientSquareNeighborhoodRetracts
    G φ edge hRef Up hUp a hR s hLo hHi
  have hf : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  have hCompact := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hClosed : IsClosed Uret := cylindricalUpperBrane_support_isClosed edge hR s
  have hConf (n : ℕ) : range (u n).map ⊆ Bret := by
    rintro _ ⟨z,rfl⟩
    exact K.uniform_confinement c (u n) z
  apply matchedConfined_eventually_coefficientClass_of_no_punctures ret hCompact
    (isClosed_movingCoefficientLower G edge hRef Up hUp a) hClosed hLow hf
    (fun _ ↦ Aret) (fun positive ↦ Lret (if positive then chordFinish else chordStart))
    (fun _ ↦ Bret) (fun positive ↦ hLow (if positive then chordFinish else chordStart))
    (selectedMoving_autonomous hQ W s he p b forward K) (fun _ ↦ hCompact)
    (fun positive ↦ ?_) (rN := 0) (rP := 1) ?_ ?_
    (fun positive ↦ retained_cylindrical_tail_finite_chords hQ W s p b K he positive)
    u hConf hB S hres C hMatch hZc hZe
  · obtain ⟨δ,hδ,h⟩ := retained_cylindrical_escaping_limits G φ edge hQ W s p b forward K c positive
    refine ⟨δ,hδ,?_⟩
    intro w a' ha A hA
    obtain ⟨σ,Z,v,hσ,-,-,hconc,hlim⟩ := h hδ le_rfl w a' ha hA
    exact ⟨σ,Z,v,hσ,hconc,hlim⟩
  · simpa using selected_cylindrical_exact_endpoint_ray G φ edge hRef Up hUp hR WB s a Aret
      forward K c false
  · simpa using selected_cylindrical_exact_endpoint_ray G φ edge hRef Up hUp hR WB s a Aret
      forward K c true

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_eventually_coefficientClass_of_no_punctures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_eventually_coefficientClass_of_no_punctures
