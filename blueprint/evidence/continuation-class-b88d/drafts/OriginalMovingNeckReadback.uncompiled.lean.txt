module

public import JainFirst.Unconditional.ContinuationLevelClass.NativeNeckCloseness
public import JainFirst.Unconditional.ContinuationLevelClass.BubbleFreeClassReadout
public import JainFirst.Unconditional.ContinuationChordMatching.Paper
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking

/-! Original neck estimates for the actual selected moving comparison.
The retained geometry supplies compactness, autonomous completeness,
end rays and chord finiteness. The same estimates survive the exact
physical packing clock, including any later strict forest selection.
No absence of bubble punctures is assumed. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching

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
local notation "CylFamily" => Family G φ edge hRef Up hUp hR WB s a Aret forward

/-- The actual selected moving problem has all three original neck
estimates on the submitted matched chain. All geometric and compactness
inputs are supplied by the retained cylindrical data. -/
theorem selectedMoving_eventually_original_necks
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ} (hB : ∀ n,(u n).energy ≤ B) {N : ℕ}
    {Fam : ContinuationCentreFamily (NativeChargedEscapingProfile (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u δe B χ) N}
    (S : OrderedCentreRefinement Fam) {Zc : Finset ℂ} {vc : R2 → Target}
    (hres : ∀ V' : Set R2,IsCompact V' → V' ⊆ Floer.closedStrip →
      ∀ a' : ℕ → ℝ,
      (∀ j,Tendsto (fun n ↦ |a' n-S.centre j n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u V'
        (S.subsequence n) (a' n)) atTop (𝓝 0))
    (C : MatchedLevelChain (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u S δc δe B χ Zc vc)
    (hMatch : C.Matched) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ > (0:ℝ),∀ Rwin ≥ R₀,∀ᶠ n in atTop,
      (∀ j : Fin N,S.centre j.castSucc n+Rwin ≤ S.centre j.succ n-Rwin) ∧
      (∀ x ≤ S.centre 0 n-Rwin,
        dist (originalCompactifiedSlice (u (S.subsequence n)).map x) o.val < ε) ∧
      (∀ x ≥ S.centre (Fin.last N) n+Rwin,
        dist (originalCompactifiedSlice (u (S.subsequence n)).map x) i.val < ε) ∧
      (∀ (j : Fin N) x,
        x ∈ Icc (S.centre j.castSucc n+Rwin) (S.centre j.succ n-Rwin) →
        dist (originalCompactifiedSlice (u (S.subsequence n)).map x)
          (C.inPath j.castSucc) < ε) := by
  have hf : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  have hCompact :=
    NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  apply matchedChain_eventually_original_neck_closeness hf
    (fun _ ↦ Aret)
    (fun positive ↦ Lret (if positive then chordFinish else chordStart))
    (fun _ ↦ Uret) (fun _ ↦ Bret)
    (selectedMoving_autonomous hQ W s he p b forward K)
    (fun _ ↦ hCompact)
    (fun positive ↦ by
      obtain ⟨δ,hδ,h⟩ :=
        retained_cylindrical_escaping_limits G φ edge hQ W s p b forward K c positive
      refine ⟨δ,hδ,?_⟩
      intro w a' ha A hA
      obtain ⟨σ,Z,v,hσ,-,-,hconc,hlim⟩ := h hδ le_rfl w a' ha hA
      exact ⟨σ,Z,v,hσ,hconc,hlim⟩)
    (rN := 0) (rP := 1) ?_ ?_
    (fun positive ↦ retained_cylindrical_tail_finite_chords hQ W s p b K he positive)
    u hB S hres C hMatch ε hε
  · simpa using selected_cylindrical_exact_endpoint_ray
      G φ edge hRef Up hUp hR WB s a Aret forward K c false
  · simpa using selected_cylindrical_exact_endpoint_ray
      G φ edge hRef Up hUp hR WB s a Aret forward K c true

open ContinuationBubbles

/-- The same original neck estimates on the literal all-site packing
clock and any later strict selection. The selected levels and chords
are unchanged, and the exact original subsequence identity is used. -/
theorem selectedMoving_packing_eventually_original_necks
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ} (hB : ∀ n,(u n).energy ≤ B)
    (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)
    (P : CylindricalBubbleAllSitePacking hQ W s p b A)
    (C : MatchedLevelChain (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u A.ordered δc δe B χ
        A.centralPunctures A.centralLimit)
    (hMatch : C.Matched) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ > (0:ℝ),∀ Rwin ≥ R₀,∀ᶠ n in atTop,
      (∀ j : Fin A.length,
        A.ordered.centre j.castSucc (P.τ (P.retains.select (σ n)))+Rwin ≤
          A.ordered.centre j.succ (P.τ (P.retains.select (σ n)))-Rwin) ∧
      (∀ x ≤ A.ordered.centre 0 (P.τ (P.retains.select (σ n)))-Rwin,
        dist (originalCompactifiedSlice (u (P.packing.subsequence (σ n))).map x)
          o.val < ε) ∧
      (∀ x ≥ A.ordered.centre (Fin.last A.length)
          (P.τ (P.retains.select (σ n)))+Rwin,
        dist (originalCompactifiedSlice (u (P.packing.subsequence (σ n))).map x)
          i.val < ε) ∧
      (∀ (j : Fin A.length) x,
        x ∈ Icc
          (A.ordered.centre j.castSucc (P.τ (P.retains.select (σ n)))+Rwin)
          (A.ordered.centre j.succ (P.τ (P.retains.select (σ n)))-Rwin) →
        dist (originalCompactifiedSlice (u (P.packing.subsequence (σ n))).map x)
          (C.inPath j.castSucc) < ε) := by
  let κ : ℕ → ℕ := P.τ ∘ P.retains.select ∘ σ
  have hκ : StrictMono κ :=
    P.strict.comp (P.retains.select_strict.comp hσ)
  obtain ⟨R₀,hR₀,hNeck⟩ := selectedMoving_eventually_original_necks
    hQ W s p b K c he u hB A.ordered A.residual C hMatch ε hε
  refine ⟨R₀,hR₀,?_⟩
  intro Rwin hRwin
  have hTaken := hκ.tendsto_atTop.eventually (hNeck Rwin hRwin)
  simpa only [κ,P.sequence_exact,Function.comp_apply] using hTaken

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_eventually_original_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_eventually_original_necks

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_packing_eventually_original_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_packing_eventually_original_necks
