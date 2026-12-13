module

public import JainFirst.Validation.OriginalMovingFiniteNegativeAdjacentPrincipals
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
public import JainFirst.Unconditional.MovingHomotopyLevels.Centres
public import Lean.Elab.Tactic.Omega

/-!
# Companion exact ranks zero-to-one receiver through the negative core

PRIVATE SOURCE ONLY. Compiler and the literal standard-three axiom guard are UNRUN.
Public source pin: 6f647a75.

This companion preserves the complete theorem statement of
OriginalSameFFirstInwardAdjacency, source SHA256
0f963b9ab214dfa5818beb3374005115020228375a069fab733411f5f06f0bce.
Its original variable context, first auxiliary incidence, actual rank one,
both supplied native maps, independent next datum/lower labels, same
Profiles and full closed-strip off-puncture readers are unchanged.

Only the enclosing namespace and matching dependency differ.
The original rank, side and gap derivations are unchanged. The final
application calls the genuine negative-specialized core, without the
now-fixed side Bool. The old source and its caller interfaces are untouched.

This proves only the first own full input path equals the supplied next
own full output path. It does not construct either completed row, change
F or its sequence, identify entire lower supports, or claim a matched
chain, no-loss, inverse, analytic index or public acceptance.
-/

@[expose] public noncomputable section

namespace JainFirst.Private.OriginalSameFNegativeFirstInwardAdjacency

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
  JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Private.OriginalMovingFiniteNegativeAdjacentPrincipals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

local instance originalSameFFirstInwardFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "upper" => manuscriptUpper hR edge
local notation "hUpper" => manuscriptUpper_compatible hR edge
local notation "R2" => ℝ × ℝ
local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "form" => NativeCylindricalEdgeFirst.edgeForm RD

variable {Q : EndFamily hRef upper hUpper axes Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR axes Uref Q)
  (W : NativeCylindricalTestWindow hR)
  (stage : Finset E) (pStar : HilbertParameters)
  (bStar : Finset E → HilbertParameters)
  {direction : Bool}

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W pStar stage (bStar stage)
local notation "Lret" => movingLowerTrack G edge hRef upper hUpper WB axes direction
local notation "Uret" => (upperBrane edge hR stage).support
local notation "Bret" => cylindricalCompactPerturbationRegion edge WB
local notation "Lend" => (fun middle : Bool ↦
  Lret (if middle then chordFinish else chordStart))

local instance originalSameFFirstInwardTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance originalSameFFirstInwardTraceManifold :
    IsManifold 𝓘(ℝ,(ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable
  (Kfirst : Family G φ edge hRef upper hUpper hR WB stage axes Aret direction)
  (Ksecond : Family G φ edge hRef upper hUpper hR WB stage axes Aret (!direction))
  (bfirst bsecond : HilbertParameters)
  (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦
  translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef upper hUpper WB axes direction

/-- Companion of the original supplied-row rank-zero-to-one receiver.
The declaration statement is verbatim; only the final core invocation
uses the genuine negative specialization. Both actual native maps and
all original reader and label inputs are still supplied. -/
theorem actual_same_F_first_auxiliary_input_eq_supplied_rank_one_output
    (he : edge ∉ stage)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    {t : ℝ} (hTLimit : Tendsto T atTop (𝓝 t))
    {input output : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ∀ n, ContinuationStrip (datum (T n)) (track (T n)) (fun _ ↦ Uret)
      input.val output.val)
    {deltaE B chi : ℝ} {N : ℕ}
    (F : Extra (fun (_ : Unit) (_ : ℕ) ↦ (0 : ℝ))
      (Auxiliary u Bret deltaE B chi (fun _ ↦ Aret) Lend) N)
    (hEx : Exhausts (mass u) F)
    (e : Fin (N+1) ≃ (Unit ⊕ Fin N))
    (hOrder : ∀ n, StrictMono (fun r ↦ F.all (e r) n))
    (kFirst : Fin N) (hFirst : e 0 = Sum.inr kFirst)
    (nextRank : Fin (N+1)) (hNext : nextRank.val = 1)
    {middleFirst : Bool}
    {ZFirst ZNext : Finset R2} {vFirst vNext : R2 → M}
    (hProfileFirst : Profile u Bret deltaE B F.seq (F.c kFirst)
      (ContinuationData.ofStripData Aret) (fun _ ↦ Lend middleFirst) ZFirst vFirst)
    {xFirstNeg xFirstPos : HamiltonianChord Aret (Lend middleFirst) Uret}
    (Vfirst : Strip Aret xFirstPos xFirstNeg)
    (hReadFirst : ∀ q ∈ closedStrip \ (ZFirst : Set R2),
      stripMap Vfirst.toContinuation.map q = vFirst q)
    {DNext : ContinuationData form}
    {lowerNext : ChordInterval → Set M} {nextLowerEnd : Set M}
    {xNextNeg xNextPos : HamiltonianChord Aret nextLowerEnd Uret}
    (hProfileNext : Profile u Bret deltaE B F.seq (F.all (e nextRank))
      DNext (lowerNext ∘ stripParameter) ZNext vNext)
    (Vnext : ContinuationStrip DNext lowerNext (fun _ ↦ Uret) xNextPos.val xNextNeg.val)
    (hReadNext : ∀ q ∈ closedStrip \ (ZNext : Set R2),
      stripMap Vnext.map q = vNext q) :
    xFirstPos.val = xNextNeg.val := by
  have hZeroNext : (0 : Fin (N+1)) < nextRank := by
    change (0 : ℕ) < nextRank.val
    rw [hNext]
    exact zero_lt_one
  have hAdjacent : nextRank.val = (0 : Fin (N+1)).val+1 := by
    change nextRank.val = 0+1
    simpa only [zero_add] using hNext
  have hCentralNotZero : e.symm (Sum.inl ()) ≠ (0 : Fin (N+1)) := by
    intro h
    have hh := congrArg e h
    rw [Equiv.apply_symm_apply,hFirst] at hh
    cases hh
  have hCentralValue : (e.symm (Sum.inl ())).val ≠ 0 := by
    intro h
    apply hCentralNotZero
    exact Fin.ext h
  have hOneSide : nextRank ≤ e.symm (Sum.inl ()) := by
    change nextRank.val ≤ (e.symm (Sum.inl ())).val
    rw [hNext]
    omega
  have hPrescribedSep : ∀ a b : Unit, a ≠ b →
      Tendsto (fun n : ℕ ↦ |(0 : ℝ)-(0 : ℝ)|) atTop atTop := by
    intro a b hab
    exact (hab (Subsingleton.elim a b)).elim
  have hAbsGap : Tendsto
      (fun n ↦ |F.all (e nextRank) n-F.all (e 0) n|) atTop atTop :=
    F.separated hPrescribedSep (e nextRank) (e 0)
      (e.injective.ne (ne_of_gt hZeroNext))
  have hGapEq :
      (fun n ↦ |F.all (e nextRank) n-F.all (e 0) n|) =
        (fun n ↦ F.all (e nextRank) n-F.all (e 0) n) :=
    funext (fun n ↦ abs_of_pos (sub_pos.mpr (hOrder n hZeroNext)))
  have hGap : Tendsto (fun n ↦ F.all (e nextRank) n-F.all (e 0) n)
      atTop atTop := by
    rw [hGapEq] at hAbsGap
    exact hAbsGap
  have hProfileFirstAtZero : Profile u Bret deltaE B F.seq (F.all (e 0))
      (ContinuationData.ofStripData Aret)
      ((fun _ ↦ Lend middleFirst) ∘ stripParameter) ZFirst vFirst := by
    rw [hFirst]
    exact hProfileFirst
  exact actual_finite_given_negative_adjacent_principal_full_paths_match
    hQ W stage pStar (bStar stage) Kfirst Ksecond bfirst bsecond c
    he T hT hTLimit u F hEx e hOrder
    (0 : Fin (N+1)) nextRank hAdjacent hGap hOneSide
    hProfileFirstAtZero hProfileNext Vfirst.toContinuation Vnext hReadFirst hReadNext

end JainFirst.Private.OriginalSameFNegativeFirstInwardAdjacency

/-- info: 'JainFirst.Private.OriginalSameFNegativeFirstInwardAdjacency.actual_same_F_first_auxiliary_input_eq_supplied_rank_one_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalSameFNegativeFirstInwardAdjacency.actual_same_F_first_auxiliary_input_eq_supplied_rank_one_output
