module

public import JainFirst.Unconditional.FixedContinuationCoverage.Signed
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.CompactFamily

/-! Specialize both signs to the retained compact frames, with full native chords. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.FixedContinuationCoverage

open JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationPreglueCloseness
  JainFirst.Unconditional.ContinuationBreakingValueUniqueness
  JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Unconditional.ContinuationEndJets

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

attribute [local instance] assemblyJetProper

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}


variable [ProperSpace Wm] [ProperSpace Wp]

local notation "SliceFor" u:max A:max shift:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start A) ↦
    (BreakingFrameFamily.frames A R R.property).tube) shift hδ

def CompactCoverage
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) : Prop :=
  (∀ (i : HamiltonianChord Pp L₀p L₁p) (z o : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper i.val z.val) (u : Strip Pm z o),
    let A := (T.negative i.val z o w u).toBreakingFrameFamily
    ∀ (p : SliceFor u A id hδ) (S : SuppliedCorrections A),
      SameSlice p S → Covers S false w.map u.map (w.energy + u.energy)) ∧
  (∀ (o : HamiltonianChord Pm L₀m L₁m) (z i : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper z.val o.val) (u : Strip Pp i z),
    let A := (T.positive o.val z i w u).toBreakingFrameFamily
    ∀ (p : SliceFor u A (fun R : ℝ ↦ -R) hδ) (S : SuppliedCorrections A),
      SameSlice p S → Covers S true w.map u.map (w.energy + u.energy))

theorem compact_coverage
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ)
    (hc : CompactNearbyCoordinatesOf T)
    (h : NativeBreakingPreglueCloseness K lower upper
      (fun b ↦ if b then Pp else Pm)
      (fun b ↦ if b then L₀p else L₀m) (fun b ↦ if b then L₁p else L₁m)) :
    CompactCoverage T hδ := by
  constructor
  · intro i z o w u A p S hs
    exact negative_coverage (i := i) (o := o) (z := z) h
      (T.negative i.val z o w u).toNegativeBreakingFrames p S hs (hc.1 i.val z o w u)
  · intro o z i w u A p S hs
    exact positive_coverage (i := i) (o := o) (z := z) h
      (T.positive o.val z i w u).toPositiveBreakingFrames p S hs (hc.2 o.val z i w u)

end JainFirst.Unconditional.FixedContinuationCoverage
