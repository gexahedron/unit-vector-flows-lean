module

public import JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueLp
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsAnchoredLongitudinal
public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper
public import JainFirst.Unconditional.ContinuationEndJets.CompactContinuation

/-!
# Original endpoint rates give preglue longitudinal L²

The original end-rate suppliers apply to both component strips.  The
untyped outer path of a continuation component is recovered as its actual
full Hamiltonian chord by the existing limit-level theorem, without
changing that path or its map.  These certificates supply L² longitudinal
velocity of the components and hence of every literal preglue at its
original admitted neck.  A preglue-energy premise is never introduced.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationFiniteEnergy

open JainFirst.Floer JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {δ : ℝ}

/-- Full component jets at the same retained weight, including when its
outer paths were initially supplied only as continuous paths. -/
theorem continuation_fullEndJets_of_original_rates
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set M}
    (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p)
    {input output : C(ChordInterval, M)}
    (w : ContinuationStrip K lower upper input output) :
    ContinuationStripFullEndJets w δ ∧
      ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1) ∧
      ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1) := by
  obtain ⟨xn, xp, hn, hpPath⟩ := exists_endChords hLevels w
  obtain ⟨rn, hrn, hδn, hNeg⟩ := hRates.1 true (s₀ := 0) hm.coefficients
    (fun s hs ↦ hm.lower_eq _ (Or.inr ⟨s, hs, rfl⟩))
    (fun s hs ↦ hm.upper_eq _ (Or.inr ⟨s, hs, rfl⟩)) w xn hn
  obtain ⟨rp, hrp, hδp, hPos⟩ := hRates.2 false (s₀ := 1) hp.coefficients
    (fun s hs ↦ hp.lower_eq _ (Or.inr ⟨s, hs, rfl⟩))
    (fun s hs ↦ hp.upper_eq _ (Or.inr ⟨s, hs, rfl⟩)) w xp hpPath
  have hIn : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1) := by
    rw [hpPath]
    exact xp.property.2.2.1
  have hOut : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1) := by
    rw [hn]
    exact xn.property.2.2.1
  have hPos' : ContinuationEndJetsAt w false input rp := by
    simpa only [← hpPath] using hPos
  have hNeg' : ContinuationEndJetsAt w true output rn := by
    simpa only [← hn] using hNeg
  exact ⟨⟨rp, rn, hrp, hrn, hδp, hδn, hPos', hNeg',
    continuationGlobalClosedStripJets_of_twoEnds w hIn hOut hrp hrn hPos' hNeg'⟩,
    hIn, hOut⟩

/-- The original continuation component has L² ambient longitudinal
velocity by its own end certificates, without an additional energy or
smooth endpoint-path hypothesis. -/
theorem continuation_longitudinal_memLp_two_of_original_rates
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set M}
    (hδ : 0 ≤ δ) (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p)
    {input output : C(ChordInterval, M)}
    (w : ContinuationStrip K lower upper input output)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) :
    MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap w.map) z ds) 2 ν := by
  obtain ⟨hEnd, hIn, hOut⟩ := continuation_fullEndJets_of_original_rates hRates hLevels hm hp w
  exact SpatialStripTube.continuation_centre_memLp_longitudinal_two w hδ hEnd i hi hIn hOut

/-- The same endpoint supplier supplies both ends of the autonomous
component, with its original full Hamiltonian chords and same weight. -/
theorem autonomous_longitudinal_memLp_two_of_original_rate
    {P : StripData form} {L₀ L₁ : Set M}
    (hδ : 0 ≤ δ) (hRate : EndpointRateSupplier P L₀ L₁ δ)
    {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) :
    MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap u.map) z ds) 2 ν := by
  obtain ⟨rp, hrp, hδp, hPos⟩ := hRate false (s₀ := 0)
    (ofStripData_exactOnStripData P _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    u.toContinuation input rfl
  obtain ⟨rn, hrn, hδn, hNeg⟩ := hRate true (s₀ := 0)
    (ofStripData_exactOnStripData P _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    u.toContinuation output rfl
  have hEnd : ContinuationStripFullEndJets u.toContinuation δ :=
    ⟨rp, rn, hrp, hrn, hδp, hδn, hPos, hNeg,
      continuationGlobalClosedStripJets_of_twoEnds u.toContinuation
        input.property.2.2.1 output.property.2.2.1 hrp hrn hPos hNeg⟩
  exact SpatialStripTube.continuation_centre_memLp_longitudinal_two u.toContinuation hδ hEnd i hi
    input.property.2.2.1 output.property.2.2.1

section Preglues

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set M}

/-- Every admitted negative preglue has L² ambient longitudinal velocity
from the original endpoint-rate and level-completion certificates. -/
theorem negativePreglue_longitudinal_memLp_two_of_rates
    (hδ : 0 ≤ δ) (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p)
    {input : C(ChordInterval, M)} {x y : HamiltonianChord Pm L₀m L₁m}
    (C : ChordFlowCoordinates Pm L₀m L₁m x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y)
    {R : ℝ} (hR : NegativeBreakingPreglueAtLength C w u R)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) :
    MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap (negativeBreakingPreglue C w u R)) z ds) 2 ν := by
  exact negativePreglue_longitudinal_memLp_two C w u hR i hi
    (continuation_longitudinal_memLp_two_of_original_rates hδ hRates hLevels hm hp w i hi)
    (autonomous_longitudinal_memLp_two_of_original_rate hδ hRates.1 u i hi)

/-- Every admitted positive preglue has L² ambient longitudinal velocity
from the same original certificates; the original weight is unchanged. -/
theorem positivePreglue_longitudinal_memLp_two_of_rates
    (hδ : 0 ≤ δ) (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p)
    {output : C(ChordInterval, M)} {x y : HamiltonianChord Pp L₀p L₁p}
    (C : ChordFlowCoordinates Pp L₀p L₁p x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x)
    {R : ℝ} (hR : PositiveBreakingPreglueAtLength C w u R)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) :
    MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap (positiveBreakingPreglue C w u R)) z ds) 2 ν := by
  exact positivePreglue_longitudinal_memLp_two C w u hR i hi
    (continuation_longitudinal_memLp_two_of_original_rates hδ hRates hLevels hm hp w i hi)
    (autonomous_longitudinal_memLp_two_of_original_rate hδ hRates.2 u i hi)

end Preglues

end JainFirst.Unconditional.ContinuationFiniteEnergy
