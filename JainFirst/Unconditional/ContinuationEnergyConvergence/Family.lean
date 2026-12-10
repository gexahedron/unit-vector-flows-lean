module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract
public import JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison
public import JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy
public import JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound
public import JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueComponents

/-!
# Energy convergence of the original coherent continuation recoveries

The original correction estimate gives the actual longitudinal L2 error.
The literal preglue energy limit supplies the uniform reference bound.
Their sum is the energy of the same native recovery. The result is a limit
on the entire real neck tail and needs no continuity of the retained choices.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationFiniteEnergy
  JainFirst.Unconditional.ContinuationJets
  JainFirst.Unconditional.ContinuationSmoothRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set M}

/-- The complete negative original-family contract follows from the unchanged
positive weight, original end-rate suppliers, complete original chord limits,
and exact original collars. No energy limit or area identity is an input. -/
theorem negativeFamilyEnergyConvergence
    {input : C(ChordInterval, M)} {x y : HamiltonianChord Pm L₀m L₁m}
    {C : ChordFlowCoordinates Pm L₀m L₁m x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip Pm x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 < δ) (hi : Isometry incl)
    (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : ContinuationChordEnds.LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p) :
    NegativeFamilyEnergyConvergence T := by
  intro N hN rate constant hRate state regional _zero bound recovery equation energy
  apply tendsto_on_neck_tail_of_forall_sequences
  intro length hLength hNeck
  let _ : Nonempty M := ⟨x.val chordStart⟩
  let centre (n : ℕ) := negativeBreakingPreglue C w u (length n)
  let S (n : ℕ) := T.frames (length n) (hN.trans (hNeck n))
  let b (n : ℕ) := state (length n) (hNeck n)
  have hCentre (n : ℕ) : ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap (centre n)) closedStrip := by
    exact (T.preglue_at.at_length (length n) (hN.trans (hNeck n))).smooth
  have hCentreLp (n : ℕ) : MemLp
      (fun z ↦ fderiv ℝ (incl ∘ stripMap (centre n)) z (1, 0)) 2
      (volume.restrict openStrip) :=
    negativePreglue_longitudinal_memLp_two_of_rates hδ.le hRates hLevels hm hp
      C w u (T.preglue_at.at_length (length n) (hN.trans (hNeck n))) incl incl.contMDiff
  have hPreglue := (negative_preglue_tame_energy_tendsto
    C w u incl T.preglue_at hRates.1 hm).comp hLength
  obtain ⟨carrier, hCarrier, hCarrierMaps⟩ := exists_uniform_framed_compact_image
    (K := K) (δ := δ) (lower := lower) (upper := upper)
    (lowerBrane := lowerBrane) (upperBrane := upperBrane)
    (input := input) (output := y.val) T.coefficients hi
  have hCompact : ∃ carrier : Set M, IsCompact carrier ∧
      ∀ᶠ n in atTop, range (centre n) ⊆ carrier :=
    ⟨carrier, hCarrier, Eventually.of_forall fun n ↦ (hCarrierMaps (S n)).1⟩
  have hBase := exists_eventually_longitudinal_square_integral_bound
    K incl hm.coefficients hp.coefficients centre
    (Eventually.of_forall hCentre) (Eventually.of_forall hCentreLp) hCompact hPreglue
  have hSmall : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 0) :=
    tendsto_norm_of_exponential_bound hRate length hLength b
      (fun n ↦ bound (length n) (hNeck n))
  have hDiff := framed_continuationEnergy_sub_tameEnergy_tendsto
    T.coefficients hδ hi hm.coefficients hp.coefficients centre S b
    (fun n ↦ regional (length n) (hNeck n))
    (fun n ↦ (recovery (length n) (hNeck n)).smooth)
    (fun n ↦ equation (length n) (hNeck n))
    hCentre hCentreLp hBase hSmall
  change Tendsto
    (fun n ↦ ∫ z in openStrip, continuationDensity K ((S n).tube.map (b n)) z)
    atTop (𝓝 (w.energy + u.toContinuation.energy))
  rw [add_comm w.energy u.toContinuation.energy]
  simpa only [Function.comp_def, centre, sub_add_cancel, zero_add] using hDiff.add hPreglue

/-- The complete positive original-family contract follows from the unchanged
positive weight, original end-rate suppliers, complete original chord limits,
and exact original collars. No energy limit or area identity is an input. -/
theorem positiveFamilyEnergyConvergence
    {output : C(ChordInterval, M)} {x y : HamiltonianChord Pp L₀p L₁p}
    {C : ChordFlowCoordinates Pp L₀p L₁p x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip Pp y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 < δ) (hi : Isometry incl)
    (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : ContinuationChordEnds.LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p) :
    PositiveFamilyEnergyConvergence T := by
  intro N hN rate constant hRate state regional _zero bound recovery equation energy
  apply tendsto_on_neck_tail_of_forall_sequences
  intro length hLength hNeck
  let _ : Nonempty M := ⟨x.val chordStart⟩
  let centre (n : ℕ) := positiveBreakingPreglue C w u (length n)
  let S (n : ℕ) := T.frames (length n) (hN.trans (hNeck n))
  let b (n : ℕ) := state (length n) (hNeck n)
  have hCentre (n : ℕ) : ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap (centre n)) closedStrip := by
    exact (T.preglue_at.at_length (length n) (hN.trans (hNeck n))).smooth
  have hCentreLp (n : ℕ) : MemLp
      (fun z ↦ fderiv ℝ (incl ∘ stripMap (centre n)) z (1, 0)) 2
      (volume.restrict openStrip) :=
    positivePreglue_longitudinal_memLp_two_of_rates hδ.le hRates hLevels hm hp
      C w u (T.preglue_at.at_length (length n) (hN.trans (hNeck n))) incl incl.contMDiff
  have hPreglue := (positive_preglue_tame_energy_tendsto
    C w u incl T.preglue_at hRates.2 hp).comp hLength
  obtain ⟨carrier, hCarrier, hCarrierMaps⟩ := exists_uniform_framed_compact_image
    (K := K) (δ := δ) (lower := lower) (upper := upper)
    (lowerBrane := lowerBrane) (upperBrane := upperBrane)
    (input := y.val) (output := output) T.coefficients hi
  have hCompact : ∃ carrier : Set M, IsCompact carrier ∧
      ∀ᶠ n in atTop, range (centre n) ⊆ carrier :=
    ⟨carrier, hCarrier, Eventually.of_forall fun n ↦ (hCarrierMaps (S n)).1⟩
  have hBase := exists_eventually_longitudinal_square_integral_bound
    K incl hm.coefficients hp.coefficients centre
    (Eventually.of_forall hCentre) (Eventually.of_forall hCentreLp) hCompact hPreglue
  have hSmall : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 0) :=
    tendsto_norm_of_exponential_bound hRate length hLength b
      (fun n ↦ bound (length n) (hNeck n))
  have hDiff := framed_continuationEnergy_sub_tameEnergy_tendsto
    T.coefficients hδ hi hm.coefficients hp.coefficients centre S b
    (fun n ↦ regional (length n) (hNeck n))
    (fun n ↦ (recovery (length n) (hNeck n)).smooth)
    (fun n ↦ equation (length n) (hNeck n))
    hCentre hCentreLp hBase hSmall
  change Tendsto
    (fun n ↦ ∫ z in openStrip, continuationDensity K ((S n).tube.map (b n)) z)
    atTop (𝓝 (w.energy + u.toContinuation.energy))
  simpa only [Function.comp_def, centre, sub_add_cancel, zero_add] using hDiff.add hPreglue

end JainFirst.Unconditional.ContinuationEnergyConvergence

