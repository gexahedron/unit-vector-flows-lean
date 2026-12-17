module
public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Interfaces
public import JainFirst.Unconditional.MovingTotalHomotopy.Smooth
public import JainFirst.Unconditional.MovingTotalHomotopy.Value
public import JainFirst.Unconditional.MovingTotalHomotopy.TwoSides
public import JainFirst.Unconditional.MovingTotalHomotopy.Rays
public import JainFirst.Unconditional.MovingChainMaps.Continuity

/-! Use the original inverse, physical slice, residual and coverage for one fixed breaking. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingChainMaps

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingValueUniqueness
  JainFirst.Unconditional.ContinuationSmoothRecovery
  JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Unconditional.MovingTotalHomotopy

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(ChordInterval × ChordInterval, M)}
  {T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue}

open JainFirst.Unconditional.FixedContinuationCoverage
  JainFirst.Unconditional.ContinuationCoherentCorrections
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
  JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationPreglueResidual

variable {P : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord P L₀ L₁}
  {u : Strip P x y} {hδ : 0 ≤ δ} {shift : ℝ → ℝ}

set_option synthInstance.maxSize 512

theorem covered_ray_of_slice
    (p : OriginalPhysicalPhaseSlice u (fun R : Ici T.start ↦ (T.frames R R.property).tube) shift hδ)
    (hω : form.IsNondegenerate) (hIso : Isometry incl)
    (hreg : FamilySmoothRecovery T) (hE : IsNativeEnergy T)
    (hc : ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
      ∀ hd : 0 ≤ δ, HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hd)
    (ha : ResidualDecay T) (hi : Nonempty (FramedSliceInverse T (physicalPhaseExtension p)))
    {e : Bool} (w : C(Square,M)) (E : ℝ)
    (ht : Follows preglue e w u.map)
    (hcover : ∀ S : SuppliedCorrections T, SameSlice p S → Covers S e w u.map E) :
    CoveredRay K lower upper input output e w u.map E := by
  obtain ⟨B⟩ := hi
  obtain ⟨S,hS⟩ := choose_covered (ι := Unit) (T := fun _ ↦ T)
    (X := fun _ ↦ X) (H := fun _ ↦ H) (M := fun _ ↦ M) (I := fun _ ↦ I)
    (Amb := fun _ ↦ Amb) (Feature := fun _ ↦ F) (form := fun _ ↦ form)
    (K := fun _ ↦ K) (lower := fun _ ↦ lower) (upper := fun _ ↦ upper)
    (lowerBrane := fun _ ↦ lowerBrane) (upperBrane := fun _ ↦ upperBrane)
    (incl := fun _ ↦ incl) (input := fun _ ↦ input) (output := fun _ ↦ output)
    (preglue := fun _ ↦ preglue) (ordinary := fun _ ↦ P) (L₀ := fun _ ↦ L₀) (L₁ := fun _ ↦ L₁)
    (x := fun _ ↦ x) (y := fun _ ↦ y) (u := fun _ ↦ u) (shift := fun _ ↦ shift)
    (fun _ ↦ p) (fun _ ↦ B) (fun _ ↦ ha) (fun _ ↦ e) (fun _ ↦ w) (fun _ ↦ E)
    (fun _ ↦ hcover)
  have hh := coherent_supplied (u := fun _ ↦ u) (shift := fun _ ↦ shift)
    (fun _ ↦ p) S (fun _ ↦ hc) ()
  exact coherent_ray hω hδ hIso hreg hE _ hh ht (hS ())

end JainFirst.Unconditional.MovingChainMaps
