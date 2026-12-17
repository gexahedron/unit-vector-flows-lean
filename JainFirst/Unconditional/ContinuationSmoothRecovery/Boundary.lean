module

public import JainFirst.Unconditional.ContinuationSmoothRecovery.Interior
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsFixedBoundary

/-!
# Closed-strip regularity of the original restored continuation zeros

The established boundary graph bootstrap applies to the actual regional
zeros at a preglue, once their restored equation has been read weakly. The
centre is not required to solve the equation. Both the fixed-brane and
moving-lower-track statements retain the original spatial tube and state.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Ic" => 𝓘(ℝ, ℂ)

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Every zero of the same restored section is physically smooth up to both
fixed original Lagrangian sides. The geometric inputs describe the given
boundary supports, not an unknown solution. -/
theorem FramedSectionAt.zero_smooth_closedStrip_fixed
    (hδ : 0 ≤ δ) {b : StripW1p δ W.planes 4}
    (hb : b ∈ W.tube.region) (hZero : W.sectionMap b = 0)
    (hω : form.IsNondegenerate)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hLower : ∀ s : ℝ, lower (stripParameter s) = range j₀)
    (hUpper : ∀ s : ℝ, upper (stripParameter s) = range j₁) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (W.tube.map b)) Floer.closedStrip := by
  apply fixedContinuation_physicalSmooth_closedStrip W.tube b hb K hω
    (fun z v ↦ A.principal (W.background z, v))
    (fun z v ↦ A.zeroth (W.background z, v))
    (fun z hz v hv ↦ ⟨W.principal_native z hz v (W.tube_radius ▸ hv),
      W.zeroth_native z hz v (W.tube_radius ▸ hv)⟩)
    (W.zero_isWeakCauchyRiemannOn hδ hb hZero) j₀ j₁ hj₀ hj₁
  · intro s
    simpa only [hLower s, hUpper s] using W.full_sides b hb s
  · exact (W.zero_smooth_interior hδ hb hZero).2

/-- Every zero of the same restored section is physically smooth up to the
original moving lower track and fixed upper brane. The graph geometry is
that of the actual prescribed track, with its original longitudinal clock. -/
theorem FramedSectionAt.zero_smooth_closedStrip_moving
    (hδ : 0 ≤ δ) {b : StripW1p δ W.planes 4}
    (hb : b ∈ W.tube.region) (hZero : W.sectionMap b = 0)
    (hω : form.IsNondegenerate)
    (g : ℝ × N₀ → M) (hg : ContMDiff (𝓘(ℝ).prod I₀) I ∞ g)
    (hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ).prod I₀)
      (ModelWithCorners.prod Ic I) ∞ (boundaryTrackGraph g))
    (hLag : ∀ s, hω.IsLagrangianEmbedding I₀ (fun p ↦ g (s, p)))
    (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hLower : ∀ s : ℝ, lower (stripParameter s) = range (fun p ↦ g (s, p)))
    (hUpper : ∀ s : ℝ, upper (stripParameter s) = range j₁) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (W.tube.map b)) Floer.closedStrip := by
  let principal : Point → X → X →L[ℝ] X :=
    fun z v ↦ A.principal (W.background z, v)
  let zeroth : Point → X → X := fun z v ↦ A.zeroth (W.background z, v)
  have hCoefficients : ∀ z ∈ Floer.openStrip, ∀ v ∈ ball (0 : X) W.tube.radius,
      principal z v = W.tube.continuationPrincipalInFrame K z v ∧
        zeroth z v = W.tube.continuationZerothResidualInFrame K z v :=
    fun z hz v hv ↦ ⟨W.principal_native z hz v (W.tube_radius ▸ hv),
      W.zeroth_native z hz v (W.tube_radius ▸ hv)⟩
  have hWeak := W.zero_isWeakCauchyRiemannOn hδ hb hZero
  have hLowerTrace (s : ℝ) :
      ((s : ℂ), stripMap (W.tube.map b) (stripBoundaryPoint false (s : ℂ))) ∈
        range (boundaryTrackGraph g) := by
    have hs : W.tube.map b (stripParameter s, chordStart) ∈
        range (fun p ↦ g (s, p)) := by
      simpa only [hLower s] using (W.full_sides b hb s).1
    obtain ⟨p, hp⟩ := hs
    refine ⟨(s, p), Prod.ext rfl ?_⟩
    rw [stripBoundaryPoint_ofReal]
    have h₀ : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one chordStart.property
    change g (s, p) = W.tube.map b (stripParameter (1 * s), chordParameter 0)
    simpa only [one_mul, h₀] using hp
  have hUpperTrace (s : ℝ) :
      stripMap (W.tube.map b) (stripBoundaryPoint true (s : ℂ)) ∈ range j₁ := by
    rw [stripBoundaryPoint_ofReal]
    have h₁ : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
    change W.tube.map b (stripParameter ((-1) * s), chordParameter 1) ∈ range j₁
    rw [h₁]
    simpa only [hUpper ((-1) * s)] using (W.full_sides b hb ((-1) * s)).2
  have hInterior := (W.zero_smooth_interior hδ hb hZero).2
  intro z hz
  rcases z with ⟨s, t⟩
  change 0 ≤ t ∧ t ≤ 1 at hz
  rcases eq_or_lt_of_le hz.1 with h0 | h0
  · subst t
    exact continuation_completed_physicallySmooth_at_track_edge W.tube b hb K hω
      principal zeroth hCoefficients hWeak g hg hEmb hLag false s hLowerTrace
  rcases eq_or_lt_of_le hz.2 with h1 | h1
  · subst t
    exact continuation_completed_physicallySmooth_at_fixed_edge W.tube b hb K hω
      principal zeroth hCoefficients hWeak j₁ hj₁ true s hUpperTrace
  have hi : (s, t) ∈ Floer.openStrip := ⟨h0, h1⟩
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  exact ((hInterior (s, t) hi).contMDiffAt (ho.mem_nhds hi)).contMDiffWithinAt

end JainFirst.Unconditional.ContinuationBreakingFrames
