module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity

/-!
# One final neck for every original physical phase neighbourhood

The finite upper bound is taken before the member or base neck.  It places
the common Newton ray inside every supplied original physical phase ray.
The resulting continuity theorem refers to the same already selected
correction states and the same original inverse family.  Raising the neck
does not rerun Newton or change any of its constants.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Unconditional.ContinuationPhysicalPhase

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {ι : Type} {X H M Amb Feature : ι → Type}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, FiniteDimensional ℝ (X i)]
  [∀ i, TopologicalSpace (H i)] {I : ∀ i, ModelWithCorners ℝ (X i) (H i)}
  [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  [∀ i, IsManifold (I i) ∞ (M i)]
  [∀ i, NormedAddCommGroup (Amb i)] [∀ i, NormedSpace ℝ (Amb i)]
  [∀ i, NormedAddCommGroup (Feature i)] [∀ i, NormedSpace ℝ (Feature i)]
  [∀ i, ProperSpace (Feature i × (Point →L[ℝ] Feature i))]
  {form : ∀ i, SmoothTwoForm (I i) (M i)}
  {K : ∀ i, ContinuationData (form i)} {δ : ℝ}
  {lower upper : ∀ i, ChordInterval → Set (M i)}
  {lowerBrane upperBrane : ∀ i, ChordInterval → BraneData (I i) (M i)}
  {incl : ∀ i, SmoothEmbedding (I i) 𝓘(ℝ, Amb i) ∞ (M i) (Amb i)}
  {input output : ∀ i, C(ChordInterval, M i)}
  {preglue : ∀ i, ℝ → C(Square, M i)}
  {T : ∀ i, BreakingFrameFamily (incl i) (Feature i) (K i) δ
    (lower i) (upper i) (lowerBrane i) (upperBrane i) (input i) (output i) (preglue i)}
  {phase : ∀ i, ∀ R : Ici (T i).start, framedSource (T i) R →L[ℝ] ℝ}
  {A : ∀ i, FramedSliceInverse (T i) (phase i)} {hδ : 0 ≤ δ}

namespace FiniteFramedCorrections

/-- Restrict the same original family to a later neck.  The type keeps
the supplied frames, physical phases and inverses exactly fixed. -/
def later (S : FiniteFramedCorrections T phase A hδ)
    {N : ℝ} (hN : S.family.threshold ≤ N) :
    FiniteFramedCorrections T phase A hδ :=
  { S with family := S.family.later hN }

@[simp] theorem later_threshold (S : FiniteFramedCorrections T phase A hδ)
    {N : ℝ} (hN : S.family.threshold ≤ N) :
    (S.later hN).family.threshold = N := rfl

/-- No zero is chosen again when the common threshold is raised. -/
theorem later_correctionAt (S : FiniteFramedCorrections T phase A hδ)
    {N : ℝ} (hN : S.family.threshold ≤ N) (i : ι) (R : ℝ) (hR : N ≤ R) :
    (S.later hN).correctionAt i R hR = S.correctionAt i R (hN.trans hR) := rfl

/-- Choose one final threshold before any member, base neck or gauge.
At every later neck the exact original physical phase supplies an open
relative neighbourhood containing that base, on which the original
once-selected finite-family correction is continuous in the same gauge.

The input contains the actual original equation certificate.  Phase dual
continuity and nonvanishing are conclusions of the supplied physical phase
record, and the same `S.correctionAt` appears in the final output. -/
theorem exists_common_physicalPhase_continuity [Finite ι]
    {ordinary : ∀ i, StripData (form i)} {L₀ L₁ : ∀ i, Set (M i)}
    {x y : ∀ i, HamiltonianChord (ordinary i) (L₀ i) (L₁ i)}
    {u : ∀ i, Strip (ordinary i) (x i) (y i)} {shift : ∀ _i, ℝ → ℝ}
    (F : ∀ i, OriginalPhysicalPhaseSlice (u i)
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).tube) (shift i) hδ)
    {physicalInverse : ∀ i, FramedSliceInverse (T i) (physicalPhaseExtension (F i))}
    (S : FiniteFramedCorrections T (fun i ↦ physicalPhaseExtension (F i))
      physicalInverse hδ) :
    ∃ (N : ℝ) (hN : S.family.threshold ≤ N) (hPhaseNeck : ∀ i, (F i).neck ≤ N),
      ∀ (i : ι) (a : Ici N)
        (G : ContinuousWeightedSourceGaugeFamily
          (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).planes)
          (neckRayInclusion ((F i).start_le.trans (hPhaseNeck i)) a)),
        HasLocalGaugeNativeC1
          (fun R : Ici (T i).start ↦ (T i).frames R.val R.property) G hδ →
        ∃ (V : PhysicalPhaseGaugeNeighborhood (F i)
            (a := neckRayInclusion (hPhaseNeck i) a) G)
          (p₀ : V.laterDomain N),
          V.originalInclusion N p₀ =
            (⟨neckRayInclusion ((F i).start_le.trans (hPhaseNeck i)) a,
              G.base_mem⟩ : G.neighborhood) ∧
          Continuous (fun p : V.laterDomain N ↦
            ((G.gauge (V.originalInclusion N p)).sourceEquiv δ hδ 4).symm
              (S.correctionAt i (V.originalInclusion N p).val.val
                (hN.trans (V.originalInclusion_neck_ge N p)))) := by
  obtain ⟨phaseBound, hPhaseBound⟩ := exists_common_upper_bound (fun i ↦ (F i).neck)
  let N := max S.family.threshold phaseBound
  have hN : S.family.threshold ≤ N := le_max_left _ _
  have hPhaseNeck : ∀ i, (F i).neck ≤ N :=
    fun i ↦ (hPhaseBound i).trans (le_max_right _ _)
  refine ⟨N, hN, hPhaseNeck, ?_⟩
  intro i a G hOriginal
  obtain ⟨V⟩ := nonempty_physicalPhaseGaugeNeighborhood (F i)
    (a := neckRayInclusion (hPhaseNeck i) a) G
    (originalNativeC0_of_originalC1
      (fun R : Ici (T i).start ↦ (T i).frames R.val R.property) G hδ hOriginal)
  refine ⟨V, V.basePoint N a.property, V.originalInclusion_basePoint N a.property, ?_⟩
  apply S.continuous_correctionAt i G hOriginal
    (V.originalInclusion N) (V.continuous_originalInclusion N)
    (fun p ↦ hN.trans (V.originalInclusion_neck_ge N p))
  · exact V.continuous_extendedFunctional N
  · exact V.extendedFunctional_ne_zero N

end FiniteFramedCorrections

end JainFirst.Unconditional.ContinuationCoherentCorrections
