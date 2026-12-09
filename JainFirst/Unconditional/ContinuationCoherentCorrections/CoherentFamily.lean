module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite

/-!
# The original equation and phase predecessors give one coherent family

The original equation certificate supplies an actual source gauge at each
base neck.  The original physical phase theorem is applied to that gauge.
One common final threshold is chosen before the member or base neck, and
the already constructed finite correction family is restricted to that
ray.  Its original inverses, constants and selected states are unchanged.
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
  {hδ : 0 ≤ δ}

namespace FiniteFramedCorrections

/-- Produce actual original gauge witnesses and physical phase
neighbourhoods at every base of one common final ray.  The displayed
family `S'` is the literal restriction of `S`, and the first conclusion
identifies every one of its states with the earlier selected state.

`hEquation` is exactly the original equation predecessor's availability
of a local native C1 gauge for the supplied retained family; it contains
no correction or phase-continuity conclusion. -/
theorem exists_original_coherent_family [Finite ι]
    {ordinary : ∀ i, StripData (form i)} {L₀ L₁ : ∀ i, Set (M i)}
    {x y : ∀ i, HamiltonianChord (ordinary i) (L₀ i) (L₁ i)}
    {u : ∀ i, Strip (ordinary i) (x i) (y i)} {shift : ∀ i, ℝ → ℝ}
    (F : ∀ i, OriginalPhysicalPhaseSlice (u i)
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).tube) (shift i) hδ)
    {physicalInverse : ∀ i, FramedSliceInverse (T i) (physicalPhaseExtension (F i))}
    (S : FiniteFramedCorrections T (fun i ↦ physicalPhaseExtension (F i))
      physicalInverse hδ)
    (hEquation : ∀ (i : ι) (a : Ici (T i).start),
      ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).planes) a,
        HasLocalGaugeNativeC1
          (fun R : Ici (T i).start ↦ (T i).frames R.val R.property) G hδ) :
    ∃ (N : ℝ) (hN : S.family.threshold ≤ N) (hPhaseNeck : ∀ i, (F i).neck ≤ N),
      let S' := S.later hN
      (∀ (i : ι) (R : ℝ) (hR : N ≤ R),
        S'.correctionAt i R hR = S.correctionAt i R (hN.trans hR)) ∧
      ∀ (i : ι) (a : Ici N),
        ∃ G : ContinuousWeightedSourceGaugeFamily
          (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).planes)
          (neckRayInclusion ((F i).start_le.trans (hPhaseNeck i)) a),
          HasLocalGaugeNativeC1
            (fun R : Ici (T i).start ↦ (T i).frames R.val R.property) G hδ ∧
          ∃ (V : PhysicalPhaseGaugeNeighborhood (F i)
              (a := neckRayInclusion (hPhaseNeck i) a) G)
            (p₀ : V.laterDomain N),
            V.originalInclusion N p₀ =
              (⟨neckRayInclusion ((F i).start_le.trans (hPhaseNeck i)) a,
                G.base_mem⟩ : G.neighborhood) ∧
            Continuous (fun p : V.laterDomain N ↦
              ((G.gauge (V.originalInclusion N p)).sourceEquiv δ hδ 4).symm
                (S'.correctionAt i (V.originalInclusion N p).val.val
                  (V.originalInclusion_neck_ge N p))) := by
  obtain ⟨N, hN, hPhaseNeck, hContinuous⟩ :=
    S.exists_common_physicalPhase_continuity F
  refine ⟨N, hN, hPhaseNeck, ?_, ?_⟩
  · exact fun i R hR ↦ S.later_correctionAt hN i R hR
  · intro i a
    obtain ⟨G, hG⟩ := hEquation i
      (neckRayInclusion ((F i).start_le.trans (hPhaseNeck i)) a)
    obtain ⟨V, p₀, hBase, hCont⟩ := hContinuous i a G hG
    refine ⟨G, hG, V, p₀, hBase, ?_⟩
    simpa only [later_correctionAt] using hCont

end FiniteFramedCorrections

end JainFirst.Unconditional.ContinuationCoherentCorrections
