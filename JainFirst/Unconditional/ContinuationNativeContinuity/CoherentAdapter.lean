module

public import JainFirst.Unconditional.ContinuationNativeContinuity.EquationAdapter
public import JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite

/-!
# Native continuity of the supplied coherent correction family

This adapter consumes the exact finite correction family and the local
certificate supplied by the coherent-corrections producer at PR #193,
source checkpoint ffd0d8cbefd46a9983df55c9f03e3f8ea9d3b5ea and documentation
checkpoint fad1dfdc9ab55bcd47ef39905b62b969df99fc2f.

The family, its common final neck, its original physical phases and each
supplied source gauge are retained. The phase neighbourhood is used only
to prove continuity at its own base on the existing closed neck ray.
Regional membership is read from the same selected correction, while
regional evaluation is discharged by the background certificate already
contained in the original local equation certificate.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNativeContinuity

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Unconditional.ContinuationPhysicalPhase
open JainFirst.Unconditional.ContinuationCoherentCorrections

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

section PhaseNeighbourhood

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [TopologicalSpace H]
  {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {form : SmoothTwoForm I M} {P : StripData form}
  {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}
  {u : Strip P input output} {start : ℝ}
  {planes : Ici start → Bool → ℝ → Submodule ℝ X}
  {T : ∀ R : Ici start, SpatialStripTube I (M := M) δ (planes R)}
  {shift : ℝ → ℝ} {hδ : 0 ≤ δ}

/-- Continuity on the supplied phase neighbourhood implies continuity
at the same base in the original source-gauge domain of the same final ray.
Only subtype inclusions are used; no gauge or state is replaced. -/
theorem continuousAt_carriedState_of_phaseNeighbourhood
    (F : OriginalPhysicalPhaseSlice u T shift hδ)
    {N : ℝ} (hPhaseNeck : F.neck ≤ N) (a : Ici N)
    (G : ContinuousWeightedSourceGaugeFamily planes
      (neckRayInclusion (F.start_le.trans hPhaseNeck) a))
    (V : PhysicalPhaseGaugeNeighborhood F
      (a := neckRayInclusion hPhaseNeck a) G)
    (state : ∀ R : Ici N,
      StripW1p δ (planes (neckRayInclusion (F.start_le.trans hPhaseNeck) R)) 4)
    (hContinuous : Continuous (fun p : V.laterDomain N ↦
      ((G.gauge (V.originalInclusion N p)).sourceEquiv δ hδ 4).symm
        (state ⟨(V.originalInclusion N p).val.val,
          V.originalInclusion_neck_ge N p⟩))) :
    ContinuousAt
      (carriedState (neckRayInclusion (F.start_le.trans hPhaseNeck)) G hδ state)
      ⟨a, G.base_mem⟩ := by
  let j (q : GaugeDomain (neckRayInclusion (F.start_le.trans hPhaseNeck)) G) :
      (physicalPhaseGauge F (a := neckRayInclusion hPhaseNeck a) G).neighborhood :=
    ⟨neckRayInclusion hPhaseNeck q.val, q.property⟩
  have hj : Continuous j :=
    ((continuous_neckRayInclusion hPhaseNeck).comp continuous_subtype_val).subtype_mk _
  let U := j ⁻¹' V.domain
  have hU : IsOpen U := V.isOpen_domain.preimage hj
  have hBase : (⟨a, G.base_mem⟩ :
      GaugeDomain (neckRayInclusion (F.start_le.trans hPhaseNeck)) G) ∈ U :=
    V.base_mem_domain
  let lift (q : U) : V.laterDomain N :=
    ⟨j q.val, q.property, q.val.val.property⟩
  have hLift : Continuous lift :=
    (hj.comp continuous_subtype_val).subtype_mk _
  have hLocal : Continuous (fun q : U ↦
      carriedState (neckRayInclusion (F.start_le.trans hPhaseNeck)) G hδ state q.val) := by
    simpa only [Function.comp_def, carriedState, lift, j,
      PhysicalPhaseGaugeNeighborhood.originalInclusion,
      nativeGaugeParameterInclusion, neckRayInclusion] using hContinuous.comp hLift
  have hAt : ContinuousAt (fun q : U ↦
      carriedState (neckRayInclusion (F.start_le.trans hPhaseNeck)) G hδ state q.val)
      ⟨⟨a, G.base_mem⟩, hBase⟩ :=
    hLocal.continuousAt
  exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff
    (g := carriedState (neckRayInclusion (F.start_le.trans hPhaseNeck)) G hδ state)
    (x := (⟨⟨a, G.base_mem⟩, hBase⟩ : U))).mp hAt

end PhaseNeighbourhood

section SameFiniteFamily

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

/-- Read regional membership from the same original finite-family state.
The correction is not replaced by another zero or a smaller-ball witness. -/
theorem correctionAt_mem_original_region
    (S : FiniteFramedCorrections T phase A hδ)
    (i : ι) (R : ℝ) (hR : S.family.threshold ≤ R) :
    S.correctionAt i R hR ∈
      ((T i).frames R ((S.frames_start_le_threshold i).trans hR)).tube.region := by
  let p : FramedFiniteParameter T phase A :=
    ⟨i, ⟨R, (S.inverse_neck_le_threshold i).trans hR⟩⟩
  exact (S.family.correction_spec p hR).2.2.1

/-- Consume the exact original coherent-corrections local certificate.
Every member's literal restored native map is continuous on all of the
already supplied common final ray, including its first neck.

The hypothesis C is the local clause returned by the original producer
after S, N and hN have been supplied. In particular it includes the actual
original equation certificate, the original physical phase neighbourhood,
its recorded base point, and continuity of the same S.later hN states.
No native-map continuity or additional recovery premise is assumed. -/
theorem continuous_nativeMap_of_coherentCorrections
    {ordinary : ∀ i, StripData (form i)} {L₀ L₁ : ∀ i, Set (M i)}
    {x y : ∀ i, HamiltonianChord (ordinary i) (L₀ i) (L₁ i)}
    {u : ∀ i, Strip (ordinary i) (x i) (y i)} {shift : ∀ _i, ℝ → ℝ}
    (F : ∀ i, OriginalPhysicalPhaseSlice (u i)
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).tube) (shift i) hδ)
    {physicalInverse : ∀ i, FramedSliceInverse (T i) (physicalPhaseExtension (F i))}
    (S : FiniteFramedCorrections T (fun i ↦ physicalPhaseExtension (F i))
      physicalInverse hδ)
    {N : ℝ} (hN : S.family.threshold ≤ N)
    (hPhaseNeck : ∀ i, (F i).neck ≤ N)
    (C : ∀ (i : ι) (a : Ici N),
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
              ((S.later hN).correctionAt i (V.originalInclusion N p).val.val
                (V.originalInclusion_neck_ge N p)))) :
    ∀ i, Continuous (fun R : Ici N ↦
      ((T i).frames R.val
        (((S.frames_start_le_threshold i).trans hN).trans R.property)).tube.map
          ((S.later hN).correctionAt i R.val R.property)) := by
  intro i
  let W := fun R : Ici (T i).start ↦ (T i).frames R.val R.property
  let parameter : Ici N → Ici (T i).start :=
    neckRayInclusion ((F i).start_le.trans (hPhaseNeck i))
  let state (R : Ici N) :=
    (S.later hN).correctionAt i R.val R.property
  have hParameter : Continuous parameter :=
    continuous_neckRayInclusion ((F i).start_le.trans (hPhaseNeck i))
  have hRegional (R : Ici N) :
      state R ∈ (W (parameter R)).tube.region :=
    correctionAt_mem_original_region (S.later hN) i R.val R.property
  change Continuous (fun R : Ici N ↦ (W (parameter R)).tube.map (state R))
  apply continuous_iff_continuousAt.2
  intro a
  obtain ⟨G, hOriginal, V, _p₀, _hBase, hContinuous⟩ := C i a
  have hCoordinate : ContinuousAt (carriedState parameter G hδ state)
      ⟨a, G.base_mem⟩ :=
    continuousAt_carriedState_of_phaseNeighbourhood
      (F i) (hPhaseNeck i) a G V state hContinuous
  have hReadout : RegionalReadoutContinuous (fun R ↦ (W R).tube) G hδ :=
    regionalReadoutContinuous_of_background W G hδ hOriginal.1
  let D := GaugeDomain parameter G
  let x (q : D) := carriedState parameter G hδ state q
  have hCancel (q : D) :
      ((G.gauge ⟨parameter q.val, q.property⟩).sourceEquiv δ hδ 4) (x q) =
        state q.val :=
    ((G.gauge ⟨parameter q.val, q.property⟩).sourceEquiv δ hδ 4).apply_symm_apply
      (state q.val)
  have hRegion (q : D) :
      ((G.gauge ⟨parameter q.val, q.property⟩).sourceEquiv δ hδ 4) (x q) ∈
        (W (parameter q.val)).tube.region := by
    rw [hCancel q]
    exact hRegional q.val
  let lift (q : D) : GaugeRegion (fun R ↦ (W R).tube) G hδ :=
    ⟨(⟨parameter q.val, q.property⟩, x q), hRegion q⟩
  have hGauge : Continuous (fun q : D ↦
      (⟨parameter q.val, q.property⟩ : G.neighborhood)) :=
    (hParameter.comp continuous_subtype_val).subtype_mk _
  have hLift : ContinuousAt lift ⟨a, G.base_mem⟩ :=
    (hGauge.continuousAt.prodMk hCoordinate).codRestrict hRegion
  have hLocal : ContinuousAt
      (fun q : D ↦ (W (parameter q.val)).tube.map (state q.val))
      ⟨a, G.base_mem⟩ := by
    have h := hReadout.continuousAt.comp hLift
    change ContinuousAt
      (fun q : D ↦ (W (parameter q.val)).tube.map
        (((G.gauge ⟨parameter q.val, q.property⟩).sourceEquiv δ hδ 4) (x q)))
      ⟨a, G.base_mem⟩ at h
    simpa only [hCancel] using h
  exact ((G.isOpen_neighborhood.preimage hParameter).isOpenEmbedding_subtypeVal.continuousAt_iff
    (g := fun R : Ici N ↦ (W (parameter R)).tube.map (state R))
    (x := (⟨a, G.base_mem⟩ : D))).mp hLocal

end SameFiniteFamily

end JainFirst.Unconditional.ContinuationNativeContinuity
