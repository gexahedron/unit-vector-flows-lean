module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFiniteContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback

/-!
# The original physical phase supplies the final correction neighbourhood

The physical functional is supplied only after its original phase neck.
Its extension to the earlier frame ray is used solely to type the sliced
inverse family; every parameter in the continuity theorem lies on the
original physical phase ray.  There the extension is literally the supplied
functional, with its original surjectivity and kernel.

The original C1 equation certificate supplies its own native C0 projection.
The phase theorem is then applied to that same gauge, and its open phase
neighbourhood is intersected with the common Newton ray.  This proves
continuity of the already selected finite corrections without assuming
continuity of their inverses or fitting them in an origin-centred C1 ball.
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

section NativeProjection

variable {Q X H M Amb Feature : Type} [TopologicalSpace Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup Feature] [NormedSpace ℝ Feature]
  [ProperSpace (Feature × (Point →L[ℝ] Feature))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {input output : C(ChordInterval, M)} {centre : Q → C(Square, M)}
  {coefficients : FixedCoefficients incl Feature}

/-- Retain exactly the native-map, radius and region clauses of the
supplied original equation certificate, in its same original gauge. -/
theorem originalNativeC0_of_originalC1
    (W : ∀ q : Q, FramedSectionAt K δ lower upper lowerBrane upperBrane
      input output coefficients (centre q))
    {a : Q} (G : ContinuousWeightedSourceGaugeFamily (fun q ↦ (W q).planes) a)
    (hδ : 0 ≤ δ) (hOriginal : HasLocalGaugeNativeC1 W G hδ) :
    HasLocalGaugeNativeC0 (fun q ↦ (W q).tube) G hδ := by
  obtain ⟨ρ, hρ, U, hU, ha, hRegion, _, _, hNative⟩ := hOriginal.2.2
  exact ⟨ρ, hρ, U, hU, ha, hRegion, hNative⟩

end NativeProjection

section PhysicalPhase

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
  (F : OriginalPhysicalPhaseSlice u T shift hδ)

/-- Extend the supplied functional only for the type of the original
frame ray.  Every admitted physical neck uses its literal original value. -/
def physicalPhaseExtension (R : Ici start) : StripW1p δ (planes R) 4 →L[ℝ] ℝ :=
  if h : F.neck ≤ R.val then F.functional ⟨R.val, h⟩ else 0

/-- No physical functional is changed by the extension on its actual ray. -/
@[simp] theorem physicalPhaseExtension_on_ray (R : Ici F.neck) :
    physicalPhaseExtension F (neckRayInclusion F.start_le R) = F.functional R := by
  simp only [physicalPhaseExtension, neckRayInclusion, dif_pos R.property]

/-- The original surjectivity is retained at every neck where the
physical phase is defined. -/
theorem physicalPhaseExtension_surjective (R : Ici F.neck) :
    Surjective (physicalPhaseExtension F (neckRayInclusion F.start_le R)) := by
  rw [physicalPhaseExtension_on_ray]
  exact F.functional_surjective R

variable {a : Ici F.neck}
  (G : ContinuousWeightedSourceGaugeFamily planes (neckRayInclusion F.start_le a))

/-- The same original gauge, restricted to the original physical phase ray. -/
abbrev physicalPhaseGauge :=
  G.pullbackParameters (neckRayInclusion F.start_le)
    (continuous_neckRayInclusion F.start_le) a

/-- Only the open neighbourhood and dual continuity are retained from
the original phase theorem; no continuity conclusion is assumed anew. -/
structure PhysicalPhaseGaugeNeighborhood where
  domain : Set (physicalPhaseGauge F G).neighborhood
  isOpen_domain : IsOpen domain
  base_mem_domain :
    (⟨a, (physicalPhaseGauge F G).base_mem⟩ :
      (physicalPhaseGauge F G).neighborhood) ∈ domain
  continuous_phase : ContinuousOn
    (fun q : (physicalPhaseGauge F G).neighborhood ↦
      (F.functional q.val).comp
        (((physicalPhaseGauge F G).gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap)
    domain

/-- Apply the exact physical phase predecessor to the supplied original
equation gauge.  The native-map radius is not used to bound corrections. -/
theorem nonempty_physicalPhaseGaugeNeighborhood
    (hNative : HasLocalGaugeNativeC0 T G hδ) :
    Nonempty (PhysicalPhaseGaugeNeighborhood F G) := by
  obtain ⟨_, _, U, hU, ha, _, _, hPhase⟩ :=
    F.same_gauge_continuity G hNative
  exact ⟨⟨U, hU, ha, hPhase⟩⟩

namespace PhysicalPhaseGaugeNeighborhood

variable {F G} (V : PhysicalPhaseGaugeNeighborhood F G) (N : ℝ)

/-- Intersect the actual open phase neighbourhood with the final
common Newton ray, retaining every original parameter. -/
abbrev laterDomain :=
  {q : (physicalPhaseGauge F G).neighborhood // q ∈ V.domain ∧ N ≤ q.val.val}

/-- The literal inclusion into the original equation gauge neighbourhood. -/
def originalInclusion (p : V.laterDomain N) : G.neighborhood :=
  nativeGaugeParameterInclusion (neckRayInclusion F.start_le)
    (continuous_neckRayInclusion F.start_le) a G p.val

theorem continuous_originalInclusion : Continuous (V.originalInclusion N) :=
  (continuous_nativeGaugeParameterInclusion (neckRayInclusion F.start_le)
    (continuous_neckRayInclusion F.start_le) a G).comp continuous_subtype_val

theorem originalInclusion_neck_ge (p : V.laterDomain N) :
    N ≤ (V.originalInclusion N p).val.val :=
  p.property.2

/-- The neighbourhood remains open relative to the final common ray. -/
theorem isOpen_on_laterRay :
    IsOpen {q : {q : (physicalPhaseGauge F G).neighborhood // N ≤ q.val.val} |
      q.val ∈ V.domain} :=
  V.isOpen_domain.preimage continuous_subtype_val

/-- Every admitted base neck belongs to this actual restricted
neighbourhood; thus the continuity conclusion is local at that base. -/
def basePoint (ha : N ≤ a.val) : V.laterDomain N :=
  ⟨⟨a, (physicalPhaseGauge F G).base_mem⟩, V.base_mem_domain, ha⟩

@[simp] theorem originalInclusion_basePoint (ha : N ≤ a.val) :
    V.originalInclusion N (V.basePoint N ha) =
      (⟨neckRayInclusion F.start_le a, G.base_mem⟩ : G.neighborhood) :=
  Subtype.ext rfl

/-- The pulled functional is continuous through exactly the original
source equivalences on the final restricted neighbourhood. -/
theorem continuous_extendedFunctional :
    Continuous (fun p : V.laterDomain N ↦
      (physicalPhaseExtension F (V.originalInclusion N p).val).comp
        ((G.gauge (V.originalInclusion N p)).sourceEquiv δ hδ 4).toContinuousLinearMap) := by
  have h := V.continuous_phase.comp_continuous
    (continuous_subtype_val : Continuous (fun p : V.laterDomain N ↦ p.val))
    (fun p ↦ p.property.1)
  apply h.congr
  intro p
  change (F.functional p.val.val).comp
      (((physicalPhaseGauge F G).gauge p.val).sourceEquiv δ hδ 4).toContinuousLinearMap =
    (physicalPhaseExtension F (neckRayInclusion F.start_le p.val.val)).comp
      ((G.gauge (V.originalInclusion N p)).sourceEquiv δ hδ 4).toContinuousLinearMap
  rw [physicalPhaseExtension_on_ray]
  rfl

/-- This is the original physical surjectivity, at every parameter of
the final neighbourhood, rather than a new phase hypothesis. -/
theorem extendedFunctional_surjective (p : V.laterDomain N) :
    Surjective (physicalPhaseExtension F (V.originalInclusion N p).val) :=
  physicalPhaseExtension_surjective F p.val.val

theorem extendedFunctional_ne_zero (p : V.laterDomain N) :
    physicalPhaseExtension F (V.originalInclusion N p).val ≠ 0 := by
  intro hzero
  obtain ⟨x, hx⟩ := V.extendedFunctional_surjective N p (1 : ℝ)
  have h : (0 : ℝ) = 1 := by simpa only [hzero, ContinuousLinearMap.zero_apply] using hx
  exact zero_ne_one h

end PhysicalPhaseGaugeNeighborhood

end PhysicalPhase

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

namespace FiniteFramedCorrections

/-- Attach the exact original physical phase neighbourhood to the
same once-selected finite correction family.  The phase equality is
literal for families indexed by `physicalPhaseExtension`; the only
analytic input is the original equation-continuity certificate. -/
theorem exists_continuous_physicalPhase_correctionAt
    (S : FiniteFramedCorrections T phase A hδ) (i : ι)
    {P : StripData (form i)} {L₀ L₁ : Set (M i)}
    {x y : HamiltonianChord P L₀ L₁} {u : Strip P x y} {shift : ℝ → ℝ}
    (F : OriginalPhysicalPhaseSlice u
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).tube) shift hδ)
    (hSamePhase : phase i = physicalPhaseExtension F)
    {a : Ici F.neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).planes)
      (neckRayInclusion F.start_le a))
    (hOriginal : HasLocalGaugeNativeC1
      (fun R : Ici (T i).start ↦ (T i).frames R.val R.property) G hδ)
    (ha : S.family.threshold ≤ a.val) :
    ∃ (V : PhysicalPhaseGaugeNeighborhood F G)
      (p₀ : V.laterDomain S.family.threshold),
      V.originalInclusion S.family.threshold p₀ =
        (⟨neckRayInclusion F.start_le a, G.base_mem⟩ : G.neighborhood) ∧
      Continuous (fun p : V.laterDomain S.family.threshold ↦
        ((G.gauge (V.originalInclusion S.family.threshold p)).sourceEquiv δ hδ 4).symm
          (S.correctionAt i (V.originalInclusion S.family.threshold p).val.val
            (V.originalInclusion_neck_ge S.family.threshold p))) := by
  obtain ⟨V⟩ := nonempty_physicalPhaseGaugeNeighborhood F G
    (originalNativeC0_of_originalC1
      (fun R : Ici (T i).start ↦ (T i).frames R.val R.property) G hδ hOriginal)
  refine ⟨V, V.basePoint S.family.threshold ha,
    V.originalInclusion_basePoint S.family.threshold ha, ?_⟩
  apply S.continuous_correctionAt i G hOriginal
    (V.originalInclusion S.family.threshold)
    (V.continuous_originalInclusion S.family.threshold)
    (V.originalInclusion_neck_ge S.family.threshold)
  · simpa only [hSamePhase] using V.continuous_extendedFunctional S.family.threshold
  · intro p
    simpa only [hSamePhase] using V.extendedFunctional_ne_zero S.family.threshold p

/-- When the finite family is indexed by the original physical phases,
the phase-identification equality in the preceding theorem is reflexive.
No phase-continuity or phase-nonzero hypothesis remains in the interface. -/
theorem exists_continuous_original_phase_correctionAt
    {ordinary : ∀ i, StripData (form i)} {L₀ L₁ : ∀ i, Set (M i)}
    {x y : ∀ i, HamiltonianChord (ordinary i) (L₀ i) (L₁ i)}
    {u : ∀ i, Strip (ordinary i) (x i) (y i)} {shift : ∀ i, ℝ → ℝ}
    (F : ∀ i, OriginalPhysicalPhaseSlice (u i)
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).tube) (shift i) hδ)
    {physicalInverse : ∀ i, FramedSliceInverse (T i) (physicalPhaseExtension (F i))}
    (S : FiniteFramedCorrections T (fun i ↦ physicalPhaseExtension (F i))
      physicalInverse hδ)
    (i : ι) {a : Ici (F i).neck}
    (G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).planes)
      (neckRayInclusion (F i).start_le a))
    (hOriginal : HasLocalGaugeNativeC1
      (fun R : Ici (T i).start ↦ (T i).frames R.val R.property) G hδ)
    (ha : S.family.threshold ≤ a.val) :
    ∃ (V : PhysicalPhaseGaugeNeighborhood (F i) G)
      (p₀ : V.laterDomain S.family.threshold),
      V.originalInclusion S.family.threshold p₀ =
        (⟨neckRayInclusion (F i).start_le a, G.base_mem⟩ : G.neighborhood) ∧
      Continuous (fun p : V.laterDomain S.family.threshold ↦
        ((G.gauge (V.originalInclusion S.family.threshold p)).sourceEquiv δ hδ 4).symm
          (S.correctionAt i (V.originalInclusion S.family.threshold p).val.val
            (V.originalInclusion_neck_ge S.family.threshold p))) :=
  S.exists_continuous_physicalPhase_correctionAt i (F i) rfl G hOriginal ha

end FiniteFramedCorrections

end SameFiniteFamily

end JainFirst.Unconditional.ContinuationCoherentCorrections
