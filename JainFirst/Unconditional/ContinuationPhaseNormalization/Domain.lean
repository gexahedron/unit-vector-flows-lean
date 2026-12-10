module

public import JainFirst.Unconditional.ContinuationPhaseNormalization.Core
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Analysis.SmoothBoundedObservationIntegral
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# The fixed physical observation with explicit test data

These are the literal domain and integral of `physicalPhaseDomain` and
`physicalPhase` at the identity fibre alignment. Their cutoff and covector are
explicit arguments so this proof need not import the unrelated trine gluing
construction used to package `InteriorPhaseTest`. The same supplied chart,
offset, cutoff and covector occur in every expression.

The compact-support continuity argument is the existing physical-phase proof,
with the test record expanded into its mathematical fields.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhaseNormalization

open Floer NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "PhaseChart" => PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E))
  (ModelWithCorners.prod IP I) (Point × E) (Point × M) ∞

/-- The original physical phase domain with its compact test written explicitly. -/
def referenceDomain (β : Point → ℝ) (C : PhaseChart) (a₀ : ℝ) : Set C(Point, M) :=
  {m | ∀ z ∈ tsupport β, (z - (a₀, 0), m z) ∈ C.target}

/-- The original integral in the fixed inverse chart; the fibre alignment is
the identity, as in the retained continuation reference phase. -/
def referencePhase (β : Point → ℝ) (ℓ : E →L[ℝ] ℝ) (C : PhaseChart)
    (a₀ : ℝ) (m : C(Point, M)) : ℝ :=
  ∫ z in tsupport β, β z * ℓ (C.symm (z - (a₀, 0), m z)).2
    ∂(volume.restrict openStrip)

theorem referenceDomain_isOpen (β : Point → ℝ) (hβ : HasCompactSupport β)
    (C : PhaseChart) (a₀ : ℝ) : IsOpen (referenceDomain β C a₀) := by
  let B := tsupport β
  let : CompactSpace B := isCompact_iff_compactSpace.1 hβ.isCompact
  let F : C(Point, M) × B → Point × M := fun q ↦ (q.2.val - (a₀, 0), q.1 q.2.val)
  have hF : Continuous F :=
    (((continuous_subtype_val.comp continuous_snd).sub continuous_const).prodMk
      (continuous_eval.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
  apply isOpen_iff_mem_nhds.2
  intro m hm
  have hSub : ({m} : Set C(Point, M)) ×ˢ (univ : Set B) ⊆ F ⁻¹' C.target := by
    rintro ⟨f, z⟩ ⟨hf, _⟩
    have he : f = m := mem_singleton_iff.mp hf
    subst f
    exact hm z.val z.property
  obtain ⟨U, V, hU, _, hmU, hBV, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (C.open_target.preimage hF) hSub
  refine Filter.mem_of_superset (hU.mem_nhds (hmU (mem_singleton m))) ?_
  intro f hf z hz
  have hMem : (f, (⟨z, hz⟩ : B)) ∈ U ×ˢ V :=
    ⟨hf, hBV (mem_univ (⟨z, hz⟩ : B))⟩
  exact hProd hMem

theorem referencePhase_continuousOn (β : Point → ℝ) (hβ : Continuous β)
    (hCompact : HasCompactSupport β) (ℓ : E →L[ℝ] ℝ)
    (C : PhaseChart) (a₀ : ℝ) :
    ContinuousOn (referencePhase β ℓ C a₀) (referenceDomain β C a₀) := by
  let O := referenceDomain β C a₀
  let B := tsupport β
  let : CompactSpace B := isCompact_iff_compactSpace.1 hCompact.isCompact
  let ν : Measure Point := volume.restrict openStrip
  let μ₀ : Measure Point := Measure.restrict ν B
  let : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict.2 hCompact.isCompact.measure_lt_top.ne
  let μ : Measure B := μ₀.comap Subtype.val
  let g : O × B → Point × M := fun q ↦ (q.2.val - (a₀, 0), q.1.val q.2.val)
  have hg : Continuous g :=
    (((continuous_subtype_val.comp continuous_snd).sub continuous_const).prodMk
      (continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))))
  have hInv : Continuous (fun q : O × B ↦ C.symm (g q)) :=
    C.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous hg
      (fun q ↦ q.1.property q.2.val q.2.property)
  let f : O × B → ℝ := fun q ↦ β q.2.val * ℓ (C.symm (g q)).2
  have hf : Continuous f :=
    (hβ.comp (continuous_subtype_val.comp continuous_snd)).mul
      (ℓ.continuous.comp (continuous_snd.comp hInv))
  let prepared (m : O) : C(B, ℝ) :=
    ⟨fun z ↦ f (m, z), hf.comp (continuous_const.prodMk continuous_id)⟩
  have hPrepared : Continuous prepared :=
    ContinuousMap.continuous_of_continuous_uncurry _ hf
  let bounded (m : O) : B →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (prepared m)
  have hBounded : Continuous bounded :=
    (ContinuousMap.isometryEquivBoundedOfCompact B ℝ).continuous.comp hPrepared
  apply continuousOn_iff_continuous_domRestrict.2
  refine ((boundedObservationIntegral μ).continuous.comp hBounded).congr ?_
  intro m
  rw [Function.comp_apply, boundedObservationIntegral_apply]
  let h : Point → ℝ := fun z ↦ β z * ℓ (C.symm (z - (a₀, 0), m.val z)).2
  have hB : MeasurableSet B := (isClosed_tsupport β).measurableSet
  change (∫ z : B, h z.val ∂(Measure.comap Subtype.val μ₀)) = referencePhase β ℓ C a₀ m.val
  calc
    _ = ∫ z in B, h z ∂μ₀ := integral_subtype_comap (μ := μ₀) hB h
    _ = _ := by
      change (∫ z, h z ∂Measure.restrict (Measure.restrict ν B) B) =
        ∫ z, h z ∂Measure.restrict ν B
      exact congrArg (fun μ : Measure Point ↦ ∫ z, h z ∂μ)
        (Measure.restrict_restrict_of_subset (μ := ν) (Subset.rfl : B ⊆ B))

/-- The original continuous compactified strip map read on physical coordinates. -/
def physicalReadback (m : C(ChordInterval × ChordInterval, M)) : C(Point, M) :=
  ⟨stripMap m, m.continuous.comp
    ((Floer.continuous_stripParameter.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))⟩

/-- Only compact windows of the original closed strip are used. The transverse
projection extends the same maps constantly outside the physical strip. -/
theorem physicalProfile_tendsto_of_compact_windows
    (w : ℕ → C(ChordInterval × ChordInterval, M))
    (u : C(ChordInterval × ChordInterval, M)) (a : ℕ → ℝ)
    (h : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n) (z + (a n, 0)))
        (stripMap u) atTop K) :
    Tendsto (fun n ↦ physicalTranslate (-a n) (physicalReadback (w n))) atTop
      (𝓝 (physicalReadback u)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
  intro K hK
  let g (z : Point) : Point := (z.1, (chordParameter z.2 : ℝ))
  have hg : Continuous g := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  have hc : g '' K ⊆ closedStrip := by
    rintro _ ⟨z, _, rfl⟩
    exact (chordParameter z.2).property
  have hh := h (g '' K) (hK.image hg) hc
  rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
  intro ε hε
  filter_upwards [hh ε hε] with n hn z hz
  have hpar : chordParameter (chordParameter z.2 : ℝ) = chordParameter z.2 :=
    projIcc_of_mem zero_le_one (chordParameter z.2).property
  have hp := hn (g z) (mem_image_of_mem g hz)
  simpa only [g, physicalTranslate_apply, physicalReadback, ContinuousMap.coe_mk,
    stripMap, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    sub_neg_eq_add, add_zero, sub_zero, hpar] using hp

end JainFirst.Unconditional.ContinuationPhaseNormalization
