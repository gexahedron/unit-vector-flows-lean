module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesGraph
public import JainFirst.Analysis.SmoothBoundedObservationIntegral
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart

/-!
A fixed augmented reference chart defines the physical phase on an open
set of actual continuous strip maps. Plateau equality with the reference
chart, on the full displacement ball, gives exact pullback for every
regional state of a varying splice. Neither the state region nor the
component covector is changed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (K : InteriorPhaseTest E)
  (C : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E)) (ModelWithCorners.prod IP I) (Point × E) (Point × M) ∞)
  (a₀ : ℝ)

local notation "Spt" => tsupport K.cutoff

/-- Only the coordinates on the fixed compact support of the covector
enter the domain of the physical observation. -/
def physicalPhaseDomain : Set C(Point, M) :=
  {m | ∀ w ∈ Spt, (w - (a₀, 0), m w) ∈ C.target}

theorem isOpen_physicalPhaseDomain : IsOpen (physicalPhaseDomain K C a₀) := by
  let B := Spt
  let : CompactSpace B := isCompact_iff_compactSpace.1 K.compact.isCompact
  let F : C(Point, M) × B → Point × M := fun q ↦ (q.2.val - (a₀, 0), q.1 q.2.val)
  have hF : Continuous F :=
    (((continuous_subtype_val.comp continuous_snd).sub continuous_const).prodMk
      (continuous_eval.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
  apply isOpen_iff_mem_nhds.2
  intro m hm
  have hSub : ({m} : Set C(Point, M)) ×ˢ (univ : Set B) ⊆ F ⁻¹' C.target := by
    rintro ⟨f,w⟩ ⟨hf,_⟩
    have e : f = m := mem_singleton_iff.mp hf
    subst f
    exact hm w.val w.property
  obtain ⟨U, V, hU, _, hmU, hBV, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (C.open_target.preimage hF) hSub
  refine Filter.mem_of_superset (hU.mem_nhds (hmU (mem_singleton m))) ?_
  intro f hf w hw
  have hMem : (f, (⟨w, hw⟩ : B)) ∈ U ×ˢ V :=
    ⟨hf, hBV (mem_univ (⟨w, hw⟩ : B))⟩
  exact hProd hMem

/-- Physical phase fixed by the same model covector and tubular inverse
at all later necks. The inverse coordinate is expressed in the original
component fibre by the fixed alignment. -/
def physicalPhase (e : E ≃L[ℝ] E) (m : C(Point, M)) : ℝ :=
  ∫ w in Spt, K.cutoff w * K.covector (e (C.symm (w - (a₀, 0), m w)).2) ∂ν

theorem continuousOn_physicalPhase (e : E ≃L[ℝ] E) :
    ContinuousOn (physicalPhase K C a₀ e) (physicalPhaseDomain K C a₀) := by
  let O := physicalPhaseDomain K C a₀
  let B := Spt
  let : CompactSpace B := isCompact_iff_compactSpace.1 K.compact.isCompact
  let μ₀ : Measure Point := Measure.restrict ν B
  let : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict.2 K.compact.isCompact.measure_lt_top.ne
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
  let f : O × B → ℝ := fun q ↦
    K.cutoff q.2.val * K.covector (e (C.symm (g q)).2)
  have hf : Continuous f :=
    (K.smooth.continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
      (K.covector.continuous.comp
        (e.continuous.comp (continuous_snd.comp hInv)))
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
  let h : Point → ℝ := fun w ↦
    K.cutoff w * K.covector (e (C.symm (w - (a₀, 0), m.val w)).2)
  have hB : MeasurableSet B := (isClosed_tsupport K.cutoff).measurableSet
  change (∫ w : B, h w.val ∂(Measure.comap Subtype.val μ₀)) = physicalPhase K C a₀ e m.val
  calc
    _ = ∫ w in B, h w ∂μ₀ := integral_subtype_comap (μ := μ₀) hB h
    _ = _ := by
      change (∫ w, h w ∂Measure.restrict (Measure.restrict ν B) B) =
        ∫ w, h w ∂Measure.restrict ν B
      exact congrArg (fun μ : Measure Point ↦ ∫ w, h w ∂μ)
        (Measure.restrict_restrict_of_subset (μ := ν) (Subset.rfl : B ⊆ B))

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The actual map shifted back by the exact component shift. -/
def shiftedPhysicalMap (a : ℝ) (m : C(ChordInterval × ChordInterval, M)) : C(Point, M) :=
  ⟨fun w ↦ stripMap m (w - (a, 0)),
    (SpatialStripTube.continuous_stripMap m).comp (continuous_id.sub continuous_const)⟩

/-- Changing from the native compactified map to its shifted physical
map is continuous in the two compact-open topologies. -/
theorem continuous_shiftedPhysicalMap (a : ℝ) :
    Continuous (shiftedPhysicalMap a : C(ChordInterval × ChordInterval, M) → C(Point, M)) := by
  let k : C(Point, ChordInterval × ChordInterval) :=
    ⟨fun z ↦ (stripParameter (z - (a, 0)).1, chordParameter (z - (a, 0)).2),
      ((Floer.continuous_stripParameter.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)).comp (continuous_id.sub continuous_const)⟩
  refine (ContinuousMap.continuous_precomp (Z := M) k).congr ?_
  intro m
  ext w
  rfl

/-- The pullback uses plateau coincidence on the **whole** original
ball, not a local estimate near the zero state. -/
theorem physicalPhase_pullback_of_plateau
    (e : E ≃L[ℝ] E) (hδ : 0 ≤ δ)
    (T : SpatialStripTube I (M := M) δ planes) (a : ℝ)
    (hPlateau : ∀ w ∈ Spt, ∀ v ∈ ball (0 : E) T.radius,
      (w - (a₀, 0), v) ∈ C.source ∧
      C (w - (a₀, 0), v) = (w - (a₀, 0), T.tube (w - (a, 0), v)))
    (x : StripW1p δ planes 4) (hx : x ∈ T.region) :
    shiftedPhysicalMap a (T.map x) ∈ physicalPhaseDomain K C a₀ ∧
    physicalPhase K C a₀ e (shiftedPhysicalMap a (T.map x)) =
      K.ambientFunctional δ hδ a e x.val := by
  let m := shiftedPhysicalMap a (T.map x)
  let model (w : Point) := T.fullBoundedValue x (w - (a, 0))
  have hEval (w : Point) (hw : w ∈ Spt) :
      (w - (a₀, 0), m w) ∈ C.target ∧ (C.symm (w - (a₀, 0), m w)).2 = model w := by
    have hw' : w - (a, 0) ∈ Floer.closedStrip := by
      change (w - (a, 0)).2 ∈ Icc (0 : ℝ) 1
      rw [Prod.snd_sub, sub_zero]
      exact Ioo_subset_Icc_self (K.interior hw)
    have hBall : model w ∈ ball (0 : E) T.radius := by
      change T.fullBoundedValue x (w - (a, 0)) ∈ _
      rw [T.fullBoundedValue_apply]
      exact T.value_ball hx _
    have hm : m w = T.tube (w - (a, 0), model w) := by
      change stripMap (T.map x) (w - (a, 0)) = _
      exact T.stripMap_eq_tube_fullBoundedValue hx hw'
    obtain ⟨hSrc, hForward⟩ := hPlateau w hw (model w) hBall
    have hPt : C (w - (a₀, 0), model w) = (w - (a₀, 0), m w) :=
      hForward.trans (congrArg (fun y ↦ (w - (a₀, 0), y)) hm.symm)
    refine ⟨hPt ▸ C.map_source hSrc, ?_⟩
    have hPointInv : C.symm (w - (a₀, 0), m w) = (w - (a₀, 0), model w) :=
      (congrArg (fun y : Point × M ↦ C.symm y) hPt).symm.trans (C.left_inv hSrc)
    have hRead := congrArg (fun z : Point × E ↦ z.2) hPointInv
    exact hRead
  refine ⟨fun w hw ↦ (hEval w hw).1, ?_⟩
  rw [K.ambientFunctional_apply_tube hδ T x a e]
  let g : Point → ℝ := fun w ↦ K.cutoff w * K.covector (e (model w))
  have hShift :
      (∫ z, K.cutoff (z + (a, 0)) * K.covector (e (T.fullBoundedValue x z)) ∂ν) =
        ∫ w, g w ∂ν := by
    have hmShift : MeasurableEmbedding (fun z : Point ↦ z + (a, 0)) :=
      (Homeomorph.addRight ((a, 0) : Point)).measurableEmbedding
    simpa only [g, model, add_sub_cancel_right] using
      (measurePreserving_nativeStripShift a).integral_comp hmShift g
  rw [hShift]
  have hOff (w : Point) (hw : w ∉ Spt) : g w = 0 := by
    simp [g, image_eq_zero_of_notMem_tsupport hw]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero hOff)
  apply setIntegral_congr_fun (isClosed_tsupport K.cutoff).measurableSet
  intro w hw
  change K.cutoff w * K.covector (e (C.symm (w - (a₀, 0), m w)).2) = g w
  rw [(hEval w hw).2]

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
