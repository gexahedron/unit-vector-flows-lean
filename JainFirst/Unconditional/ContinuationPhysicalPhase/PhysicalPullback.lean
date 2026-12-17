module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical
public import JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice

/-!
# The fixed physical inverse and its literal whole-region phase

One augmented chart of the reference tube is used at every later neck.
A constant isometry between the actual model fibres yields the exact
linear pullback on every state in the original coordinate region.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes₀ planes : Bool → ℝ → Submodule ℝ E}
  (K : InteriorPhaseTest E)
  (S : SpatialStripTube I (M := M) δ planes₀)
  (C : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E))
    (ModelWithCorners.prod IP I) (Point × E) (Point × M) ∞)
  (hsource : C.source = Floer.openStrip ×ˢ ball (0 : E) S.radius)
  (hgraph : (C : Point × E → Point × M) = augmentedTube S)
  (a₀ : ℝ)

-- Keep the declared full-radius chart certificates in the four helper APIs.
include hsource hgraph

/-- The reference physical inverse is defined on a neighbourhood of
the original component, with the original full displacement radius. -/
theorem reference_centre_in_phaseDomain
    (m : C(Point, M))
    (hcentre : ∀ w ∈ tsupport K.cutoff, S.tube (w - (a₀, 0), 0) = m w) :
    m ∈ physicalPhaseDomain K C a₀ := by
  intro w hw
  have hw' : w - (a₀, 0) ∈ Floer.openStrip := by
    change (w - (a₀, 0)).2 ∈ Ioo (0 : ℝ) 1
    simpa only [Floer.openStrip, Set.mem_ofPred_eq, Prod.snd_sub, sub_zero]
      using K.interior hw
  have hsrc : (w - (a₀, 0), (0 : E)) ∈ C.source := by
    rw [hsource]
    exact ⟨hw', mem_ball_self S.radius_pos⟩
  have hf : C (w - (a₀, 0), (0 : E)) = (w - (a₀, 0), m w) := by
    rw [hgraph]
    change (w - (a₀, 0), S.tube (w - (a₀, 0), 0)) = _
    rw [hcentre w hw]
  exact hf ▸ C.map_source hsrc

/-- The same fixed physical phase vanishes at its original component. -/
theorem reference_physicalPhase_at_centre
    (m : C(Point, M))
    (hcentre : ∀ w ∈ tsupport K.cutoff, S.tube (w - (a₀, 0), 0) = m w) :
    physicalPhase K C a₀ (ContinuousLinearEquiv.refl ℝ E) m = 0 := by
  change (∫ w in tsupport K.cutoff, K.cutoff w * K.covector
    ((ContinuousLinearEquiv.refl ℝ E) (C.symm (w - (a₀, 0), m w)).2)
      ∂(volume.restrict Floer.openStrip)) = 0
  calc
    _ = ∫ _w in tsupport K.cutoff, (0 : ℝ) ∂(volume.restrict Floer.openStrip) := by
      apply setIntegral_congr_fun (isClosed_tsupport K.cutoff).measurableSet
      intro w hw
      have hw' : w - (a₀, 0) ∈ Floer.openStrip := by
        change (w - (a₀, 0)).2 ∈ Ioo (0 : ℝ) 1
        simpa only [Floer.openStrip, Set.mem_ofPred_eq, Prod.snd_sub, sub_zero]
          using K.interior hw
      have hsrc : (w - (a₀, 0), (0 : E)) ∈ C.source := by
        rw [hsource]
        exact ⟨hw', mem_ball_self S.radius_pos⟩
      have hf : C (w - (a₀, 0), (0 : E)) = (w - (a₀, 0), m w) := by
        rw [hgraph]
        change (w - (a₀, 0), S.tube (w - (a₀, 0), 0)) = _
        rw [hcentre w hw]
      have hi := C.left_inv hsrc
      rw [hf] at hi
      change K.cutoff w * K.covector
        ((ContinuousLinearEquiv.refl ℝ E) (C.symm (w - (a₀, 0), m w)).2) = 0
      have hi₂ : (C.symm (w - (a₀, 0), m w)).2 = (0 : E) :=
        congrArg (fun p : Point × E ↦ p.2) hi
      exact (congrArg (fun v : E ↦ K.cutoff w *
        K.covector ((ContinuousLinearEquiv.refl ℝ E) v)) hi₂).trans (by simp)
    _ = 0 := by simp

/-- The fixed physical phase is continuous on an open neighbourhood
of the original component in the actual compact-open map topology. -/
theorem reference_physicalPhase_continuous_near_centre
    (m : C(Point, M))
    (hcentre : ∀ w ∈ tsupport K.cutoff, S.tube (w - (a₀, 0), 0) = m w) :
    IsOpen (physicalPhaseDomain K C a₀) ∧ m ∈ physicalPhaseDomain K C a₀ ∧
      ContinuousOn (physicalPhase K C a₀ (ContinuousLinearEquiv.refl ℝ E))
        (physicalPhaseDomain K C a₀) :=
  ⟨isOpen_physicalPhaseDomain K C a₀,
    reference_centre_in_phaseDomain K S C hsource hgraph a₀ m hcentre,
    continuousOn_physicalPhase K C a₀ (ContinuousLinearEquiv.refl ℝ E)⟩

/-- Exact linear pullback through the fixed reference chart, for
every state of the current original tube region. -/
theorem physicalPhase_pullback_of_reference_tube
    (hδ : 0 ≤ δ) (T : SpatialStripTube I (M := M) δ planes) (a : ℝ)
    (e : E ≃ₗᵢ[ℝ] E) (hradius : T.radius = S.radius)
    (hplateau : ∀ w ∈ tsupport K.cutoff, ∀ v ∈ ball (0 : E) T.radius,
      S.tube (w - (a₀, 0), e v) = T.tube (w - (a, 0), v))
    (x : StripW1p δ planes 4) (hx : x ∈ T.region) :
    shiftedPhysicalMap a (T.map x) ∈ physicalPhaseDomain K C a₀ ∧
      physicalPhase K C a₀ (ContinuousLinearEquiv.refl ℝ E)
        (shiftedPhysicalMap a (T.map x)) =
        K.sourceFunctional hδ a e.toContinuousLinearEquiv x := by
  let m := shiftedPhysicalMap a (T.map x)
  let model (w : Point) := e (T.fullBoundedValue x (w - (a, 0)))
  have heval (w : Point) (hw : w ∈ tsupport K.cutoff) :
      (w - (a₀, 0), m w) ∈ C.target ∧
      (C.symm (w - (a₀, 0), m w)).2 = model w := by
    have hwOpen : w - (a₀, 0) ∈ Floer.openStrip := by
      change (w - (a₀, 0)).2 ∈ Ioo (0 : ℝ) 1
      simpa only [Floer.openStrip, Set.mem_ofPred_eq, Prod.snd_sub, sub_zero]
        using K.interior hw
    have hwClosed : w - (a, 0) ∈ Floer.closedStrip := by
      change (w - (a, 0)).2 ∈ Icc (0 : ℝ) 1
      rw [Prod.snd_sub, sub_zero]
      exact Ioo_subset_Icc_self (K.interior hw)
    have hball : T.fullBoundedValue x (w - (a, 0)) ∈ ball (0 : E) T.radius := by
      rw [T.fullBoundedValue_apply]
      exact T.value_ball hx _
    have hmodel : model w ∈ ball (0 : E) S.radius := by
      simpa only [model, mem_ball, dist_zero_right, e.norm_map, hradius] using hball
    have hsrc : (w - (a₀, 0), model w) ∈ C.source := by
      rw [hsource]
      exact ⟨hwOpen, hmodel⟩
    have hm : m w = T.tube (w - (a, 0), T.fullBoundedValue x (w - (a, 0))) :=
      T.stripMap_eq_tube_fullBoundedValue hx hwClosed
    have hpt : C (w - (a₀, 0), model w) = (w - (a₀, 0), m w) := by
      rw [hgraph]
      change (w - (a₀, 0), S.tube (w - (a₀, 0),
        e (T.fullBoundedValue x (w - (a, 0))))) = (w - (a₀, 0), m w)
      rw [hplateau w hw _ hball]
      exact congrArg (fun y : M ↦ (w - (a₀, 0), y)) hm.symm
    refine ⟨hpt ▸ C.map_source hsrc, ?_⟩
    have hinv : C.symm (w - (a₀, 0), m w) = (w - (a₀, 0), model w) :=
      (congrArg (fun y : Point × M ↦ C.symm y) hpt).symm.trans (C.left_inv hsrc)
    exact congrArg (fun z : Point × E ↦ z.2) hinv
  refine ⟨fun w hw ↦ (heval w hw).1, ?_⟩
  change physicalPhase K C a₀ (ContinuousLinearEquiv.refl ℝ E) m =
    K.ambientFunctional δ hδ a e.toContinuousLinearEquiv x.val
  rw [K.ambientFunctional_apply_tube hδ T x a e.toContinuousLinearEquiv]
  let g : Point → ℝ := fun w ↦ K.cutoff w * K.covector (model w)
  have hshift : (∫ z, K.cutoff (z + (a, 0)) *
      K.covector (e (T.fullBoundedValue x z)) ∂ν) = ∫ w, g w ∂ν := by
    have hmshift : MeasurableEmbedding (fun z : Point ↦ z + (a, 0)) :=
      (Homeomorph.addRight ((a, 0) : Point)).measurableEmbedding
    simpa only [g, model, add_sub_cancel_right] using
      (JainFirst.Native.StripAnalysis.measurePreserving_nativeStripShift a).integral_comp hmshift g
  change physicalPhase K C a₀ (ContinuousLinearEquiv.refl ℝ E) m =
    (∫ z, K.cutoff (z + (a, 0)) * K.covector (e (T.fullBoundedValue x z)) ∂ν)
  rw [hshift]
  have hoff (w : Point) (hw : w ∉ tsupport K.cutoff) : g w = 0 := by
    simp [g, image_eq_zero_of_notMem_tsupport hw]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero hoff)
  apply setIntegral_congr_fun (isClosed_tsupport K.cutoff).measurableSet
  intro w hw
  change K.cutoff w * K.covector (C.symm (w - (a₀, 0), m w)).2 = g w
  rw [(heval w hw).2]

end JainFirst.Unconditional.ContinuationPhysicalPhase

