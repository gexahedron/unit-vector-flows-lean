module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesPhysical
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
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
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

/-- The reference physical inverse is defined on a neighbourhood of
the original component, with the original full displacement radius. -/
theorem reference_centre_in_phaseDomain
    (m : C(Point, M))
    (hcentre : ∀ w ∈ tsupport K.cutoff, S.tube (w - (a₀, 0), 0) = m w) :
    m ∈ physicalPhaseDomain K C a₀ := by
  intro w hw
  have hw' : w - (a₀, 0) ∈ Floer.openStrip := by
    change (w - (a₀, 0)).2 ∈ Ioo (0 : ℝ) 1
    simpa only [Prod.snd_sub, sub_zero] using K.interior hw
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
        simpa only [Prod.snd_sub, sub_zero] using K.interior hw
      have hsrc : (w - (a₀, 0), (0 : E)) ∈ C.source := by
        rw [hsource]
        exact ⟨hw', mem_ball_self S.radius_pos⟩
      have hf : C (w - (a₀, 0), (0 : E)) = (w - (a₀, 0), m w) := by
        rw [hgraph]
        change (w - (a₀, 0), S.tube (w - (a₀, 0), 0)) = _
        rw [hcentre w hw]
      have hi := C.left_inv hsrc
      rw [hf] at hi
      rw [hi]
      simp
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
  refine physicalPhase_pullback_of_twisted_plateau K C a₀
    (LinearIsometryEquiv.refl ℝ E) e.symm hδ T a ?_ x hx
  intro w hw v hv
  have hw' : w - (a₀, 0) ∈ Floer.openStrip := by
    change (w - (a₀, 0)).2 ∈ Ioo (0 : ℝ) 1
    simpa only [Prod.snd_sub, sub_zero] using K.interior hw
  have hvS : v ∈ ball (0 : E) S.radius := by simpa only [hradius] using hv
  have hev : e.symm v ∈ ball (0 : E) T.radius := by
    simpa only [mem_ball, dist_zero_right, e.symm.norm_map] using hv
  refine ⟨?_, ?_⟩
  · change (w - (a₀, 0), v) ∈ C.source
    rw [hsource]
    exact ⟨hw', hvS⟩
  · rw [hgraph]
    change (w - (a₀, 0), S.tube (w - (a₀, 0), v)) =
      (w - (a₀, 0), T.tube (w - (a, 0), e.symm v))
    have ht := hplateau w hw (e.symm v) hev
    rw [e.apply_symm_apply] at ht
    exact congrArg (fun y : M ↦ (w - (a₀, 0), y)) ht

end JainFirst.Unconditional.ContinuationPhysicalPhase

