module

public import JainFirst.Unconditional.DiscScaleFrames.LocalChart
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# Physical observations and their exact retained-tube pullbacks

An observation is first evaluated on the genuine inverse coordinate of a
physical map in the original tube.  Fibre injectivity makes this coordinate
unique, independently of any completed source state.  Its pullback through
the retained measured map is therefore exactly a continuous linear map on
the original completed source.  This file supplies that passage for the
physical position and scale observations constructed by the application.

There is no assumption here that two observations are independent, and no
claim of a restricted inverse or of a gauge for an approaching sequence.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer NativeInterface.V2 DiscNonlinear DiscNonlinear.TrineFace DiscScaleFrames

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Pos" => Ioi (0 : ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- A physical coordinate is a continuous field vanishing at the original
ends whose values lie in the unchanged tube and recover the physical map. -/
def IsPhysicalCoordinate (T : SpatialStripTube I (M := M) δ planes)
    (m : C(Square, M)) (v : C₀(ClosedStripDomain, E)) : Prop :=
  ∀ z : ClosedStripDomain,
    v z ∈ ball (0 : E) T.radius ∧ T.tube (z.val, v z) = stripMap m z.val

/-- This is a domain of physical maps, with no supplied Sobolev source
state. The zero-at-infinity inverse has the original full end data. -/
def physicalDomain (T : SpatialStripTube I (M := M) δ planes) : Set C(Square, M) :=
  {m | ∃ v : C₀(ClosedStripDomain, E), IsPhysicalCoordinate T m v}

/-- The unique physical inverse field. Its definition does not choose a
completed source state or a different tube. -/
def physicalCoordinate (T : SpatialStripTube I (M := M) δ planes)
    (m : physicalDomain T) : C₀(ClosedStripDomain, E) :=
  m.property.choose

theorem physicalCoordinate_spec (T : SpatialStripTube I (M := M) δ planes)
    (m : physicalDomain T) : IsPhysicalCoordinate T m.val (physicalCoordinate T m) :=
  m.property.choose_spec

/-- Original fibre injectivity, on the full retained radius, makes the
physical coordinate independent of its existence proof or presentation. -/
theorem physicalCoordinate_unique (T : SpatialStripTube I (M := M) δ planes)
    (m : physicalDomain T) (v : C₀(ClosedStripDomain, E))
    (hv : IsPhysicalCoordinate T m.val v) : physicalCoordinate T m = v := by
  apply ZeroAtInftyContinuousMap.ext
  intro z
  obtain ⟨hSmall, hRead⟩ := physicalCoordinate_spec T m z
  obtain ⟨hvSmall, hvRead⟩ := hv z
  exact T.tube_injective z.val hSmall hvSmall (hRead.trans hvRead.symm)

/-- A physical observation is evaluated on the actual inverse of the
physical map. It is not defined by choosing a completed source preimage. -/
def physicalPhase (T : SpatialStripTube I (M := M) δ planes)
    (observation : C₀(ClosedStripDomain, E) →L[ℝ] (ℝ × ℝ))
    (m : physicalDomain T) : ℝ × ℝ :=
  observation (physicalCoordinate T m)

/-- The original physical fibre inverse bound also controls the entire
continuous inverse field in the original uniform norm. -/
theorem physicalCoordinate_dist_le (T : SpatialStripTube I (M := M) δ planes)
    {L : ℝ} (hL : 0 ≤ L)
    (hInverse : ∀ (z : ClosedStripDomain) (v w : E),
      v ∈ ball (0 : E) T.radius → w ∈ ball (0 : E) T.radius →
      ‖v - w‖ ≤ L * dist (T.tube (z.val, v)) (T.tube (z.val, w)))
    (m n : physicalDomain T) :
    dist (physicalCoordinate T m) (physicalCoordinate T n) ≤ L * dist m.val n.val := by
  rw [_root_.dist_eq_norm_sub]
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hL dist_nonneg)).2
  intro z
  change ‖physicalCoordinate T m z - physicalCoordinate T n z‖ ≤ _
  obtain ⟨hm, hmRead⟩ := physicalCoordinate_spec T m z
  obtain ⟨hn, hnRead⟩ := physicalCoordinate_spec T n z
  have h := hInverse z (physicalCoordinate T m z) (physicalCoordinate T n z) hm hn
  rw [hmRead, hnRead] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (ContinuousMap.dist_apply_le_dist (f := m.val) (g := n.val)
      (stripParameter z.val.1, chordParameter z.val.2)) hL)

/-- Hence the physical phase is continuous on its actual map domain as
soon as the original physical inverse estimate is available. -/
theorem physicalPhase_continuous (T : SpatialStripTube I (M := M) δ planes)
    (observation : C₀(ClosedStripDomain, E) →L[ℝ] (ℝ × ℝ))
    {L : ℝ} (hL : 0 ≤ L)
    (hInverse : ∀ (z : ClosedStripDomain) (v w : E),
      v ∈ ball (0 : E) T.radius → w ∈ ball (0 : E) T.radius →
      ‖v - w‖ ≤ L * dist (T.tube (z.val, v)) (T.tube (z.val, w))) :
    Continuous (physicalPhase T observation) := by
  have hCoord : LipschitzWith ⟨L, hL⟩ (physicalCoordinate T) := by
    apply LipschitzWith.of_dist_le_mul
    intro m n
    exact physicalCoordinate_dist_le T hL hInverse m n
  exact observation.continuous.comp hCoord.continuous

section Measured

variable [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Square, M)}
  {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- Every state in the unchanged original region has its own literal
continuous value as a physical inverse coordinate, including both edges. -/
theorem measuredMap_isPhysicalCoordinate (b : X) (hb : b ∈ Q.region) :
    IsPhysicalCoordinate Q.native.tube (Q.map b) (Q.physicalValue b) := by
  have hbNative : Q.sourceEquiv.symm b ∈ Q.native.tube.region := by
    rw [Q.native.region_eq]
    exact hb
  intro z
  refine ⟨Q.native.tube.value_ball hbNative z, ?_⟩
  change Q.native.tube.tube (z.val,
      Q.native.tube.value (Q.sourceEquiv.symm b) z) =
    stripMap (Q.native.chart.map (Q.sourceEquiv.symm b)) z.val
  rw [← Q.native.map_eq]
  exact (Q.native.tube.stripMap_eq_tube hbNative z.property).symm

theorem measuredMap_mem_physicalDomain (b : X) (hb : b ∈ Q.region) :
    Q.map b ∈ physicalDomain Q.native.tube :=
  ⟨Q.physicalValue b, measuredMap_isPhysicalCoordinate Q b hb⟩

/-- Exact pullback on the original completed source, with its inherited
norm and original physical value reader. -/
def pullback (observation : C₀(ClosedStripDomain, E) →L[ℝ] (ℝ × ℝ)) :
    X →L[ℝ] (ℝ × ℝ) :=
  observation.comp Q.physicalValue

/-- The physical normalization and its bounded linear source formula
agree for every regional state, not just for smooth states or solutions. -/
theorem physicalPhase_map
    (observation : C₀(ClosedStripDomain, E) →L[ℝ] (ℝ × ℝ))
    (b : X) (hb : b ∈ Q.region) :
    physicalPhase Q.native.tube observation
        ⟨Q.map b, measuredMap_mem_physicalDomain Q b hb⟩ = pullback Q observation b := by
  unfold physicalPhase
  rw [physicalCoordinate_unique Q.native.tube _ (Q.physicalValue b)
    (measuredMap_isPhysicalCoordinate Q b hb)]
  rfl

/-- This is the closed kernel retained by all later inverse and
correction statements. No rank or complement is presumed. -/
theorem pullback_isClosed_ker
    (observation : C₀(ClosedStripDomain, E) →L[ℝ] (ℝ × ℝ)) :
    IsClosed ((pullback Q observation).ker : Set X) :=
  (pullback Q observation).isClosed_ker

theorem mem_pullback_ker_iff_physicalPhase_zero
    (observation : C₀(ClosedStripDomain, E) →L[ℝ] (ℝ × ℝ))
    (b : X) (hb : b ∈ Q.region) :
    b ∈ (pullback Q observation).ker ↔
      physicalPhase Q.native.tube observation
        ⟨Q.map b, measuredMap_mem_physicalDomain Q b hb⟩ = 0 := by
  rw [physicalPhase_map Q observation b hb]
  rfl

end Measured

section Family

variable [CompleteSpace E] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : Pos → C(Square, M)}
  {side : Bool} {node : ℝ}
  (Q : ∀ a : Pos, ConformalRetainedDiscSection A x lower upper
    (centre a) δ side node a.val)
  (a₀ : Pos) (D : DiscScaleFrameFamily Q a₀)

/-- Positive-scale continuity uses the already retained original source
identifications. The same physical observation is retained throughout. -/
theorem continuous_pullback_source
    (observation : C₀(ClosedStripDomain, E) →L[ℝ] (ℝ × ℝ)) :
    Continuous (fun a : D.gauge.neighborhood ↦
      (pullback (Q a.val) observation).comp (D.source a).toContinuousLinearMap) := by
  have h := (continuous_const : Continuous (fun _ : D.gauge.neighborhood ↦ observation)).clm_comp
    D.physicalValue_continuous
  exact h.congr fun a ↦ (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- The same argument allows the actual physical tests themselves to
vary continuously in dual norm, without replacing the retained frames. -/
theorem continuous_varying_pullback_source
    (observation : Pos → C₀(ClosedStripDomain, E) →L[ℝ] (ℝ × ℝ))
    (hObservation : Continuous observation) :
    Continuous (fun a : D.gauge.neighborhood ↦
      (pullback (Q a.val) (observation a.val)).comp (D.source a).toContinuousLinearMap) := by
  have h := (hObservation.comp continuous_subtype_val).clm_comp D.physicalValue_continuous
  exact h.congr fun a ↦ (ContinuousLinearMap.comp_assoc _ _ _).symm

end Family

end JainFirst.Unconditional.DiscPhysicalNormalization
