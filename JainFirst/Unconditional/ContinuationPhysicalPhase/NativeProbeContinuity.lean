module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes
public import JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceActualGaugePhysicalValue
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators

/-!
# Native physical probes under the same source gauges

The original source gauge makes every physical full-value reading
continuous at a moving closed-strip point. Native-map continuity on the
given common source ball then makes its exact coordinate in a fixed
reference chart continuous. These are consequences of the supplied
native C0 contract and the actual whole-ball tube comparison; no
continuity of a newly selected frame or of retained feature data is
assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Q E H M : Type} [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Q → Bool → ℝ → Submodule ℝ E}
  (T : ∀ q : Q, SpatialStripTube I (M := M) δ (planes q))
  {a : Q} (G : ContinuousWeightedSourceGaugeFamily planes a)
  (hδ : 0 ≤ δ)

/-- The two original public value equations identify the actual physical
map with its full-value tube coordinate on the closed strip. -/
private theorem nativeProbe_stripMap_eq_tube
    {planes₀ : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes₀)
    {x : StripW1p δ planes₀ 4} (hx : x ∈ S.region)
    {z : Point} (hz : z ∈ closedStrip) :
    stripMap (S.map x) z = S.tube (z, S.fullBoundedValue x z) := by
  rw [S.stripMap_eq_tube hx hz, S.fullBoundedValue_apply]
  exact congrArg (fun w : ClosedStripDomain ↦ S.tube (z, S.value x w))
    (Subtype.ext (closedStripValuePoint_coe hz)).symm

/-- The literal full-value reading after the same original gauge is
continuous at every continuously moving closed-strip point. This does
not assume any parameter continuity of the individual tube readers. -/
theorem continuous_gauged_source_probe
    (z : Q → Point) (hz : Continuous z)
    (hclosed : ∀ q, z q ∈ closedStrip)
    (x : StripW1p δ (planes a) 4) :
    Continuous (fun q : G.neighborhood ↦
      (T q.val).fullBoundedValue ((G.gauge q).sourceEquiv δ hδ 4 x) (z q.val)) := by
  have hz' : Continuous (fun q : G.neighborhood ↦ z q.val) :=
    hz.comp continuous_subtype_val
  have hforward : Continuous (fun q : G.neighborhood ↦
      G.forwardField q (z q.val)) :=
    continuous_eval.comp (G.continuous_forward.prodMk hz')
  have hbase : Continuous (fun q : G.neighborhood ↦
      (T a).fullBoundedValue x (z q.val)) :=
    ((T a).fullBoundedValue x).continuous.comp hz'
  refine (hforward.clm_apply hbase).congr ?_
  intro q
  rw [G.forward_apply]
  exact (native_fullBoundedValue_sourceGauge (T a) (T q.val) (G.gauge q)
    hδ x (hclosed q.val)).symm

/-- The actual native C0 contract on the supplied common source ball,
combined with the same whole-ball physical comparison, gives continuous
reference coordinates for every one of its original source states.
The chart is fixed and its original full-radius source is preserved. -/
theorem continuousOn_aligned_source_probe_of_native
    {planes₀ : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes₀)
    (C : PartialDiffeomorph ((IP).prod 𝓘(ℝ, E)) ((IP).prod I)
      (Point × E) (Point × M) ∞)
    (hsource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hgraph : (C : Point × E → Point × M) =
      (fun x : Point × E ↦ (x.1, S.tube x)))
    (z₀ : Point) (hz₀ : z₀ ∈ openStrip)
    (z : Q → Point) (hz : Continuous z)
    (hclosed : ∀ q, z q ∈ closedStrip)
    (e : Q → E ≃ₗᵢ[ℝ] E)
    (hradius : ∀ q, (T q).radius = S.radius)
    (htube : ∀ q v, v ∈ ball (0 : E) (T q).radius →
      S.tube (z₀, e q v) = (T q).tube (z q, v))
    (N : Set G.neighborhood) (ρ : ℝ)
    (hregion : ∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall (0 : StripW1p δ (planes a) 4) ρ) (T q.val).region)
    (hnative : ContinuousOn
      (fun p : G.neighborhood × StripW1p δ (planes a) 4 ↦
        (T p.1.val).map ((G.gauge p.1).sourceEquiv δ hδ 4 p.2))
      (N ×ˢ closedBall (0 : StripW1p δ (planes a) 4) ρ))
    (x : StripW1p δ (planes a) 4)
    (hx : x ∈ closedBall (0 : StripW1p δ (planes a) 4) ρ) :
    ContinuousOn (fun q : G.neighborhood ↦
      e q.val ((T q.val).fullBoundedValue
        ((G.gauge q).sourceEquiv δ hδ 4 x) (z q.val))) N := by
  rw [continuousOn_iff_continuous_domRestrict]
  let ξ (q : G.neighborhood) : E :=
    (T q.val).fullBoundedValue ((G.gauge q).sourceEquiv δ hδ 4 x) (z q.val)
  let m (q : G.neighborhood) : C(Square, M) :=
    (T q.val).map ((G.gauge q).sourceEquiv δ hδ 4 x)
  have hm : Continuous (fun q : N ↦ m q.val) :=
    hnative.comp_continuous
      (continuous_subtype_val.prodMk continuous_const)
      (fun q ↦ ⟨q.property, hx⟩)
  have hz' : Continuous (fun q : N ↦ z q.val.val) :=
    hz.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hsquare : Continuous (fun q : N ↦
      (stripParameter (z q.val.val).1, chordParameter (z q.val.val).2)) :=
    (continuous_stripParameter.comp hz'.fst).prodMk
      (continuous_projIcc.comp hz'.snd)
  have hphysical : Continuous (fun q : N ↦ stripMap (m q.val) (z q.val.val)) :=
    continuous_eval.comp (hm.prodMk hsquare)
  have hball (q : N) : ξ q.val ∈ ball (0 : E) (T q.val.val).radius :=
    (T q.val.val).value_ball (hregion q.val q.property hx)
      (closedStripValuePoint (z q.val.val))
  have hsrc (q : N) : (z₀, e q.val.val (ξ q.val)) ∈ C.source := by
    rw [hsource]
    refine ⟨hz₀, ?_⟩
    simpa only [mem_ball, dist_zero_right, (e q.val.val).norm_map,
      hradius q.val.val] using hball q
  have hcoordinates (q : N) :
      C (z₀, e q.val.val (ξ q.val)) =
        (z₀, stripMap (m q.val) (z q.val.val)) := by
    rw [hgraph]
    change (z₀, S.tube (z₀, e q.val.val (ξ q.val))) =
      (z₀, stripMap (m q.val) (z q.val.val))
    apply congrArg (fun y : M ↦ (z₀, y))
    exact (htube q.val.val (ξ q.val) (hball q)).trans
      (nativeProbe_stripMap_eq_tube (T q.val.val)
        (hregion q.val q.property hx) (hclosed q.val.val)).symm
  have hinverse : Continuous (fun q : N ↦
      C.symm (z₀, stripMap (m q.val) (z q.val.val))) :=
    C.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      (continuous_const.prodMk hphysical)
      (fun q ↦ hcoordinates q ▸ C.map_source (hsrc q))
  refine (continuous_snd.comp hinverse).congr ?_
  intro q
  have hleft := C.left_inv (hsrc q)
  rw [hcoordinates q] at hleft
  exact congrArg Prod.snd hleft

/-- The same original native-map C0 contract forces norm-continuity of
the supplied actual alignment at its base parameter. Compact interior
probes lie inside the very same positive source ball. Their base values
are recovered by the identity of the original source gauge, and the
fixed physical inverse determines their aligned values.

Only the native C0 and region clauses are needed here. Consequently this
theorem applies to any original local native C1 contract by forgetting
its additional derivative conclusions; it does not strengthen that
contract or change the selected family. -/
theorem continuousAt_alignment_of_local_native
    {planes₀ : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes₀)
    (C : PartialDiffeomorph ((IP).prod 𝓘(ℝ, E)) ((IP).prod I)
      (Point × E) (Point × M) ∞)
    (hsource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hgraph : (C : Point × E → Point × M) =
      (fun x : Point × E ↦ (x.1, S.tube x)))
    (z₀ : Point) (hz₀ : z₀ ∈ openStrip)
    (z : Q → Point) (hz : Continuous z)
    (hclosed : ∀ q, z q ∈ closedStrip)
    (hzbase : z a ∈ openStrip)
    (e : Q → E ≃ₗᵢ[ℝ] E)
    (hradius : ∀ q, (T q).radius = S.radius)
    (htube : ∀ q v, v ∈ ball (0 : E) (T q).radius →
      S.tube (z₀, e q v) = (T q).tube (z q, v))
    (N : Set G.neighborhood) (hN : IsOpen N)
    (haN : (⟨a, G.base_mem⟩ : G.neighborhood) ∈ N)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hregion : ∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall (0 : StripW1p δ (planes a) 4) ρ) (T q.val).region)
    (hnative : ContinuousOn
      (fun p : G.neighborhood × StripW1p δ (planes a) 4 ↦
        (T p.1.val).map ((G.gauge p.1).sourceEquiv δ hδ 4 p.2))
      (N ×ˢ closedBall (0 : StripW1p δ (planes a) 4) ρ)) :
    ContinuousAt (fun q ↦ (e q).toContinuousLinearEquiv.toContinuousLinearMap) a := by
  let b := Module.finBasis ℝ E
  obtain ⟨ε, hε, x, hx, hvalue⟩ :=
    exists_small_interior_source_probes (T a) hzbase b hρ
  let v (j : Fin (Module.finrank ℝ E)) (q : G.neighborhood) : E :=
    (T q.val).fullBoundedValue ((G.gauge q).sourceEquiv δ hδ 4 (x j)) (z q.val)
  have hv (j : Fin (Module.finrank ℝ E)) :
      ContinuousAt (v j) (⟨a, G.base_mem⟩ : G.neighborhood) :=
    (continuous_gauged_source_probe T G hδ z hz hclosed (x j)).continuousAt
  have himage (j : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun q : G.neighborhood ↦ e q.val (v j q))
        (⟨a, G.base_mem⟩ : G.neighborhood) :=
    (continuousOn_aligned_source_probe_of_native T G hδ S C hsource hgraph
      z₀ hz₀ z hz hclosed e hradius htube N ρ hregion hnative (x j) (hx j)).continuousAt
      (hN.mem_nhds haN)
  have hbase (j : Fin (Module.finrank ℝ E)) :
      v j (⟨a, G.base_mem⟩ : G.neighborhood) = ε • b j := by
    change (T a).fullBoundedValue
      ((G.gauge ⟨a, G.base_mem⟩).sourceEquiv δ hδ 4 (x j)) (z a) = _
    rw [G.sourceEquiv_base δ hδ 4]
    exact hvalue j
  have hlocal := continuousAt_isometry_of_moving_basis_probes b
    (fun q : G.neighborhood ↦ e q.val) (⟨a, G.base_mem⟩ : G.neighborhood)
    v ε hε.ne' hv himage hbase
  have hwithin : ContinuousWithinAt
      (fun q ↦ (e q).toContinuousLinearEquiv.toContinuousLinearMap) G.neighborhood a :=
    (continuousWithinAt_iff_continuousAt_domRestrict _ G.base_mem).2 hlocal
  exact hwithin.continuousAt (G.isOpen_neighborhood.mem_nhds G.base_mem)

/-- The alignment is norm-continuous on the whole native C0
neighbourhood, using the same fixed source ball and the same original
gauge family. At each parameter the compact interior probes are pulled
back by that very source equivalence and then scaled into the supplied
ball. Thus the conclusion does not depend on being at the gauge's base
point and does not assume continuity of any retained feature family. -/
theorem continuousOn_alignment_of_native
    {planes₀ : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes₀)
    (C : PartialDiffeomorph ((IP).prod 𝓘(ℝ, E)) ((IP).prod I)
      (Point × E) (Point × M) ∞)
    (hsource : C.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hgraph : (C : Point × E → Point × M) =
      (fun x : Point × E ↦ (x.1, S.tube x)))
    (z₀ : Point) (hz₀ : z₀ ∈ openStrip)
    (z : Q → Point) (hz : Continuous z)
    (hclosed : ∀ q, z q ∈ closedStrip)
    (e : Q → E ≃ₗᵢ[ℝ] E)
    (hradius : ∀ q, (T q).radius = S.radius)
    (htube : ∀ q v, v ∈ ball (0 : E) (T q).radius →
      S.tube (z₀, e q v) = (T q).tube (z q, v))
    (N : Set G.neighborhood)
    (hinterior : ∀ q ∈ N, z q.val ∈ openStrip)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hregion : ∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall (0 : StripW1p δ (planes a) 4) ρ) (T q.val).region)
    (hnative : ContinuousOn
      (fun p : G.neighborhood × StripW1p δ (planes a) 4 ↦
        (T p.1.val).map ((G.gauge p.1).sourceEquiv δ hδ 4 p.2))
      (N ×ˢ closedBall (0 : StripW1p δ (planes a) 4) ρ)) :
    ContinuousOn (fun q : G.neighborhood ↦
      (e q.val).toContinuousLinearEquiv.toContinuousLinearMap) N := by
  let b := Module.finBasis ℝ E
  apply continuousOn_isometry_of_source_ball_probes b
    (fun q : G.neighborhood ↦ e q.val)
    (fun q x ↦ (T q.val).fullBoundedValue
      ((G.gauge q).sourceEquiv δ hδ 4 x) (z q.val)) N ρ
  · intro x
    exact (continuous_gauged_source_probe T G hδ z hz hclosed x).continuousOn
  · intro x hx
    exact continuousOn_aligned_source_probe_of_native T G hδ S C hsource hgraph
      z₀ hz₀ z hz hclosed e hradius htube N ρ hregion hnative x hx
  · intro q hq
    obtain ⟨ε, hε, x, hx, hvalue⟩ :=
      exists_small_transported_source_probes (T q.val)
        ((G.gauge q).sourceEquiv δ hδ 4) (hinterior q hq) b hρ
    exact ⟨ε, hε.ne', x, hx, hvalue⟩

end JainFirst.Unconditional.ContinuationPhysicalPhase
