module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData
public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
public import JainFirst.Unconditional.ContinuationEndJets.ConsumerFit
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripDomain

/-!
# Draft: geometric readout retained on the actual regularity witness

UNCOMPILED SOURCE-ONLY DESIGN. Excluded from the production module tree,
contribution manifests, and compiler acceptance. No theorem here is claimed compiler-verified.

The geometry is indexed by the literal retained chart; its background is
the chart's own coefficient background. The state certificate is additionally
indexed by the literal original x. It does not select a chart, state, parameter,
weight, radius, frame, or inverse. Its physical-map derivative bound is derived
from the already available all-native-solution end-jet theorem at that same x.

The compact feature range replaces an unavailable arbitrary-feature-domain
inclusion. Both existing withGeometry constructors retain enough data to prove
injectivity on that compact range at every displacement in the original tube
ball. No frame or coordinate derivative bound is a field.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => JainFirst.Analysis.HilbertParameters

variable {E A X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}

local instance readoutGeometryFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance readoutGeometryJetProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

local notation "Jet" => (X × (Point →L[ℝ] X))
local notation "Chart" => RetainedNativeChart (Z := Jet) family δ lower upper
  lowerBrane upperBrane input output

/-- Only the literal readout geometry omitted from the reduced chart record.
The fibre injectivity statement concerns the compact feature range and the
entire original radius, so it is directly populated by the retained compact
tube in either existing withGeometry constructor. -/
structure ChartReadoutGeometry
    (incl : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (C : Chart) where
  feature : C(Square, X)
  readout : X × E → A
  readout_smooth : ContDiff ℝ ∞ readout
  background_jet : ∀ z ∈ Floer.closedStrip,
    C.coefficients.background z =
      (stripMap feature z, fderivWithin ℝ (stripMap feature) Floer.closedStrip z)
  fibre_injective : ∀ (q : Square) (v : E), v ∈ ball 0 C.tube.radius →
    Injective (fiberDerivative readout (feature q, v))
  readout_eq_tube : ∀ z ∈ Floer.closedStrip, ∀ v ∈ ball (0 : E) C.tube.radius,
    readout (stripMap feature z, v) = incl (C.tube.tube (z, v))

/-- The same geometry at one exact represented state. The only quantitative
field is the physical-map first-jet bound, which the constructor below derives
from end jets of the same represented native solution. -/
structure RetainedReadoutAt
    (incl : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (C : Chart)
    (x : StripW1p δ C.planes 4) extends ChartReadoutGeometry (X := X) incl C where
  core : x ∈ C.tube.core
  physical_firstJet_bound : ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
    ‖fderivWithin ℝ (incl ∘ stripMap (C.tube.map x)) Floer.closedStrip z‖ ≤ B

variable {incl : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}

omit [FiniteDimensional ℝ A] in
/-- The retained coefficient background already proves feature smoothness,
so it is deliberately not an extra certificate field. -/
theorem ChartReadoutGeometry.feature_smooth {C : Chart} (g : ChartReadoutGeometry (X := X) incl C) :
    ContDiffOn ℝ ∞ (stripMap g.feature) Floer.closedStrip := by
  let b : Point →ᵇ Jet :=
    JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.background
      (Z := Jet) (RetainedNativeChart.coefficients C)
  have hb : ContDiffOn ℝ ∞ (fun z : Point ↦ b z) Floer.closedStrip :=
    JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.background_smooth
      (Z := Jet) (RetainedNativeChart.coefficients C)
  have hbFst : ContDiffOn ℝ ∞ (fun z : Point ↦ (b z).1) Floer.closedStrip := hb.fst
  apply hbFst.congr
  intro z hz
  have hjet := g.background_jet z hz
  change b z =
    (stripMap g.feature z, fderivWithin ℝ (stripMap g.feature) Floer.closedStrip z) at hjet
  exact (congrArg Prod.fst hjet).symm

/-- At a nearby zero, the existing hAllEnd is applied to this native v, not
to C.centre. The map equality rewrites the bound onto the original C,x. -/
def ChartReadoutGeometry.atNativeSolution
    {C : Chart} {x : StripW1p δ C.planes 4}
    (g : ChartReadoutGeometry (X := X) incl C) (hx : x ∈ C.tube.core)
    {a : Λ} (v : ContinuationStrip (family.data a) lower upper input output)
    (hmap : C.tube.map x = v.map) (hEnd : ContinuationStripFullEndJets v δ) :
    RetainedReadoutAt
      (E := E) (A := A) (X := X) (H := H) (M := M) (I := I)
      (form := form) (D₀ := D₀) (Pminus := Pminus) (Pplus := Pplus) (O := O) (K := K)
      (family := family) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output)
      (incl := incl) (C := C) (x := x) where
  toChartReadoutGeometry := g
  core := hx
  physical_firstJet_bound := by
    simpa only [hmap] using
      global_firstJet_bound_of_continuationStripFullEndJets hEnd incl incl.contMDiff

omit [FiniteDimensional ℝ A] in
theorem RetainedReadoutAt.strictMargin
    {C : Chart} {x : StripW1p δ C.planes 4} (g : RetainedReadoutAt
      (E := E) (A := A) (X := X) (H := H) (M := M) (I := I)
      (form := form) (D₀ := D₀) (Pminus := Pminus) (Pplus := Pplus) (O := O) (K := K)
      (family := family) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output)
      (incl := incl) (C := C) (x := x)) :
    ‖C.tube.fullBoundedValue x‖ < C.tube.radius := by
  have hx := C.tube.core_subset_region g.core
  rw [C.tube.region_eq_fullBoundedValue_preimage] at hx
  exact mem_ball_zero_iff.1 hx

omit [FiniteDimensional ℝ A] in
theorem RetainedReadoutAt.coordinate_smooth
    {C : Chart} {x : StripW1p δ C.planes 4} (g : RetainedReadoutAt
      (E := E) (A := A) (X := X) (H := H) (M := M) (I := I)
      (form := form) (D₀ := D₀) (Pminus := Pminus) (Pplus := Pplus) (O := O) (K := K)
      (family := family) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output)
      (incl := incl) (C := C) (x := x)) :
    ContDiffOn ℝ ∞ (fun z ↦ C.tube.fullBoundedValue x z) Floer.closedStrip := by
  obtain ⟨ξ, hξ, hJet⟩ := C.tube.core_realized g.core
  exact hξ.congr fun _ hz ↦ C.tube.fullBoundedValue_smooth ξ x hξ hJet hz

omit [FiniteDimensional ℝ A] in
/-- The existing bounded coefficient background already bounds its true
feature derivative; no separate feature-derivative choice is required. -/
theorem ChartReadoutGeometry.feature_firstJet_bound {C : Chart} (g : ChartReadoutGeometry (X := X) incl C) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap g.feature) Floer.closedStrip z‖ ≤ B := by
  let b : Point →ᵇ Jet :=
    JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.background
      (Z := Jet) (RetainedNativeChart.coefficients C)
  refine ⟨‖b‖, norm_nonneg b, fun z hz ↦ ?_⟩
  have h : ‖(b z).2‖ ≤ ‖b‖ := (norm_snd_le (b z)).trans
    (BoundedContinuousFunction.norm_coe_le_norm b z)
  have hjet := g.background_jet z hz
  change b z =
    (stripMap g.feature z, fderivWithin ℝ (stripMap g.feature) Floer.closedStrip z) at hjet
  simpa only [hjet] using h

omit [FiniteDimensional ℝ A] in
/-- The strict state margin yields a compact injective domain without
shrinking C.tube.radius or using any unretained coefficient-domain inclusion. -/
theorem RetainedReadoutAt.exists_compact_domain
    {C : Chart} {x : StripW1p δ C.planes 4} (g : RetainedReadoutAt
      (E := E) (A := A) (X := X) (H := H) (M := M) (I := I)
      (form := form) (D₀ := D₀) (Pminus := Pminus) (Pplus := Pplus) (O := O) (K := K)
      (family := family) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output)
      (incl := incl) (C := C) (x := x)) :
    ∃ L : Set (X × E), IsCompact L ∧
      L ⊆ {p | Injective (fiberDerivative g.readout p)} ∧
      MapsTo (fun z : Point ↦ (stripMap g.feature z, C.tube.fullBoundedValue x z))
        Floer.closedStrip L := by
  let L := range g.feature ×ˢ closedBall (0 : E) ‖C.tube.fullBoundedValue x‖
  refine ⟨L, (isCompact_range g.feature.continuous).prod (isCompact_closedBall _ _), ?_, ?_⟩
  · rintro ⟨a, v⟩ ⟨⟨q, rfl⟩, hv⟩
    exact g.fibre_injective q v (closedBall_subset_ball g.strictMargin hv)
  · intro z _
    refine ⟨⟨(stripParameter z.1, chordParameter z.2), rfl⟩, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact BoundedContinuousFunction.norm_coe_le_norm (C.tube.fullBoundedValue x) z

omit [FiniteDimensional ℝ A] in
/-- Read the actual off-centre physical map, with the original full bounded
coordinate and the original tube. -/
theorem RetainedReadoutAt.readout_of_state
    {C : Chart} {x : StripW1p δ C.planes 4} (g : RetainedReadoutAt
      (E := E) (A := A) (X := X) (H := H) (M := M) (I := I)
      (form := form) (D₀ := D₀) (Pminus := Pminus) (Pplus := Pplus) (O := O) (K := K)
      (family := family) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output)
      (incl := incl) (C := C) (x := x)) :
    EqOn (fun z : Point ↦ g.readout (stripMap g.feature z, C.tube.fullBoundedValue x z))
      (incl ∘ stripMap (C.tube.map x)) Floer.closedStrip := by
  intro z hz
  have hr := C.tube.core_subset_region g.core
  have hValue : C.tube.fullBoundedValue x z = C.tube.value x ⟨z, hz⟩ := by
    rw [C.tube.fullBoundedValue_apply]
    exact congrArg (C.tube.value x) (Subtype.ext (closedStripValuePoint_coe hz))
  have hBall : C.tube.fullBoundedValue x z ∈ ball (0 : E) C.tube.radius := by
    rw [hValue]
    exact C.tube.value_ball hr ⟨z, hz⟩
  change g.readout (stripMap g.feature z, C.tube.fullBoundedValue x z) =
    incl (stripMap (C.tube.map x) z)
  rw [C.tube.stripMap_eq_tube hr hz, ← hValue]
  exact g.readout_eq_tube z hz _ hBall

omit [FiniteDimensional ℝ A] in
/-- The physical bound supplies exactly the readout-function derivative
bound required by RegionalReadoutJets, even at the closed-strip boundary. -/
theorem RetainedReadoutAt.readout_firstJet_bound
    {C : Chart} {x : StripW1p δ C.planes 4} (g : RetainedReadoutAt
      (E := E) (A := A) (X := X) (H := H) (M := M) (I := I)
      (form := form) (D₀ := D₀) (Pminus := Pminus) (Pplus := Pplus) (O := O) (K := K)
      (family := family) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output)
      (incl := incl) (C := C) (x := x)) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ
        (fun w ↦ g.readout (stripMap g.feature w, C.tube.fullBoundedValue x w))
        Floer.closedStrip z‖ ≤ B := by
  obtain ⟨B, hB, hBound⟩ := g.physical_firstJet_bound
  refine ⟨B, hB, fun z hz ↦ ?_⟩
  rw [fderivWithin_congr' g.readout_of_state hz]
  exact hBound z hz

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
