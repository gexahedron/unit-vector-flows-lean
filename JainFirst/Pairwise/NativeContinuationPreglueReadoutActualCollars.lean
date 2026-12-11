module

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame
public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces
import all JainFirst.Floer.StripDomain

/-!
# The literal continuation-breaking collars supply the comparison identities

UNCOMPILED SOURCE CANDIDATE. Independent source review and compiler
acceptance are pending. Outside production and contribution manifests.

Each retained negative/positive frame family already has the original
preglue-at-length certificate. Its central identity gives the same
untranslated continuation component, so the readout comparison's point
equality is derived here on the literal production region. Only the
ordinary component is translated, with the production sign and far-region
hypothesis. No global preglue equation, new parameter, or translation
isometry is assumed.

The strict central region also gives equality of the full source germs
in the open strip and of their ambient derivatives. The original
off-splice field proves zero residual there. These facts do not by
themselves assert the full fibre-variation covariance or control the
nonzero residual correction on the splice window.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O Kfamily : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {a : JainFirst.Analysis.HilbertParameters} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}

local instance actualCollarFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance actualCollarJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance actualCollarJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

private theorem actualCollar_boundary_mem_closedStrip (s : ℝ) (side : Bool) :
    (s, if side then (1 : ℝ) else 0) ∈ JainFirst.Floer.closedStrip := by
  cases side <;> norm_num [JainFirst.Floer.closedStrip]

section Negative

variable {input : C(ChordInterval, M)} {middle outer : HamiltonianChord P L₀ L₁}
  {coordinates : ChordFlowCoordinates P L₀ L₁ middle.val V}
  {w : ContinuationStrip (family.data a) lower upper input middle.val}
  {u : Strip P middle outer}
  {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    lower upper lowerBrane upperBrane input middle.val}
  {x : StripW1p δ C.planes 4}
  (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)

omit [FiniteDimensional ℝ Amb] in
private theorem negative_componentPoint_from_central
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) (hCentral : -(R / 2) + 1 ≤ z.1) :
    stripMap (C.tube.map x) z =
      stripMap (negativeBreakingPreglue coordinates w u R) z := by
  rw [hMap]
  exact ((T.preglue_at.at_length R hR).central z hz hCentral).symm

omit [FiniteDimensional ℝ Amb] in
/-- The original framed centre equals the same represented continuation
component on the literal negative central region. The component is not shifted. -/
theorem negative_framedCentre_eq_component_on_central
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) (hCentral : -(R / 2) + 1 ≤ z.1) :
    stripMap ((T.frames R hR).tube.map 0) z = stripMap (C.tube.map x) z := by
  rw [(T.frames R hR).centre_map]
  exact (negative_componentPoint_from_central T hMap R hR hz hCentral).symm

omit [FiniteDimensional ℝ Amb] in
/-- The only translated map in the negative far region is the original
ordinary component, with exactly the production shift and region. -/
theorem negative_framedCentre_eq_ordinary_beyond
    (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) (hBeyond : z.1 ≤ -(R / 2) - 1) :
    stripMap ((T.frames R hR).tube.map 0) z = stripMap u.map (z + (R, 0)) := by
  rw [(T.frames R hR).centre_map]
  exact (T.preglue_at.at_length R hR).beyond z hz hBeyond

/-- Both uniformly bounded readout expressions are the actual opposite
frames on this retained negative central region; point equality is proved
from the original preglue certificate rather than supplied as a premise. -/
theorem negative_central_readout_eq_frames
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.region)
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) (hCentral : -(R / 2) + 1 ≤ z.1) :
    componentToPreglueReadout T.coefficients g (T.frames R hR) x 0 z =
        ((T.frames R hR).tube.frame 0 z : E ≃L[ℝ] E).toContinuousLinearMap.comp
          (C.tube.frame x z : E ≃L[ℝ] E).symm.toContinuousLinearMap ∧
      preglueToComponentReadout T.coefficients g (T.frames R hR) x 0 z =
        (C.tube.frame x z : E ≃L[ℝ] E).toContinuousLinearMap.comp
          ((T.frames R hR).tube.frame 0 z : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  have hPoint := negative_componentPoint_from_central T hMap R hR hz hCentral
  constructor
  · have hFrames := componentToPreglueReadout_eq_frames
      T.coefficients g (T.frames R hR) hx 0 hz (by simpa only [hPairZero, add_zero] using hPoint)
    rw [hFrames, hPairZero, add_zero]
  · have hFrames := preglueToComponentReadout_eq_frames
      T.coefficients g (T.frames R hR) hx 0 hz (by simpa only [hPairZero, add_zero] using hPoint)
    rw [hFrames, hPairZero, add_zero]

/-- The two actual fields are mutual inverses on the negative central
region, with the original chart/state and the literal retained preglue frame. -/
theorem negative_central_readout_inverse
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.region)
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) (hCentral : -(R / 2) + 1 ≤ z.1) (v : E) :
    preglueToComponentReadout T.coefficients g (T.frames R hR) x 0 z
      (componentToPreglueReadout T.coefficients g (T.frames R hR) x 0 z v) = v ∧
    componentToPreglueReadout T.coefficients g (T.frames R hR) x 0 z
      (preglueToComponentReadout T.coefficients g (T.frames R hR) x 0 z v) = v := by
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  have hPoint := negative_componentPoint_from_central T hMap R hR hz hCentral
  exact preglue_component_readout_inverse T.coefficients g (T.frames R hR) hx 0 hz
    (by simpa only [hPairZero, add_zero] using hPoint) v

/-- The same physical brane gives forward trace-plane preservation on
both boundary lines of the literal negative central region. -/
theorem negative_central_componentToPreglue_mem_plane
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    (s : ℝ) (hCentral : -(R / 2) + 1 ≤ s) (side : Bool) (v : E) :
    componentToPreglueReadout T.coefficients g (T.frames R hR) x 0
        (s, if side then 1 else 0) v ∈ (T.frames R hR).planes side s ↔
      v ∈ C.planes side s := by
  have hPoint := negative_componentPoint_from_central T hMap R hR
    (actualCollar_boundary_mem_closedStrip s side) hCentral
  cases side
  · exact componentToPreglueReadout_mem_lower_plane
      T.coefficients g (T.frames R hR) hx s hPoint v
  · exact componentToPreglueReadout_mem_upper_plane
      T.coefficients g (T.frames R hR) hx s hPoint v

/-- Reverse trace-plane preservation on the same negative central region. -/
theorem negative_central_preglueToComponent_mem_plane
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    (s : ℝ) (hCentral : -(R / 2) + 1 ≤ s) (side : Bool) (v : E) :
    preglueToComponentReadout T.coefficients g (T.frames R hR) x 0
        (s, if side then 1 else 0) v ∈ C.planes side s ↔
      v ∈ (T.frames R hR).planes side s := by
  have hPoint := negative_componentPoint_from_central T hMap R hR
    (actualCollar_boundary_mem_closedStrip s side) hCentral
  cases side
  · exact preglueToComponentReadout_mem_lower_plane
      T.coefficients g (T.frames R hR) hx s hPoint v
  · exact preglueToComponentReadout_mem_upper_plane
      T.coefficients g (T.frames R hR) hx s hPoint v

omit [FiniteDimensional ℝ Amb] in
/-- Strict membership in the actual central region gives a full source
germ equality in the open strip. This is local equality, not a global
identification of the preglue with its continuation component. -/
theorem negative_central_framedCentre_eventuallyEq_component
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ openStrip) (hCentral : -(R / 2) + 1 < z.1) :
    stripMap ((T.frames R hR).tube.map 0) =ᶠ[𝓝 z] stripMap (C.tube.map x) := by
  have hNear : ∀ᶠ q : Point in 𝓝 z, -(R / 2) + 1 < q.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hCentral
  have hStrip : ∀ᶠ q : Point in 𝓝 z, q ∈ openStrip :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
  filter_upwards [hNear, hStrip] with q hq hqStrip
  have hqClosed : q ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0 : ℝ) 1
    change q.2 ∈ Ioo (0 : ℝ) 1 at hqStrip
    exact Ioo_subset_Icc_self hqStrip
  exact negative_framedCentre_eq_component_on_central T hMap R hR hqClosed hq.le

omit [FiniteDimensional ℝ Amb] in
/-- Ambient first derivatives agree on the strict central region because
the actual physical source germs agree there. This is not the full
fibre-variation covariance identity of the two framed linearizations. -/
theorem negative_central_ambient_derivative_eq_component
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ openStrip) (hCentral : -(R / 2) + 1 < z.1) :
    fderiv ℝ (incl ∘ stripMap ((T.frames R hR).tube.map 0)) z =
      fderiv ℝ (incl ∘ stripMap (C.tube.map x)) z := by
  have hEq : (incl ∘ stripMap ((T.frames R hR).tube.map 0)) =ᶠ[𝓝 z]
      (incl ∘ stripMap (C.tube.map x)) :=
    (negative_central_framedCentre_eventuallyEq_component T hMap R hR hz hCentral).mono
      (fun q hq ↦ congrArg incl hq)
  exact hEq.fderiv_eq

omit [FiniteDimensional ℝ Amb] in
/-- Zero residual is derived only on the strict central region from the
original off-splice theorem. No equation is assumed for the global preglue. -/
theorem negative_central_framedCentre_residual_zero
    (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ openStrip) (hCentral : -(R / 2) + 1 < z.1) :
    continuationNativeResidual (family.data a) ((T.frames R hR).tube.map 0) z = 0 := by
  rw [(T.frames R hR).centre_map]
  apply (T.preglue_at.at_length R hR).off_splice z hz
  rw [abs_of_pos (by linarith)]
  linarith

end Negative

section Positive

variable {output : C(ChordInterval, M)} {middle outer : HamiltonianChord P L₀ L₁}
  {coordinates : ChordFlowCoordinates P L₀ L₁ middle.val V}
  {w : ContinuationStrip (family.data a) lower upper middle.val output}
  {u : Strip P outer middle}
  {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    lower upper lowerBrane upperBrane middle.val output}
  {x : StripW1p δ C.planes 4}
  (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)

omit [FiniteDimensional ℝ Amb] in
private theorem positive_componentPoint_from_central
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) (hCentral : z.1 ≤ R / 2 - 1) :
    stripMap (C.tube.map x) z =
      stripMap (positiveBreakingPreglue coordinates w u R) z := by
  rw [hMap]
  exact ((T.preglue_at.at_length R hR).central z hz hCentral).symm

omit [FiniteDimensional ℝ Amb] in
/-- The original framed centre equals the same represented continuation
component on the literal positive central region. The component is not shifted. -/
theorem positive_framedCentre_eq_component_on_central
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) (hCentral : z.1 ≤ R / 2 - 1) :
    stripMap ((T.frames R hR).tube.map 0) z = stripMap (C.tube.map x) z := by
  rw [(T.frames R hR).centre_map]
  exact (positive_componentPoint_from_central T hMap R hR hz hCentral).symm

omit [FiniteDimensional ℝ Amb] in
/-- The only translated map in the positive far region is the original
ordinary component, with exactly the production shift and region. -/
theorem positive_framedCentre_eq_ordinary_beyond
    (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) (hBeyond : R / 2 + 1 ≤ z.1) :
    stripMap ((T.frames R hR).tube.map 0) z = stripMap u.map (z - (R, 0)) := by
  rw [(T.frames R hR).centre_map]
  exact (T.preglue_at.at_length R hR).beyond z hz hBeyond

/-- Both uniformly bounded readout expressions are the actual opposite
frames on this retained positive central region; point equality is proved
from the original preglue certificate rather than supplied as a premise. -/
theorem positive_central_readout_eq_frames
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.region)
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) (hCentral : z.1 ≤ R / 2 - 1) :
    componentToPreglueReadout T.coefficients g (T.frames R hR) x 0 z =
        ((T.frames R hR).tube.frame 0 z : E ≃L[ℝ] E).toContinuousLinearMap.comp
          (C.tube.frame x z : E ≃L[ℝ] E).symm.toContinuousLinearMap ∧
      preglueToComponentReadout T.coefficients g (T.frames R hR) x 0 z =
        (C.tube.frame x z : E ≃L[ℝ] E).toContinuousLinearMap.comp
          ((T.frames R hR).tube.frame 0 z : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  have hPoint := positive_componentPoint_from_central T hMap R hR hz hCentral
  constructor
  · have hFrames := componentToPreglueReadout_eq_frames
      T.coefficients g (T.frames R hR) hx 0 hz (by simpa only [hPairZero, add_zero] using hPoint)
    rw [hFrames, hPairZero, add_zero]
  · have hFrames := preglueToComponentReadout_eq_frames
      T.coefficients g (T.frames R hR) hx 0 hz (by simpa only [hPairZero, add_zero] using hPoint)
    rw [hFrames, hPairZero, add_zero]

/-- The two actual fields are mutual inverses on the positive central
region, with the original chart/state and the literal retained preglue frame. -/
theorem positive_central_readout_inverse
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.region)
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) (hCentral : z.1 ≤ R / 2 - 1) (v : E) :
    preglueToComponentReadout T.coefficients g (T.frames R hR) x 0 z
      (componentToPreglueReadout T.coefficients g (T.frames R hR) x 0 z v) = v ∧
    componentToPreglueReadout T.coefficients g (T.frames R hR) x 0 z
      (preglueToComponentReadout T.coefficients g (T.frames R hR) x 0 z v) = v := by
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  have hPoint := positive_componentPoint_from_central T hMap R hR hz hCentral
  exact preglue_component_readout_inverse T.coefficients g (T.frames R hR) hx 0 hz
    (by simpa only [hPairZero, add_zero] using hPoint) v

/-- The same physical brane gives forward trace-plane preservation on
both boundary lines of the literal positive central region. -/
theorem positive_central_componentToPreglue_mem_plane
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    (s : ℝ) (hCentral : s ≤ R / 2 - 1) (side : Bool) (v : E) :
    componentToPreglueReadout T.coefficients g (T.frames R hR) x 0
        (s, if side then 1 else 0) v ∈ (T.frames R hR).planes side s ↔
      v ∈ C.planes side s := by
  have hPoint := positive_componentPoint_from_central T hMap R hR
    (actualCollar_boundary_mem_closedStrip s side) hCentral
  cases side
  · exact componentToPreglueReadout_mem_lower_plane
      T.coefficients g (T.frames R hR) hx s hPoint v
  · exact componentToPreglueReadout_mem_upper_plane
      T.coefficients g (T.frames R hR) hx s hPoint v

/-- Reverse trace-plane preservation on the same positive central region. -/
theorem positive_central_preglueToComponent_mem_plane
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    (s : ℝ) (hCentral : s ≤ R / 2 - 1) (side : Bool) (v : E) :
    preglueToComponentReadout T.coefficients g (T.frames R hR) x 0
        (s, if side then 1 else 0) v ∈ C.planes side s ↔
      v ∈ (T.frames R hR).planes side s := by
  have hPoint := positive_componentPoint_from_central T hMap R hR
    (actualCollar_boundary_mem_closedStrip s side) hCentral
  cases side
  · exact preglueToComponentReadout_mem_lower_plane
      T.coefficients g (T.frames R hR) hx s hPoint v
  · exact preglueToComponentReadout_mem_upper_plane
      T.coefficients g (T.frames R hR) hx s hPoint v

omit [FiniteDimensional ℝ Amb] in
/-- Strict membership in the actual central region gives a full source
germ equality in the open strip. This is local equality, not a global
identification of the preglue with its continuation component. -/
theorem positive_central_framedCentre_eventuallyEq_component
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ openStrip) (hCentral : z.1 < R / 2 - 1) :
    stripMap ((T.frames R hR).tube.map 0) =ᶠ[𝓝 z] stripMap (C.tube.map x) := by
  have hNear : ∀ᶠ q : Point in 𝓝 z, q.1 < R / 2 - 1 :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds hCentral
  have hStrip : ∀ᶠ q : Point in 𝓝 z, q ∈ openStrip :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
  filter_upwards [hNear, hStrip] with q hq hqStrip
  have hqClosed : q ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0 : ℝ) 1
    change q.2 ∈ Ioo (0 : ℝ) 1 at hqStrip
    exact Ioo_subset_Icc_self hqStrip
  exact positive_framedCentre_eq_component_on_central T hMap R hR hqClosed hq.le

omit [FiniteDimensional ℝ Amb] in
/-- Ambient first derivatives agree on the strict central region because
the actual physical source germs agree there. This is not the full
fibre-variation covariance identity of the two framed linearizations. -/
theorem positive_central_ambient_derivative_eq_component
    (hMap : C.tube.map x = w.map) (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ openStrip) (hCentral : z.1 < R / 2 - 1) :
    fderiv ℝ (incl ∘ stripMap ((T.frames R hR).tube.map 0)) z =
      fderiv ℝ (incl ∘ stripMap (C.tube.map x)) z := by
  have hEq : (incl ∘ stripMap ((T.frames R hR).tube.map 0)) =ᶠ[𝓝 z]
      (incl ∘ stripMap (C.tube.map x)) :=
    (positive_central_framedCentre_eventuallyEq_component T hMap R hR hz hCentral).mono
      (fun q hq ↦ congrArg incl hq)
  exact hEq.fderiv_eq

omit [FiniteDimensional ℝ Amb] in
/-- Zero residual is derived only on the strict central region from the
original off-splice theorem. No equation is assumed for the global preglue. -/
theorem positive_central_framedCentre_residual_zero
    (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ openStrip) (hCentral : z.1 < R / 2 - 1) :
    continuationNativeResidual (family.data a) ((T.frames R hR).tube.map 0) z = 0 := by
  rw [(T.frames R hR).centre_map]
  apply (T.preglue_at.at_length R hR).off_splice z hz
  rw [abs_of_neg (by linarith)]
  linarith

end Positive

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
