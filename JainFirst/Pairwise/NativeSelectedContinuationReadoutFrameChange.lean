module

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# The retained readout expression is the same actual frame change

UNCOMPILED SOURCE CANDIDATE. Outside production, contribution manifests,
and compiler acceptance.

The original whole-ball readout identity suffices for the existing local
chain rule on the closed strip. The Gram reader therefore returns the
literal tube frame at an arbitrary original displacement. For two original
states representing the same map, the finite expression is the actual
composition of their frames, and the reversed expression is its inverse.
No frame norm, smaller radius, or replacement regularity chart is assumed.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E A X Y H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}

local instance readoutFrameFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance readoutFrameJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

local instance readoutFrameJetYProper : ProperSpace (Y × (Point →L[ℝ] Y)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Y) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Y × (Point →L[ℝ] Y))

variable
  {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    lower upper lowerBrane upperBrane input output}
  {C' : RetainedNativeChart (Z := Y × (Point →L[ℝ] Y)) family δ
    lower upper lowerBrane upperBrane input output}

omit [FiniteDimensional ℝ A] in
/-- Differentiate the actual whole-ball readout at the original displacement.
The existing chain rule is local in the fibre and applies at both traces. -/
theorem ChartReadoutGeometry.vertical_eq_tubeFrame
    (g : ChartReadoutGeometry incl C)
    {z : Point} (hz : z ∈ Floer.closedStrip)
    {v : E} (hv : v ∈ ball 0 C.tube.radius) (a : E) :
    fiberDerivative g.readout (stripMap g.feature z, v) a =
      mfderiv I 𝓘(ℝ, A) incl (C.tube.tube (z, v))
        ((C.tube.tube_frame z v hv).symm a) := by
  simpa only [vertical, fiberDerivative] using
    vertical_matches_frame g.readout C.tube incl incl.contMDiff
      (stripMap g.feature) g.readout_smooth g.readout_eq_tube hz hv a

/-- The same Gram left inverse reads the exact actual tube frame on every
physical tangent vector at the original displacement. -/
theorem ChartReadoutGeometry.leftInverse_eq_tubeFrame
    (g : ChartReadoutGeometry incl C)
    {z : Point} (hz : z ∈ Floer.closedStrip)
    {v : E} (hv : v ∈ ball 0 C.tube.radius)
    (a : TangentSpace I (C.tube.tube (z, v))) :
    cobordismFixedBoundary_smoothLeftInverse
      (fiberDerivative g.readout (stripMap g.feature z, v))
      (mfderiv I 𝓘(ℝ, A) incl (C.tube.tube (z, v)) a) =
        C.tube.tube_frame z v hv a := by
  have hInj : Injective (vertical g.readout (stripMap g.feature z, v)) := by
    change Injective (fiberDerivative g.readout (stripMap g.feature z, v))
    exact g.fibre_injective (stripParameter z.1, chordParameter z.2) v hv
  simpa only [vertical, fiberDerivative] using
    inverse_matches_frame g.readout C.tube incl incl.contMDiff
      (stripMap g.feature) g.readout_smooth g.readout_eq_tube hz hv hInj a

/-- The finite readout expression at the two original full bounded values. -/
def chartReadoutFrameChange
    (g : ChartReadoutGeometry incl C) (g' : ChartReadoutGeometry incl C')
    (x : StripW1p δ C.planes 4) (y : StripW1p δ C'.planes 4)
    (z : Point) : E →L[ℝ] E :=
  (cobordismFixedBoundary_smoothLeftInverse
    (fiberDerivative g'.readout (stripMap g'.feature z, C'.tube.fullBoundedValue y z))).comp
      (fiberDerivative g.readout (stripMap g.feature z, C.tube.fullBoundedValue x z))

/-- Exact geometric frame identification at the same represented map.
Neither state is replaced by its chart's centre. -/
theorem chartReadoutFrameChange_eq_frames
    (g : ChartReadoutGeometry incl C) (g' : ChartReadoutGeometry incl C')
    (x : StripW1p δ C.planes 4) (y : StripW1p δ C'.planes 4)
    (hx : x ∈ C.tube.region) (hy : y ∈ C'.tube.region)
    (hMap : C.tube.map x = C'.tube.map y)
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    chartReadoutFrameChange g g' x y z =
      (C'.tube.frame y z : E ≃L[ℝ] E).toContinuousLinearMap.comp
        (C.tube.frame x z : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
  let v := C.tube.value x ⟨z, hz⟩
  let w := C'.tube.value y ⟨z, hz⟩
  have hv : v ∈ ball (0 : E) C.tube.radius := C.tube.value_ball hx _
  have hw : w ∈ ball (0 : E) C'.tube.radius := C'.tube.value_ball hy _
  have hvRead : C.tube.fullBoundedValue x z = v := by
    rw [C.tube.fullBoundedValue_apply,
      show closedStripValuePoint z = ⟨z, hz⟩ from
        Subtype.ext (closedStripValuePoint_coe hz)]
  have hwRead : C'.tube.fullBoundedValue y z = w := by
    rw [C'.tube.fullBoundedValue_apply,
      show closedStripValuePoint z = ⟨z, hz⟩ from
        Subtype.ext (closedStripValuePoint_coe hz)]
  have hPoint : C.tube.tube (z, v) = C'.tube.tube (z, w) := by
    rw [← C.tube.stripMap_eq_tube hx hz, ← C'.tube.stripMap_eq_tube hy hz, hMap]
  apply ContinuousLinearMap.ext
  intro a
  change cobordismFixedBoundary_smoothLeftInverse
      (fiberDerivative g'.readout (stripMap g'.feature z, C'.tube.fullBoundedValue y z))
      (fiberDerivative g.readout (stripMap g.feature z, C.tube.fullBoundedValue x z) a) =
    C'.tube.frame y z ((C.tube.frame x z).symm a)
  rw [hvRead, hwRead, C.tube.frame_eq_tubeFrame hx hz,
    C'.tube.frame_eq_tubeFrame hy hz, g.vertical_eq_tubeFrame hz hv a]
  change cobordismFixedBoundary_smoothLeftInverse
      (fiberDerivative g'.readout (stripMap g'.feature z, w))
      (mfderiv I 𝓘(ℝ, A) incl (C.tube.tube (z, v))
        ((C.tube.tube_frame z v hv).symm a)) =
    C'.tube.tube_frame z w hw ((C.tube.tube_frame z v hv).symm a)
  rw [hPoint]
  exact g'.leftInverse_eq_tubeFrame hz hw _

/-- The reverse finite expression is the pointwise inverse of the actual
frame change, using the same two states in reverse order. -/
theorem chartReadoutFrameChange_leftInverse
    (g : ChartReadoutGeometry incl C) (g' : ChartReadoutGeometry incl C')
    (x : StripW1p δ C.planes 4) (y : StripW1p δ C'.planes 4)
    (hx : x ∈ C.tube.region) (hy : y ∈ C'.tube.region)
    (hMap : C.tube.map x = C'.tube.map y)
    {z : Point} (hz : z ∈ Floer.closedStrip) (a : E) :
    chartReadoutFrameChange g' g y x z (chartReadoutFrameChange g g' x y z a) = a := by
  rw [chartReadoutFrameChange_eq_frames g g' x y hx hy hMap hz,
    chartReadoutFrameChange_eq_frames g' g y x hy hx hMap.symm hz]
  change C.tube.frame x z
    ((C'.tube.frame y z).symm (C'.tube.frame y z ((C.tube.frame x z).symm a))) = a
  exact (congrArg (C.tube.frame x z) ((C'.tube.frame y z).symm_apply_apply
    ((C.tube.frame x z).symm a))).trans ((C.tube.frame x z).apply_symm_apply a)

/-- The finite expression preserves the original lower trace plane in both
directions because the two charts read the same physical boundary tangent. -/
theorem chartReadoutFrameChange_mem_lower_plane
    (g : ChartReadoutGeometry incl C) (g' : ChartReadoutGeometry incl C')
    (x : StripW1p δ C.planes 4) (y : StripW1p δ C'.planes 4)
    (hx : x ∈ C.tube.core) (hy : y ∈ C'.tube.core)
    (hMap : C.tube.map x = C'.tube.map y) (s : ℝ) (a : E) :
    chartReadoutFrameChange g g' x y (s, 0) a ∈ C'.planes false s ↔
      a ∈ C.planes false s := by
  have hz : (s, (0 : ℝ)) ∈ Floer.closedStrip := by
    change (0 : ℝ) ∈ Icc 0 1
    constructor <;> norm_num
  rw [chartReadoutFrameChange_eq_frames g g' x y
    (C.tube.core_subset_region hx) (C'.tube.core_subset_region hy) hMap hz]
  change C'.tube.frame y (s, 0) ((C.tube.frame x (s, 0)).symm a) ∈ C'.planes false s ↔
    a ∈ C.planes false s
  have hSource := C.lower_tangent x hx s ((C.tube.frame x (s, 0)).symm a)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hSource
  rw [hMap] at hSource
  exact (C'.lower_tangent y hy s ((C.tube.frame x (s, 0)).symm a)).trans hSource.symm

/-- The same identification preserves the original upper trace plane in
both directions, with its full retained boundary brane. -/
theorem chartReadoutFrameChange_mem_upper_plane
    (g : ChartReadoutGeometry incl C) (g' : ChartReadoutGeometry incl C')
    (x : StripW1p δ C.planes 4) (y : StripW1p δ C'.planes 4)
    (hx : x ∈ C.tube.core) (hy : y ∈ C'.tube.core)
    (hMap : C.tube.map x = C'.tube.map y) (s : ℝ) (a : E) :
    chartReadoutFrameChange g g' x y (s, 1) a ∈ C'.planes true s ↔
      a ∈ C.planes true s := by
  have hz : (s, (1 : ℝ)) ∈ Floer.closedStrip := by
    change (1 : ℝ) ∈ Icc 0 1
    constructor <;> norm_num
  rw [chartReadoutFrameChange_eq_frames g g' x y
    (C.tube.core_subset_region hx) (C'.tube.core_subset_region hy) hMap hz]
  change C'.tube.frame y (s, 1) ((C.tube.frame x (s, 1)).symm a) ∈ C'.planes true s ↔
    a ∈ C.planes true s
  have hSource := C.upper_tangent x hx s ((C.tube.frame x (s, 1)).symm a)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hSource
  rw [hMap] at hSource
  exact (C'.upper_tangent y hy s ((C.tube.frame x (s, 1)).symm a)).trans hSource.symm

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
