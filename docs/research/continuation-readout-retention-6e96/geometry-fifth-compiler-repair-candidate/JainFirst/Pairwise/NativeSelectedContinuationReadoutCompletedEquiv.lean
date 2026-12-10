module

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange
public import JainFirst.Analysis.RegionalReadoutJets
public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Native.BlockF2FibreFieldTransport

/-!
# Completed equivalences from the same retained continuation readouts

UNCOMPILED SOURCE CANDIDATE. Outside production, contribution manifests,
and compiler acceptance.

The analytic bounds come from the original compact feature range, actual
state margin, and physical first jet. The concrete final application obtains
that physical jet from the same native solution's original end jets. Actual
frame and trace identities then produce bounded StripFibreMaps in both
directions and continuous linear equivalences of the completed weighted
source and L4 target, retaining both product-rule derivative slots.

The two charts represent the same whole physical map, family and boundary
branes. This is not a regional preglue/component comparison. No completed
derivative conjugacy or uniform bound over necks is claimed here.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis (HilbertParameters)
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreFieldTransport_ae)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict openStrip : Measure Point)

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

local instance completedReadoutFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance completedReadoutFibreComplete : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

local instance completedReadoutJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

local instance completedReadoutJetYProper : ProperSpace (Y × (Point →L[ℝ] Y)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Y) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Y × (Point →L[ℝ] Y))

variable
  {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    lower upper lowerBrane upperBrane input output}
  {C' : RetainedNativeChart (Z := Y × (Point →L[ℝ] Y)) family δ
    lower upper lowerBrane upperBrane input output}
  {x : StripW1p δ C.planes 4} {y : StripW1p δ C'.planes 4}

/-- Derive all three analytic fields of the actual finite frame expression.
There are no assumed coordinate, frame, inverse-frame, or frame-jet bounds. -/
theorem retainedReadoutFrameChange_memLp
    (g : RetainedReadoutAt incl C x) (g' : RetainedReadoutAt incl C' y) :
    ContDiffOn ℝ ∞
        (chartReadoutFrameChange g.toChartReadoutGeometry g'.toChartReadoutGeometry x y)
        Floer.closedStrip ∧
      MemLp (chartReadoutFrameChange g.toChartReadoutGeometry g'.toChartReadoutGeometry x y)
        ∞ μStrip ∧
      MemLp (stripFibreJetField
        (chartReadoutFrameChange g.toChartReadoutGeometry g'.toChartReadoutGeometry x y))
        ∞ μStrip := by
  obtain ⟨K, hK, hInj, hRange⟩ := g.exists_compact_domain
  obtain ⟨K', hK', hInj', hRange'⟩ := g'.exists_compact_domain
  obtain ⟨Cχ, _, hχBound⟩ := g.toChartReadoutGeometry.feature_firstJet_bound
  obtain ⟨Cχ', _, hχBound'⟩ := g'.toChartReadoutGeometry.feature_firstJet_bound
  obtain ⟨B, _, hMapBound⟩ := g.readout_firstJet_bound
  obtain ⟨B', _, hMapBound'⟩ := g'.readout_firstJet_bound
  exact JainFirst.Analysis.RegionalReadoutJets.readout_frameChange_memLp
    g.readout g'.readout g.readout_smooth g'.readout_smooth
    (stripMap g.feature) (stripMap g'.feature)
    (C.tube.fullBoundedValue x) (C'.tube.fullBoundedValue y)
    g.toChartReadoutGeometry.feature_smooth g'.toChartReadoutGeometry.feature_smooth
    g.coordinate_smooth g'.coordinate_smooth
    hK hK' hInj hInj' hRange hRange' Cχ Cχ' B B'
    hχBound hχBound' hMapBound hMapBound'

/-- A concrete smooth bounded fibre map between the two original trace
assignments. The same-map hypothesis is used in the actual trace readback. -/
def retainedReadoutFibreMap
    (g : RetainedReadoutAt incl C x) (g' : RetainedReadoutAt incl C' y)
    (hMap : C.tube.map x = C'.tube.map y) : StripFibreMap C.planes C'.planes where
  toFun := chartReadoutFrameChange g.toChartReadoutGeometry g'.toChartReadoutGeometry x y
  smooth := (retainedReadoutFrameChange_memLp g g').1
  valueBound := (retainedReadoutFrameChange_memLp g g').2.1
  jetBound := (retainedReadoutFrameChange_memLp g g').2.2
  mapsPlanes := fun s ↦ ⟨
    fun _ ha ↦ (chartReadoutFrameChange_mem_lower_plane
      g.toChartReadoutGeometry g'.toChartReadoutGeometry x y g.core g'.core hMap s _).2 ha,
    fun _ ha ↦ (chartReadoutFrameChange_mem_upper_plane
      g.toChartReadoutGeometry g'.toChartReadoutGeometry x y g.core g'.core hMap s _).2 ha⟩

/-- The reverse concrete fibre map is a pointwise inverse on the closed
strip. Its own value and jet bounds are derived by interchanging readouts. -/
theorem retainedReadoutFibreMap_leftInverse
    (g : RetainedReadoutAt incl C x) (g' : RetainedReadoutAt incl C' y)
    (hMap : C.tube.map x = C'.tube.map y)
    {z : Point} (hz : z ∈ Floer.closedStrip) (a : E) :
    (retainedReadoutFibreMap g' g hMap.symm).toFun z
      ((retainedReadoutFibreMap g g' hMap).toFun z a) = a :=
  chartReadoutFrameChange_leftInverse
    g.toChartReadoutGeometry g'.toChartReadoutGeometry x y
    (C.tube.core_subset_region g.core) (C'.tube.core_subset_region g'.core) hMap hz a

/-- The genuine closed-strip inverse identity supplies the exact almost
everywhere identity required by the existing completion theorem. -/
theorem retainedReadoutFibreMap_leftInverse_ae
    (g : RetainedReadoutAt incl C x) (g' : RetainedReadoutAt incl C' y)
    (hMap : C.tube.map x = C'.tube.map y) :
    ∀ᵐ z ∂μStrip, ∀ a : E,
      (retainedReadoutFibreMap g' g hMap.symm).toFun z
        ((retainedReadoutFibreMap g g' hMap).toFun z a) = a := by
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  exact retainedReadoutFibreMap_leftInverse g g' hMap (Ioo_subset_Icc_self hz)

/-- The original L4 target equivalence, with the actual reverse readout as
inverse. No Fredholm or surjectivity statement is used to construct it. -/
def retainedReadoutTargetEquiv
    (g : RetainedReadoutAt incl C x) (g' : RetainedReadoutAt incl C' y)
    (hMap : C.tube.map x = C'.tube.map y) :
    StripLp (E := E) 4 ≃L[ℝ] StripLp (E := E) 4 :=
  (retainedReadoutFibreMap g g' hMap).targetEquiv
    (retainedReadoutFibreMap g' g hMap.symm)
    (retainedReadoutFibreMap_leftInverse_ae g g' hMap)
    (retainedReadoutFibreMap_leftInverse_ae g' g hMap.symm) 4

/-- The literal weighted W1,4 source equivalence. The same original δ is
used on both sides; both original moving trace planes are preserved. -/
def retainedReadoutSourceEquiv
    (g : RetainedReadoutAt incl C x) (g' : RetainedReadoutAt incl C' y)
    (hMap : C.tube.map x = C'.tube.map y) (hδ : 0 ≤ δ) :
    StripW1p δ C.planes 4 ≃L[ℝ] StripW1p δ C'.planes 4 :=
  (retainedReadoutFibreMap g g' hMap).sourceEquiv
    (retainedReadoutFibreMap g' g hMap.symm)
    (retainedReadoutFibreMap_leftInverse_ae g g' hMap)
    (retainedReadoutFibreMap_leftInverse_ae g' g hMap.symm) δ hδ 4

/-- The completed source action retains the exact value slot and both
ordinary product-rule derivative slots of the original raw weighted jet. -/
theorem retainedReadoutSourceEquiv_ae
    (g : RetainedReadoutAt incl C x) (g' : RetainedReadoutAt incl C' y)
    (hMap : C.tube.map x = C'.tube.map y) (hδ : 0 ≤ δ)
    (v : StripW1p δ C.planes 4) :
    (retainedReadoutSourceEquiv g g' hMap hδ v).val =ᵐ[μStrip] fun z ↦
      stripFibreJetField
        (chartReadoutFrameChange g.toChartReadoutGeometry g'.toChartReadoutGeometry x y)
        z (v.val z) := by
  let F := retainedReadoutFibreMap g g' hMap
  exact stripFibreFieldTransport_ae F.toFun F.smooth F.jetBound
    δ C.planes C'.planes F.mapsPlanes 4 v

/-- On the actual target, the completed map is multiplication by the
composition of the original geometric frames at the same represented map. -/
theorem retainedReadoutTargetEquiv_ae_frames
    (g : RetainedReadoutAt incl C x) (g' : RetainedReadoutAt incl C' y)
    (hMap : C.tube.map x = C'.tube.map y) (f : StripLp (E := E) 4) :
    retainedReadoutTargetEquiv g g' hMap f =ᵐ[μStrip] fun z ↦
      C'.tube.frame y z ((C.tube.frame x z).symm (f z)) := by
  let F := retainedReadoutFibreMap g g' hMap
  filter_upwards [F.targetMap_ae 4 f,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hf hz
  change F.targetMap 4 f z = _
  rw [hf]
  change chartReadoutFrameChange g.toChartReadoutGeometry g'.toChartReadoutGeometry x y z
    (f z) = _
  exact DFunLike.congr_fun
    (chartReadoutFrameChange_eq_frames g.toChartReadoutGeometry g'.toChartReadoutGeometry x y
      (C.tube.core_subset_region g.core) (C'.tube.core_subset_region g'.core)
      hMap (Ioo_subset_Icc_self hz)) (f z)

/-- Concrete component application: the same native solution's original
end jets produce all physical bounds. Both bounded fibre maps and both
completed equivalences are constructed at the original states and weight.
This compares two charts of one whole component, not a regional preglue. -/
theorem exists_readout_completedEquivalences_atNativeSolution
    (g : ChartReadoutGeometry incl C) (g' : ChartReadoutGeometry incl C')
    (hx : x ∈ C.tube.core) (hy : y ∈ C'.tube.core)
    {a : HilbertParameters}
    (v : ContinuationStrip (family.data a) lower upper input output)
    (hMap : C.tube.map x = v.map) (hMap' : C'.tube.map y = v.map)
    (hEnd : ContinuationStripFullEndJets v δ) (hδ : 0 ≤ δ) :
    ∃ (forward : StripFibreMap C.planes C'.planes)
      (reverse : StripFibreMap C'.planes C.planes)
      (e : StripW1p δ C.planes 4 ≃L[ℝ] StripW1p δ C'.planes 4)
      (t : StripLp (E := E) 4 ≃L[ℝ] StripLp (E := E) 4),
      forward.toFun = chartReadoutFrameChange g g' x y ∧
      reverse.toFun = chartReadoutFrameChange g' g y x ∧
      e.toContinuousLinearMap = forward.sourceMap δ 4 ∧
      e.symm.toContinuousLinearMap = reverse.sourceMap δ 4 ∧
      t.toContinuousLinearMap = forward.targetMap 4 ∧
      t.symm.toContinuousLinearMap = reverse.targetMap 4 := by
  let gx := g.atNativeSolution hx v hMap hEnd
  let gy := g'.atNativeSolution hy v hMap' hEnd
  have hSame : C.tube.map x = C'.tube.map y := hMap.trans hMap'.symm
  exact ⟨retainedReadoutFibreMap gx gy hSame,
    retainedReadoutFibreMap gy gx hSame.symm,
    retainedReadoutSourceEquiv gx gy hSame hδ,
    retainedReadoutTargetEquiv gx gy hSame,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
