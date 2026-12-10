module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Native.SliceStationaryStrips
import Mathlib.Topology.Constructions.SumProd

/-!
# One compact image bound before all neck lengths

Every original frame uses the same compact feature set, fixed radius and
smooth ambient readout. Its entire compactified tube map therefore lies
in one compact ambient readout set. For the proper metric targets and
isometric inclusions of the paper, one closed target ball contains all
these maps and their preglues. The infinite ends are included by density.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

/-- A compact ambient set depending only on the originally fixed reader,
feature set and radius. -/
def fixedReadoutImage (A : FixedCoefficients incl F) : Set Amb :=
  A.readout '' (A.featureSet ×ˢ closedBall (0 : X) A.radius)

omit [IsManifold I ∞ M] [ProperSpace (F × (Point →L[ℝ] F))] in
theorem isCompact_fixedReadoutImage (A : FixedCoefficients incl F) :
    IsCompact (fixedReadoutImage A) :=
  (A.featureSet_compact.prod (isCompact_closedBall _ _)).image A.readout_smooth.continuous

/-- The complete compactified map lies in the same ambient readout set,
including the two infinite ends and all four corners. -/
theorem range_incl_tubeMap_subset_fixedReadoutImage (A : FixedCoefficients incl F)
    {centre : C(Square, M)}
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (b : StripW1p δ S.planes 4) (hb : b ∈ S.tube.region) :
    range (incl ∘ S.tube.map b) ⊆ fixedReadoutImage A := by
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  have hClosed : IsClosed {q : Square | incl (S.tube.map b q) ∈ fixedReadoutImage A} :=
    (isCompact_fixedReadoutImage A).isClosed.preimage
      (incl.contMDiff.continuous.comp (S.tube.map b).continuous)
  rintro _ ⟨q, rfl⟩
  refine he.induction_on q hClosed ?_
  rintro ⟨s, t⟩
  let z : Point := (s, (t : ℝ))
  have hz : z ∈ Floer.closedStrip := t.property
  have ht : chordParameter (t : ℝ) = t :=
    Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one t.property))
  have hv : S.tube.fullBoundedValue b z ∈ ball (0 : X) A.radius := by
    simpa only [S.tube.fullBoundedValue_apply, S.tube_radius] using
      S.tube.value_ball hb (closedStripValuePoint z)
  have hval : incl (stripMap (S.tube.map b) z) ∈ fixedReadoutImage A := by
    refine ⟨(stripMap S.features z, S.tube.fullBoundedValue b z),
      ⟨S.features_mem _, ball_subset_closedBall hv⟩, ?_⟩
    exact (S.readout_tube z hz _ hv).trans
      (congrArg incl (S.tube.stripMap_eq_tube_fullBoundedValue hb hz)).symm
  simpa only [Function.comp_def, e, z, Prod.map_apply, id_eq, stripMap, ht] using hval

/-- The preglue has the same compact ambient bound by the exact centre
readback, without requiring the preglue to solve the equation. -/
theorem range_incl_centre_subset_fixedReadoutImage (A : FixedCoefficients incl F)
    {centre : C(Square, M)}
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre) :
    range (incl ∘ centre) ⊆ fixedReadoutImage A := by
  simpa only [S.centre_map] using
    range_incl_tubeMap_subset_fixedReadoutImage A S 0 S.tube.zero_mem_region

/-- One compact target set contains every original regional physical map
and every original preglue. The properness and isometry hold for both
the finite sphere products and the cylindrical product targets of the paper. -/
theorem exists_uniform_framed_compact_image [ProperSpace M] [Nonempty M]
    (A : FixedCoefficients incl F) (hi : Isometry incl) :
    ∃ C : Set M, IsCompact C ∧ ∀ {centre : C(Square, M)}
      (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre),
      range centre ⊆ C ∧ ∀ (b : StripW1p δ S.planes 4), b ∈ S.tube.region →
        range (S.tube.map b) ⊆ C := by
  obtain ⟨L, hL⟩ := (isCompact_fixedReadoutImage A).exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : Amb → Amb) (fixedReadoutImage A))
  let p : M := Classical.choice (inferInstance : Nonempty M)
  let C := closedBall p (max L 0 + ‖incl p‖)
  have hBound : ∀ q : M, incl q ∈ fixedReadoutImage A → q ∈ C := by
    intro q hq
    have hqL : ‖incl q‖ ≤ L := by
      simpa only [id_eq] using hL (incl q) hq
    apply mem_closedBall.2
    calc
      dist q p = ‖incl q - incl p‖ := by rw [← hi.dist_eq, dist_eq_norm]
      _ ≤ ‖incl q‖ + ‖incl p‖ := norm_sub_le _ _
      _ ≤ max L 0 + ‖incl p‖ :=
        add_le_add (hqL.trans (le_max_left L 0)) le_rfl
  refine ⟨C, isCompact_closedBall _ _, ?_⟩
  intro centre S
  constructor
  · rintro _ ⟨q, rfl⟩
    exact hBound _ (range_incl_centre_subset_fixedReadoutImage A S (mem_range_self q))
  · intro b hb
    rintro _ ⟨q, rfl⟩
    exact hBound _ (range_incl_tubeMap_subset_fixedReadoutImage A S b hb (mem_range_self q))

end JainFirst.Unconditional.ContinuationEnergyConvergence
