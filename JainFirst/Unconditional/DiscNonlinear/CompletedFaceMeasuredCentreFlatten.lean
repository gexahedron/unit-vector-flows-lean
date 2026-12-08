module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredCentreProfile
public import JainFirst.Unconditional.DiscResidual.Pointwise
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData

/-! The original measured centre equation, in exactly its native target
isometric coordinates. This is an actual offset; no equation at the
centre is asserted. Its compact support comes from the published cutoff. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue TrineFace DiscResidual

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

/-- The closure of the physical side insertion window inside the original strip. -/
def discCentreInsertionSupport (side : Bool) (node : ℝ) : Set Point :=
  Floer.closedStrip ∩ {z | ‖sideCoordinate side node z‖ ≤ 1/4}

theorem isCompact_discCentreInsertionSupport (side : Bool) (node : ℝ) :
    IsCompact (discCentreInsertionSupport side node) := by
  have hs : IsClosed (discCentreInsertionSupport side node) :=
    (isClosed_Icc.preimage continuous_snd).inter
      (isClosed_le (sideCoordinate_contDiff side node).continuous.norm continuous_const)
  have hB : IsCompact (Icc (node-1/4) (node+1/4) ×ˢ Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  refine hB.of_isClosed_subset hs (fun z hz ↦ ?_)
  have hlong : |z.1-node| ≤ 1/4 :=
    (abs_longitudinal_le_norm_sideCoordinate side node z).trans hz.2
  have hi := abs_le.mp hlong
  exact ⟨⟨by linarith [hi.1],by linarith [hi.2]⟩,hz.1⟩

theorem discCentreInsertionSupport_measure_ne_top (side : Bool) (node : ℝ) :
    ν (discCentreInsertionSupport side node) ≠ (⊤ : ℝ≥0∞) := by
  have hK := isCompact_discCentreInsertionSupport side node
  have hle : ν (discCentreInsertionSupport side node) ≤
      (volume : Measure Point) (discCentreInsertionSupport side node) :=
    (Measure.le_iff'.1 Measure.restrict_le_self) _
  exact (hle.trans_lt hK.measure_lt_top).ne

namespace ConformalRetainedDiscSection

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞ω) M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq,M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- In the fixed underlying strip measure, the true measured centre
offset is the physical residual in Q's original frame, multiplied by
the literal square-root conformal factor and the original end weight. -/
theorem equation_centre_flatten_isometry_ae :
    ((faceConformalLpIsometry side node Q.scale_pos (Q.equation 0) :
      StripLp (E := E) 4) : Point → E) =ᵐ[ν]
      fun z ↦ faceSqrtFactor side node ε z • (Real.exp (δ*|z.1|) •
        Q.frame 0 z (stripResidual A (Q.map 0) z)) := by
  let e := Q.native.chart.sectionMap 0
  let T := faceTargetLpEquiv (E := E) (faceSqrtFactor_continuous side node Q.scale_pos)
    (faceSqrtFactor_lower_pos Q.scale_pos)
    (fun z ↦ (faceSqrtFactor_bounds side node Q.scale_pos z).1)
    (fun z ↦ (faceSqrtFactor_bounds side node Q.scale_pos z).2)
  have hZero : Q.sourceEquiv.symm (0 : X) = 0 := map_zero _
  have hIso : faceConformalLpIsometry side node Q.scale_pos (Q.equation 0) = T e := by
    change faceConformalLpIsometry side node Q.scale_pos
      (faceMeasuredResidualEquiv side node Q.scale_pos
        (Q.native.chart.sectionMap (Q.sourceEquiv.symm (0 : X)))) = _
    rw [hZero]
    change faceConformalLpIsometry side node Q.scale_pos
      ((faceConformalLpIsometry side node Q.scale_pos).symm (T e)) = _
    exact (faceConformalLpIsometry side node Q.scale_pos).apply_symm_apply _
  have hT : (T e : Point → E) =ᵐ[ν] fun z ↦ faceSqrtFactor side node ε z • e z :=
    faceTargetLpEquiv_ae _ _ _ _ e
  obtain ⟨_,_,_,_,_,_,_,_,_,hPhys,_⟩ := Q.native.realized
  have he : (e : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) •
      Q.frame 0 z (stripResidual A (Q.map 0) z) := by
    change (e : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) •
      Q.native.chart.frame (Q.sourceEquiv.symm (0:X)) z
        (stripResidual A (Q.native.chart.map (Q.sourceEquiv.symm (0:X))) z)
    rw [hZero]
    exact (hPhys 0 Q.native.zero_core).2
  rw [hIso]
  filter_upwards [hT,he] with z hTz hez
  rw [hTz,hez]

/-- The flattened offset is supported on the exact original side insertion
region. The vanishing here is the true physical preglue support theorem. -/
theorem equation_centre_flatten_isometry_ae_indicator
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M]
    (hω : form.IsNondegenerate) (d : AttachedDisc x side)
    (hCentre : centre = compactifiedMap hω d node Q.scale_pos) :
    ((faceConformalLpIsometry side node Q.scale_pos (Q.equation 0) :
      StripLp (E := E) 4) : Point → E) =ᵐ[ν]
      (discCentreInsertionSupport side node).indicator
        (fun z ↦ faceSqrtFactor side node ε z • (Real.exp (δ*|z.1|) •
          Q.frame 0 z (stripResidual A (Q.map 0) z))) := by
  filter_upwards [Q.equation_centre_flatten_isometry_ae,Floer.openStrip_ae] with z hz hzOpen
  by_cases hIn : z ∈ discCentreInsertionSupport side node
  · rw [Set.indicator_of_mem hIn]
    exact hz
  · have hfar : 1/4 ≤ ‖sideCoordinate side node z‖ := by
      have hn : ¬ ‖sideCoordinate side node z‖ ≤ 1/4 :=
        fun h ↦ hIn ⟨Ioo_subset_Icc_self hzOpen,h⟩
      exact (lt_of_not_ge hn).le
    have hRes : stripResidual A (Q.map 0) z = 0 := by
      rw [Q.map_centre,hCentre]
      exact stripResidual_compactifiedMap_eq_zero hω d node Q.scale_pos hzOpen hfar
    rw [Set.indicator_of_notMem hIn,hz,hRes,map_zero,smul_zero,smul_zero]

end ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_centre_flatten_isometry_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalRetainedDiscSection.equation_centre_flatten_isometry_ae

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_centre_flatten_isometry_ae_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalRetainedDiscSection.equation_centre_flatten_isometry_ae_indicator

end JainFirst.Unconditional.DiscNonlinear
