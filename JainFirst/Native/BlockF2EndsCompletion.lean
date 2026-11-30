module

public import JainFirst.Native.BlockF2Representative
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import all JainFirst.Native.BlockF2Trace
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all Mathlib.Basic.Real.Basic
import all Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Vanishing representatives for the actual completed block source

Every continuous representative constructed from the V2 core vanishes at infinity
on the closed strip. This follows from compact support of the actual core and
closedness of the space of continuous functions vanishing at infinity. The result
concerns completed tangent sections; it is separate from all-orders decay of
nonlinear native strips.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Topology BoundedContinuousFunction ZeroAtInfty

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

open NativeInterface.V2

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private def vanishingToBounded : C₀(ClosedStripPoints, CornerCoordinates) →ₗ[ℝ]
    (ClosedStripPoints →ᵇ CornerCoordinates) where
  toFun := ZeroAtInftyContinuousMap.toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Vanishing

variable (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)

local notation "W" => StripW1p δ planes 4

private theorem representative_range_vanishing
    (R : W →L[ℝ] (ClosedStripPoints →ᵇ CornerCoordinates))
    (hR : ∀ (ξ : ℝ × ℝ → CornerCoordinates) (v : W),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      (v.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
        =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      ∀ z : ClosedStripPoints, R v z = ξ z.val) (v : W) :
    R v ∈ vanishingToBounded.range := by
  let K := vanishingToBounded.range.comap R.toLinearMap
  have hK : IsClosed (K : Set W) :=
    ZeroAtInftyContinuousMap.isClosed_range_toBCF.preimage R.continuous
  let S := K.map (StripW1p δ planes 4).subtype
  have hι : Topology.IsClosedEmbedding (Subtype.val : W →
      Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates) 4
        (volume.restrict Floer.openStrip)) :=
    .subtypeVal (Submodule.isClosed_topologicalClosure _)
  have hS : IsClosed (S : Set (Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates)
      4 (volume.restrict Floer.openStrip))) := by
    change IsClosed ((Subtype.val : W → _) '' (K : Set W))
    exact hι.isClosedMap _ hK
  have hspan : Submodule.span ℝ (stripCore δ planes 4) ≤ S := by
    apply Submodule.span_le.mpr
    rintro w ⟨ξ, hξ, hsupp, hplanes, hreal⟩
    have hw : w ∈ W := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨ξ, hξ, hsupp, hplanes, hreal⟩)
    refine ⟨⟨w, hw⟩, ?_, rfl⟩
    have hsupp' : HasCompactSupport (fun z : ClosedStripPoints ↦ ξ z.val) :=
      hsupp.comp_isClosedEmbedding (Topology.IsClosedEmbedding.subtypeVal
        (isClosed_Icc.preimage continuous_snd))
    let f : C₀(ClosedStripPoints, CornerCoordinates) :=
      ⟨⟨(fun z ↦ ξ z.val), hξ.continuousOn.domRestrict⟩, hsupp'.is_zero_at_infty⟩
    refine ⟨f, ?_⟩
    apply BoundedContinuousFunction.ext
    intro z
    change ξ z.val = R ⟨w, hw⟩ z
    exact (hR ξ ⟨w, hw⟩ hξ hreal z).symm
  have hW : W ≤ S := Submodule.topologicalClosure_minimal _ hspan hS
  obtain ⟨w, hw, hwv⟩ := hW v.property
  have hwv' : w = v := Subtype.ext hwv
  subst w
  exact hw

/-- The actual V2 completed block source has injective continuous values vanishing
at infinity, with full smooth agreement and the genuine weak Sobolev value. -/
theorem exists_strip_vanishingRepresentative (hδ : 0 ≤ δ) :
    ∃ R : W →L[ℝ] C₀(ClosedStripPoints, CornerCoordinates),
      Injective R ∧
      (∀ (ξ : ℝ × ℝ → CornerCoordinates) (v : W),
        ContDiffOn ℝ ∞ ξ Floer.closedStrip →
        (v.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
          =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
        ∀ z : ClosedStripPoints, R v z = ξ z.val) ∧
      ∀ v : W, stripSobolevValue δ hδ planes 4 v =ᵐ[volume.restrict Floer.openStrip]
        (fun z ↦ R v (closedStripProjection z)) := by
  obtain ⟨B, hBinj, hB, hBae⟩ := exists_strip_continuousRepresentative δ hδ planes
  have hrange : ∀ v : W, ∃ f : C₀(ClosedStripPoints, CornerCoordinates), f.toBCF = B v :=
    representative_range_vanishing δ planes B hB
  choose r hr using hrange
  have hι := ZeroAtInftyContinuousMap.toBCF_injective ClosedStripPoints CornerCoordinates
  let R₀ : W →ₗ[ℝ] C₀(ClosedStripPoints, CornerCoordinates) :=
    { toFun := r
      map_add' a b := hι (by
        change (r (a + b)).toBCF = (r a).toBCF + (r b).toBCF
        rw [hr, hr, hr, map_add])
      map_smul' a b := hι (by
        change (r (a • b)).toBCF = a • (r b).toBCF
        rw [hr, hr, map_smul]) }
  have hnorm (v : W) : ‖R₀ v‖ = ‖B v‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, show (R₀ v).toBCF = B v from hr v]
  let R := R₀.mkContinuous ‖B‖ (fun v ↦ by rw [hnorm]; exact B.le_opNorm v)
  have hRB (v : W) (z : ClosedStripPoints) : R v z = B v z :=
    congrArg (fun f : ClosedStripPoints →ᵇ CornerCoordinates ↦ f z) (hr v)
  refine ⟨R, ?_, ?_, ?_⟩
  · intro v w hvw
    apply hBinj
    apply BoundedContinuousFunction.ext
    intro z
    rw [← hRB, ← hRB, hvw]
  · intro ξ v hξ hreal z
    exact (hRB v z).trans (hB ξ v hξ hreal z)
  · intro v
    exact (hBae v).trans (ae_of_all _ fun z ↦ (hRB v (closedStripProjection z)).symm)

end Vanishing

end JainFirst.Native.Slice.Block
