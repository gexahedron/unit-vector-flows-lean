module

public import JainFirst.Native.BlockF2Trace
public import JainFirst.Native.BlockF2Morrey
import all JainFirst.Native.BlockF2Trace
import all JainFirst.Native.BlockF2Sobolev
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all Mathlib.Basic.Real.Basic
import all Mathlib.MeasureTheory.Function.LpSpace.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Continuous representatives of actual completed block sections

At the admissible exponent four, the literal V2 completion has a bounded linear
map to continuous values on the closed strip. It agrees with every smooth
represented section and with the genuine weak Sobolev value almost everywhere.
The value map is injective. No equation, regularity, chart, or Fredholm premise
is needed for these statements about the actual completed source.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology BoundedContinuousFunction

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

open NativeInterface.V2

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The literal closed strip, carrying its subspace topology. -/
abbrev ClosedStripPoints := {z : ℝ × ℝ // z ∈ Floer.closedStrip}

/-- Clamp only the transverse coordinate to the actual closed strip. -/
def closedStripProjection (z : ℝ × ℝ) : ClosedStripPoints :=
  ⟨(z.1, (Floer.chordParameter z.2 : ℝ)), (Floer.chordParameter z.2).property⟩

/-- Projection is the identity at every actual closed-strip point. -/
theorem closedStripProjection_eq {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    (closedStripProjection z).val = z :=
  Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))

section Representative

variable (δ : ℝ) (hδ : 0 ≤ δ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)

local notation "W" => StripW1p δ planes 4

private def representedValue : smoothRepresented δ planes →ₗ[ℝ]
    (ClosedStripPoints →ᵇ CornerCoordinates) where
  toFun a := by
    let C := Classical.choose (exists_strip_value_bound δ hδ)
    have hb := (Classical.choose_spec (exists_strip_value_bound δ hδ)).2
    exact BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ a.val.1 z.val)
      a.property.1.continuousOn.domRestrict (C * ‖a.val.2.val‖)
      (fun z ↦ hb a.val.1 a.val.2.val (a.property.1.of_le (by simp)) a.property.2 z.val z.property)
  map_add' a b := by ext z; rfl
  map_smul' a b := by ext z; rfl

private theorem representedValue_apply (a : smoothRepresented δ planes)
    (z : ClosedStripPoints) : representedValue δ hδ planes a z = a.val.1 z.val := by
  rfl

private theorem exists_norm_representedValue_le :
    ∃ C : ℝ, ∀ a : smoothRepresented δ planes,
      ‖representedValue δ hδ planes a‖ ≤ C * ‖representedInclusion δ planes a‖ := by
  obtain ⟨C, hC, hb⟩ := exists_strip_value_bound δ hδ
  refine ⟨C, fun a ↦ (BoundedContinuousFunction.norm_le
    (mul_nonneg hC (norm_nonneg _))).2 fun z ↦ ?_⟩
  rw [representedValue_apply]
  exact hb a.val.1 a.val.2.val (a.property.1.of_le (by simp)) a.property.2 z.val z.property

private def completedRepresentative : W →L[ℝ] (ClosedStripPoints →ᵇ CornerCoordinates) :=
  (representedValue δ hδ planes).extendOfNorm (E := smoothRepresented δ planes)
    (Eₗ := W) (representedInclusion δ planes)

private theorem completedRepresentative_realizes (ξ : ℝ × ℝ → CornerCoordinates) (v : W)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hreal : (v.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) (z : ClosedStripPoints) :
    completedRepresentative δ hδ planes v z = ξ z.val := by
  let a : smoothRepresented δ planes := ⟨(ξ, v), hξ, hreal⟩
  have he := LinearMap.extendOfNorm_eq
    (f := representedValue δ hδ planes) (e := representedInclusion δ planes)
    (denseRange_representedInclusion δ planes) (exists_norm_representedValue_le δ hδ planes) a
  exact (congrArg (fun f : ClosedStripPoints →ᵇ CornerCoordinates ↦ f z) he).trans
    (representedValue_apply δ hδ planes a z)

private theorem value_representedInclusion_ae (a : smoothRepresented δ planes) :
    stripSobolevValue δ hδ planes 4 (representedInclusion δ planes a)
      =ᵐ[volume.restrict Floer.openStrip]
        (fun z ↦ completedRepresentative δ hδ planes (representedInclusion δ planes a)
          (closedStripProjection z)) := by
  filter_upwards [stripSobolevValue_ae δ hδ planes 4 (representedInclusion δ planes a),
    a.property.2, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz ha hzin
  rw [hz]
  have he := completedRepresentative_realizes δ hδ planes a.val.1
    (representedInclusion δ planes a) a.property.1 a.property.2 (closedStripProjection z)
  rw [closedStripProjection_eq (Ioo_subset_Icc_self hzin)] at he
  rw [he, show (representedInclusion δ planes a).val z = stripJet δ a.val.1 z from ha]
  change Real.exp (-δ * |z.1|) • (Real.exp (δ * |z.1|) • a.val.1 z) = a.val.1 z
  rw [smul_smul, ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

private theorem completedRepresentative_ae (v : W) :
    stripSobolevValue δ hδ planes 4 v =ᵐ[volume.restrict Floer.openStrip]
      (fun z ↦ completedRepresentative δ hδ planes v (closedStripProjection z)) := by
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_representedInclusion δ planes v)
  choose a ha using hw
  have ht' : Tendsto (fun n ↦ representedInclusion δ planes (a n)) atTop (𝓝 v) := by
    simpa only [ha] using ht
  have hval := (stripSobolevValue δ hδ planes 4).continuous.tendsto v |>.comp ht'
  obtain ⟨ns, hns, hnae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  have hcores : ∀ᵐ z ∂volume.restrict Floer.openStrip, ∀ n,
      stripSobolevValue δ hδ planes 4 (representedInclusion δ planes (a n)) z =
        completedRepresentative δ hδ planes (representedInclusion δ planes (a n))
          (closedStripProjection z) :=
    ae_all_iff.mpr (fun n ↦ value_representedInclusion_ae δ hδ planes (a n))
  filter_upwards [hnae, hcores] with z hz hcore
  have hR := (completedRepresentative δ hδ planes).continuous.tendsto v
    |>.comp (ht'.comp hns.tendsto_atTop)
  have hev := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hR).tendsto_at
    (closedStripProjection z)
  apply tendsto_nhds_unique hz
  exact hev.congr' (Eventually.of_forall fun n ↦ (hcore (ns n)).symm)

/-- An actual continuous representative of every completed V2 block section, with
full smooth-core agreement, weak-value identification, and injectivity. -/
theorem exists_strip_continuousRepresentative :
    ∃ R : W →L[ℝ] (ClosedStripPoints →ᵇ CornerCoordinates),
      Injective R ∧
      (∀ (ξ : ℝ × ℝ → CornerCoordinates) (v : W),
        ContDiffOn ℝ ∞ ξ Floer.closedStrip →
        (v.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
          =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
        ∀ z : ClosedStripPoints, R v z = ξ z.val) ∧
      ∀ v : W, stripSobolevValue δ hδ planes 4 v =ᵐ[volume.restrict Floer.openStrip]
        (fun z ↦ R v (closedStripProjection z)) := by
  refine ⟨completedRepresentative δ hδ planes, ?_,
    completedRepresentative_realizes δ hδ planes, completedRepresentative_ae δ hδ planes⟩
  intro v w hvw
  apply stripSobolevValue_injective δ hδ planes 4
  apply Lp.ext
  filter_upwards [completedRepresentative_ae δ hδ planes v,
    completedRepresentative_ae δ hδ planes w] with z hz hw
  rw [hz, hw, hvw]

private theorem representative_boundary_mem
    (R : W →L[ℝ] (ClosedStripPoints →ᵇ CornerCoordinates))
    (hR : ∀ (ξ : ℝ × ℝ → CornerCoordinates) (v : W),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      (v.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
        =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      ∀ z : ClosedStripPoints, R v z = ξ z.val)
    (v : W) (side : Bool) (s : ℝ) :
    R v ⟨(s, if side then 1 else 0), by cases side <;> simp [Floer.closedStrip]⟩ ∈
      planes side s := by
  let z : ClosedStripPoints :=
    ⟨(s, if side then 1 else 0), by cases side <;> simp [Floer.closedStrip]⟩
  let ev := (BoundedContinuousFunction.evalCLM ℝ z).comp R
  let K := (planes side s).comap ev.toLinearMap
  have hK : IsClosed (K : Set W) :=
    (planes side s).isClosed_of_finiteDimensional.preimage ev.continuous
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
    change R ⟨w, hw⟩ z ∈ planes side s
    rw [hR ξ ⟨w, hw⟩ hξ hreal z]
    cases side
    · exact (hplanes s).1
    · exact (hplanes s).2
  have hW : W ≤ S := Submodule.topologicalClosure_minimal _ hspan hS
  obtain ⟨w, hw, hwv⟩ := hW v.property
  have hwv' : w = v := Subtype.ext hwv
  subst w
  exact hw

/-- Every actual completed section has continuous values in the prescribed curved
plane at every boundary point. No measurability or continuity of the plane field
is assumed: fixed-point evaluation is continuous in the actual completed norm. -/
theorem exists_strip_continuousRepresentative_with_boundary :
    ∃ R : W →L[ℝ] (ClosedStripPoints →ᵇ CornerCoordinates),
      Injective R ∧
      (∀ (ξ : ℝ × ℝ → CornerCoordinates) (v : W),
        ContDiffOn ℝ ∞ ξ Floer.closedStrip →
        (v.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
          =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
        ∀ z : ClosedStripPoints, R v z = ξ z.val) ∧
      (∀ v : W, stripSobolevValue δ hδ planes 4 v =ᵐ[volume.restrict Floer.openStrip]
        (fun z ↦ R v (closedStripProjection z))) ∧
      ∀ (v : W) (side : Bool) (s : ℝ),
        R v ⟨(s, if side then 1 else 0), by cases side <;> simp [Floer.closedStrip]⟩ ∈
          planes side s := by
  obtain ⟨R, hI, hR, hAE⟩ := exists_strip_continuousRepresentative δ hδ planes
  exact ⟨R, hI, hR, hAE, representative_boundary_mem δ planes R hR⟩

end Representative

end JainFirst.Native.Slice.Block
