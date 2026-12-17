module

public import JainFirst.Analysis.BoundedSmoothComposition
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import all Mathlib.MeasureTheory.Integral.Bochner.L1
import all Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Smooth compact observations of a bounded continuous state reader.
The source variable is never differentiated. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  (μ : Measure α) [IsFiniteMeasure μ]

/-- Integration of a bounded continuous scalar observation is a bounded
linear map for any finite source measure. -/
def boundedObservationIntegral : (α →ᵇ ℝ) →L[ℝ] ℝ :=
  MeasureTheory.L1.integralCLM.comp (BoundedContinuousFunction.toLp 1 μ ℝ)

@[simp] theorem boundedObservationIntegral_apply (f : α →ᵇ ℝ) :
    boundedObservationIntegral μ f = ∫ z, f z ∂μ := by
  rw [boundedObservationIntegral,ContinuousLinearMap.comp_apply,
    ← MeasureTheory.L1.integral_eq,MeasureTheory.L1.integral_eq_integral]
  exact integral_congr_ae (BoundedContinuousFunction.coeFn_toLp 1 μ ℝ f)

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

/-- All orders of smooth dependence pass through finite-measure
integration after bounded smooth superposition. -/
theorem contDiff_integral_boundedObservation (G : Z → ℝ) (hG : ContDiff ℝ ∞ G)
    (features : X → (α →ᵇ Z)) (hfeatures : ContDiff ℝ ∞ features) :
    ContDiff ℝ ∞ (fun x ↦ ∫ z, G (features x z) ∂μ) := by
  have h := (boundedObservationIntegral μ).contDiff.comp
    ((contDiff_boundedComposition (α := α) hG).comp hfeatures)
  have hFun : (fun x ↦ boundedObservationIntegral μ (boundedComposition G hG.continuous (features x))) =
      (fun x ↦ ∫ z, G (features x z) ∂μ) := by
    funext x
    rw [boundedObservationIntegral_apply]
    exact integral_congr_ae (ae_of_all _ (fun z ↦ rfl))
  have h' : ContDiff ℝ ∞
      (fun x ↦ boundedObservationIntegral μ (boundedComposition G hG.continuous (features x))) := h
  rw [hFun] at h'
  exact h'

section Shift

variable [CompactSpace α]
  {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Point" => (ℝ × ℝ)

/-- A compact-source moment of an actual finite smooth readout is
jointly C∞ in the shift and in the original bounded state reader. The
shift occurs only in the smooth observation kernel. -/
theorem contDiff_compact_shiftObservation
    (position : C(α,Point)) (background : C(α,Z))
    (read : X →L[ℝ] (α →ᵇ F))
    (physical : Z × F → W) (hphysical : ContDiff ℝ ∞ physical)
    (K : Point × W → ℝ) (hK : ContDiff ℝ ∞ K) (e : Point) :
    ContDiff ℝ ∞ (fun q : ℝ × X ↦
      ∫ z, K (position z - q.1 • e,physical (background z,read q.2 z)) ∂μ) := by
  let Feature := Point × (Z × F)
  let initial : α →ᵇ Feature := BoundedContinuousFunction.mkOfCompact
    ⟨fun z ↦ (position z,(background z,0)),
      position.continuous.prodMk (background.continuous.prodMk continuous_const)⟩
  let shift : ℝ →L[ℝ] (α →ᵇ Feature) := ContinuousLinearMap.toSpanSingleton ℝ
    (BoundedContinuousFunction.const α ((-e,(0,0)) : Feature))
  let insert : F →L[ℝ] Feature :=
    (ContinuousLinearMap.inr ℝ Point (Z × F)).comp (ContinuousLinearMap.inr ℝ Z F)
  let variation : X →L[ℝ] (α →ᵇ Feature) :=
    (insert.compLeftContinuousBounded α).comp read
  let feature (q : ℝ × X) : α →ᵇ Feature := initial + (shift.coprod variation) q
  have hfeature : ContDiff ℝ ∞ feature :=
    ContDiff.add (contDiff_const (c := initial)) (shift.coprod variation).contDiff
  have hfeature_apply (q : ℝ × X) (z : α) :
      feature q z = (position z - q.1 • e,(background z,read q.2 z)) := by
    change (position z,(background z,(0 : F))) +
      (q.1 • (-e,((0 : Z),(0 : F))) + (0,((0 : Z),read q.2 z))) = _
    simp [sub_eq_add_neg]
  let coefficient (z : Feature) := K (z.1,physical z.2)
  have hcoefficient : ContDiff ℝ ∞ coefficient :=
    hK.comp (contDiff_fst.prodMk (hphysical.comp contDiff_snd))
  have h := contDiff_integral_boundedObservation μ coefficient hcoefficient feature hfeature
  convert h using 1
  funext q
  apply integral_congr_ae
  apply ae_of_all
  intro z
  exact (congrArg coefficient (hfeature_apply q z)).symm

end Shift

end JainFirst.Analysis
