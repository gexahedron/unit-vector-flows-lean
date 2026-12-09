module

public import JainFirst.Floer.GraphConstantDiscIntrinsicCoordinates
public import JainFirst.Floer.GraphConstantDiscIntrinsicLift
public import JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphConstantDiscTube
import all JainFirst.Floer.GraphConstantDiscMarkedSection

/-!
# Intrinsic evaluation of the same physical constant-disc section

The actual mark-one boundary map is smooth in retained adapted
coordinates. Its horizontal readout has the literal continuous marked
value as derivative. Constant kernel sections make this readout onto,
and the original smooth brane embedding transfers that rank statement
to its original extended chart.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {E C F H H' M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
  [FiniteDimensional ℝ C] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "K" => closedBall (0 : ℂ) 1
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ : ℂ ↦ P)

/-- The retained smooth physical coordinates yield an actual intrinsic
evaluation derivative onto on the identical completed kernel. -/
theorem GraphConstantDiscIntrinsicCoordinates.nativeEvaluation
    (e : E ≃L[ℝ] C) (hq : 2 < q) {P : Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {k : ℤ}
    (embed : N → M) (hembed : IsSmoothEmbedding I' I ∞ embed) (p₀ : N)
    (d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J
      (embed p₀) (range embed) k)
    (c : GraphConstantDiscIntrinsicCoordinates (F := F) e hq d) :
    Nonempty (GraphDiscNativeEvaluation I' embed d.U d.map d.linearization) := by
  let V := graphConstantDiscValue e P hq
  let V₁ : W(P) →L[ℝ] E := (ContinuousMap.evalCLM ℝ (⟨1, by simp⟩ : K)).comp V
  let Q : W(P) →L[ℝ] F := (ContinuousLinearMap.fst ℝ F F).comp
    (c.linear.toContinuousLinearMap.comp V₁)
  let read : M → F := fun y ↦ (c.chart y).1 - (c.chart (embed p₀)).1
  have hm : ContMDiffOn 𝓘(ℝ, W(P)) I ∞ (fun x ↦ d.map x 1) d.U := by
    have ha : ContDiff ℝ ∞ (fun x : W(P) ↦ c.chart (embed p₀) + c.linear (V₁ x)) :=
      contDiff_const.add (c.linear.toContinuousLinearMap.contDiff.comp V₁.contDiff)
    have hc := c.chart.symm.contMDiffOn.comp ha.contMDiff.contMDiffOn
      (fun x hx ↦ c.values x hx (⟨1, by simp⟩ : K))
    exact hc.congr (fun x hx ↦ c.map_eq x hx (⟨1, by simp⟩ : K))
  have hlevel : MapsTo (fun x ↦ d.map x 1) d.U (range embed) := by
    intro x hx
    simpa only [Circle.coe_one] using d.boundary x hx (1 : Circle)
  have hcentre : embed p₀ = d.map 0 1 := by
    simpa only using (congrFun d.map_zero 1).symm
  have hread : ContMDiffAt I 𝓘(ℝ, F) ∞ read (d.map 0 1) := by
    rw [← hcentre]
    exact ((ContinuousLinearMap.fst ℝ F F).contDiff.contMDiff.contMDiffAt.comp _
      (c.chart.contMDiffOn.contMDiffAt (c.chart.open_source.mem_nhds c.centre_source))).sub
        contMDiffAt_const
  have hread_eq : (read ∘ fun x ↦ d.map x 1) =ᶠ[𝓝 (0 : W(P))] Q := by
    filter_upwards [d.open_U.mem_nhds (d.core_subset d.zero_core)] with x hx
    change (c.chart (d.map x 1)).1 - (c.chart (embed p₀)).1 = Q x
    have hcoord : c.chart (d.map x 1) = c.chart (embed p₀) + c.linear (V₁ x) :=
      (congrArg c.chart (c.map_eq x hx (⟨1, by simp⟩ : K))).trans
        (c.chart.right_inv (c.values x hx (⟨1, by simp⟩ : K)))
    rw [hcoord]
    change (c.chart (embed p₀)).1 + (c.linear (V₁ x)).1 -
      (c.chart (embed p₀)).1 = (c.linear (V₁ x)).1
    abel
  have hQ : HasFDerivAt (read ∘ fun x ↦ d.map x 1) Q 0 :=
    Q.hasFDerivAt.congr_of_eventuallyEq hread_eq
  have honto : ∀ a : F, ∃ x : W(P), d.linearization x = 0 ∧ Q x = a := by
    intro a
    let b : P := ⟨c.linear.symm (a, 0), (c.horizontal _).1 (by
      rw [c.linear.apply_symm_apply])⟩
    let x := d.kernelEvaluation.symm b
    have hV : V₁ x.val = b.val := by
      change graphConstantDiscValue e P hq x.val (⟨1, by simp⟩ : K) = b.val
      rw [graphConstantDiscValue_represented e P hq x.val contDiffOn_const
        (d.kernelEvaluation_raw x) (⟨1, by simp⟩ : K)]
      exact congrArg Subtype.val (d.kernelEvaluation.apply_symm_apply b)
    refine ⟨x.val, x.property, ?_⟩
    change (c.linear (V₁ x.val)).1 = a
    rw [hV]
    change (c.linear (c.linear.symm (a, 0))).1 = a
    rw [c.linear.apply_symm_apply]
  obtain ⟨U', eval, hU', h0', hsub, heval0, hlift, hder, honto'⟩ :=
    exists_graphConstantDiscIntrinsicLift_of_readout embed hembed p₀ d.open_U
      (d.core_subset d.zero_core) (fun x ↦ d.map x 1) hm hlevel hcentre
      read hread d.linearization Q hQ honto rfl
  exact ⟨{
    region := U'
    open_region := hU'
    zero_mem := h0'
    region_subset := hsub
    centre := p₀
    centre_map := hcentre
    evaluation := eval
    evaluation_zero := heval0
    lift := hlift
    derivative := fderiv ℝ eval 0
    hasFDerivAt_zero := hder
    kernel_onto := honto' }⟩

end JainFirst.NativeInterface.V2
