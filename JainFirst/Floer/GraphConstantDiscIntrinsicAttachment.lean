module

public import JainFirst.Floer.GraphConstantDiscMarkedAttachment
public import JainFirst.Floer.GraphConstantDiscMarkedZero
public import JainFirst.Floer.GraphConstantDiscMarkedSupport
public import JainFirst.Floer.GraphConstantDiscMarkedSection
import all JainFirst.Floer.GraphConstantDiscMarkedZero
import all JainFirst.Floer.GraphConstantDiscMarkedSupport
import all JainFirst.Floer.GraphConstantDiscMarkedSection
import all JainFirst.Floer.GraphConstantDiscTube
import all JainFirst.Floer.GraphDiscCoefficientResidual
import all JainFirst.Floer.GraphConstantDiscEvaluationKernel
import all JainFirst.Floer.GraphConstantDiscLinearization

/-!
# Retain the physical section when attaching its constant zero chart

The tangent-plane zero chart and the original support chart are composed
using the literal physical formula of one retained section. The section
is shrunk only in its original neighbourhood; its map, residual, frame,
full derivative and original completed source are retained unchanged.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {E C F H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
  [FiniteDimensional ℝ C] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "K" => closedBall (0 : ℂ) 1
local notation "P₀" => graphDiscPiPlanes (fun _ : ι ↦ roundDiscConstantPlanes)

/-- The completed zero chart and original support chart attach to exactly
one constructed regular section. All analytic input below is its actual
finite-dimensional coefficient and literal physical coordinate formula. -/
theorem exists_graphConstantDiscIntrinsicSection_attach
    (e : E ≃L[ℝ] C) (hq : 2 < q) (P : Submodule ℝ E)
    (J : SmoothAlmostComplexStructure I M) (S : Set M) (y : M)
    (ψ : OpenPartialHomeomorph M (F × F)) (hy : y ∈ ψ.source) (hS : y ∈ S)
    (hflat : ψ.IsImage S {v | v.2 = 0})
    (L : E ≃L[ℝ] F × F) (hP : ∀ v, (L v).2 = 0 ↔ v ∈ P)
    (A : E → E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hRP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA₀ : ∀ v i, R (A 0 v) i = Complex.I * R v i)
    {s : Set E} (hs : IsOpen s) (hA : ContDiffOn ℝ ∞ A s) (h0 : (0 : E) ∈ s)
    {k : ℤ} (d : GraphDiscRegularSection (p := (q : ℝ≥0∞)) (fun _ ↦ P) J
      (fun _ ↦ y) S k)
    (hres : d.residual = graphDiscCoefficientResidual (fun _ ↦ P)
      (graphConstantDiscValue e P hq) A)
    (hvalues : ∀ x ∈ d.U, ∀ z : K,
      ψ y + L (graphConstantDiscValue e P hq x z) ∈ ψ.target)
    (hmap : ∀ x ∈ d.U, ∀ z : K,
      d.map x z = ψ.symm (ψ y + L (graphConstantDiscValue e P hq x z))) :
    ∃ d' : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J y S k,
      d'.U ⊆ d.U ∧ d'.map = d.map ∧ d'.frame = d.frame ∧
      d'.residual = d.residual ∧ d'.linearization = d.linearization := by
  have hz := exists_graphConstantDiscMarkedZeroChart e hq P A R hRP hA₀ hs hA h0
    d.open_U (d.core_subset d.zero_core)
  dsimp only at hz
  rw [← hres] at hz
  obtain ⟨U', Z, hU', h0', hsub, hZsrc, _, _, hZ⟩ := hz
  let Q := {x : RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ ↦ P) // d.residual x = 0}
  let C₀ := graphConstantDiscSupportChart P ψ S y hy hS hflat L hP
  have hC (x : Q) (hx : x ∈ Z.source) : Z x ∈ C₀.source := by
    change ψ y + L (Z x).val ∈ ψ.target
    have hxU := hsub ((Set.ext_iff.1 hZsrc x).1 hx)
    have he := (hZ x hx).1
    have heval : (Z x).val = graphConstantDiscValue e P hq x.val ⟨1, by simp⟩ :=
      congrArg Subtype.val he
    rw [heval]
    exact hvalues x.val hxU ⟨1, by simp⟩
  let C := Z.trans C₀
  have hsrc : C.source = {x : Q | x.val ∈ U'} := by
    ext x
    change (x ∈ Z.source ∧ Z x ∈ C₀.source) ↔ x.val ∈ U'
    constructor
    · intro hx
      exact (Set.ext_iff.1 hZsrc x).1 hx.1
    · intro hx
      have hxZ := (Set.ext_iff.1 hZsrc x).2 hx
      exact ⟨hxZ, hC x hxZ⟩
  have hD : HasFDerivAt d.residual
      (graphDiscConstantDerivative (fun _ ↦ P) (A 0)) 0 := by
    rw [hres]
    exact graphDiscCoefficientResidual_hasFDerivAt_zero (fun _ ↦ P)
      (graphConstantDiscValue e P hq) hs hA h0
  have hdD : d.linearization = graphDiscConstantDerivative (fun _ ↦ P) (A 0) :=
    d.hasFDerivAt_zero.unique hD
  have hKernel : ∃ K₀ : d.linearization.ker ≃L[ℝ] P,
      ∀ x : d.linearization.ker,
        (x.val.val : ℂ → E × E × E) =ᵐ[surfaceMeasure compactDiscNorm openDisc]
          surfaceJet compactDiscNorm closedDisc (fun _ ↦ (K₀ x).val) := by
    rw [hdD]
    refine ⟨graphConstantDiscKernelEquiv e hq P (A 0) R hRP hA₀, ?_⟩
    intro x
    obtain ⟨c, hc⟩ := graphConstantDiscKernel_exists_constant_raw hq P (A 0) R hRP hA₀ x
    have hv := graphConstantDiscValue_represented e P hq x.val contDiffOn_const hc
      (⟨1, by simp⟩ : K)
    have he : (graphConstantDiscKernelEquiv e hq P (A 0) R hRP hA₀ x).val = c.val := hv
    simpa only [he] using hc
  obtain ⟨kernelEval, hKernelRaw⟩ := hKernel
  let d' := d.restrictOpen U' hU' h0' hsub
  refine ⟨{
    toGraphDiscRegularSection := d'
    kernelEvaluation := kernelEval
    kernelEvaluation_raw := hKernelRaw
    zeroChart := C
    zeroChart_source := hsrc
    zeroChart_at_zero := ?_
    zeroChart_physical := ?_ }, hsub, rfl, rfl, rfl, rfl⟩
  · have hx : (⟨0, d.residual_zero⟩ : Q) ∈ Z.source := (Set.ext_iff.1 hZsrc _).2 h0'
    have he : Z (⟨0, d.residual_zero⟩ : Q) = 0 :=
      (hZ _ hx).1.trans (graphConstantDiscMarkedEvaluation e P hq).map_zero
    change (C₀ (Z (⟨0, d.residual_zero⟩ : Q))).val = y
    rw [he]
    exact congrArg Subtype.val (graphConstantDiscSupportChart_zero P ψ S y hy hS hflat L hP)
  · intro x hx z hz
    have hxZ : x ∈ Z.source := hx.1
    have hxU := hsub ((Set.ext_iff.1 hZsrc x).1 hxZ)
    change d.map x.val z = (C₀ (Z x)).val
    rw [hmap x.val hxU ⟨z, hz⟩, (hZ x hxZ).2.2.2 ⟨z, hz⟩]
    exact (graphConstantDiscSupportChart_apply P ψ S y hy hS hflat L hP
      (Z x) (hC x hxZ)).symm

end JainFirst.NativeInterface.V2
