module

public import JainFirst.Floer.GraphConstantDiscMarkedPairCoordinates
public import JainFirst.Floer.RoundDiscProductFredholm
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import all JainFirst.Floer.GraphConstantDiscMarkedPairCoordinates
import all JainFirst.Floer.GraphConstantDiscMarkedSection
import all JainFirst.Floer.GraphDiscSection
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-!
# A pair of constant factors on one actual marked nonlinear section

The paired section, kernel evaluation, and support zero chart are built
from the same supplied factor sections. The common physical tube merely
restricts the exact product zero chart. Both raw derivatives of every
kernel vector vanish, and all nearby completed zeros are their literal
constant physical maps on the entire closed disc.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

variable {E F H K M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace K N] [IsManifold I' ∞ N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) (fun _ : ℂ ↦ P)

/-- Construct the paired constant section together with its actual
kernel evaluation and original physical support chart. -/
def graphConstantDiscPairMarkedSection
    (P : Submodule ℝ E) (Q : Submodule ℝ F)
    (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure I' N)
    (a : M) (b : N) (S : Set M) (T : Set N) (k l : ℤ)
    (d : GraphConstantDiscMarkedSection (p := p) P A a S k)
    (e : GraphConstantDiscMarkedSection (p := p) Q B b T l) :
    GraphConstantDiscMarkedSection (p := p) (P.prod Q)
      (discProductStructure A B) (a, b) (S ×ˢ T) (k + l) := by
  let hTube := exists_roundDiscProduct_tubularRealization d.open_U e.open_U d.zero_core e.zero_core
    d.core_subset e.core_subset d.core_dense e.core_dense d.tube e.tube
  let U := hTube.choose
  let core := hTube.choose_spec.choose
  obtain ⟨hU, h0, hC, hD, hUi, hCi, hT⟩ := hTube.choose_spec.choose_spec
  let G := roundDiscProductDomainEquiv (p := p) (fun _ ↦ P) (fun _ ↦ Q)
  let f := roundDiscProductResidual d.residual e.residual
  let D := roundDiscProductDerivative d.linearization e.linearization
  let ker := graphConstantDiscPairKernelEquiv P Q d.linearization e.linearization
  let eval : D.ker ≃L[ℝ] P.prod Q :=
    (ker.trans (d.kernelEvaluation.prodCongr e.kernelEvaluation)).trans
      (graphConstantDiscPairTangentEquiv P Q)
  let Z := graphConstantDiscPairZeroHomeomorph P Q d.residual e.residual
  let C₀ := (Z.toOpenPartialHomeomorph.trans (d.zeroChart.prod e.zeroChart)).trans
    (graphConstantDiscPairSupportHomeomorph S T).toOpenPartialHomeomorph
  let Ω : Set {x : W(P.prod Q) // f x = 0} := {x | x.val ∈ U}
  have hΩ : IsOpen Ω := hU.preimage continuous_subtype_val
  let C := C₀.restrOpen Ω hΩ
  have hsrc₀ : C₀.source = {x | (G x.val).1 ∈ d.U ∧ (G x.val).2 ∈ e.U} := by
    ext x
    simp only [C₀, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
      Set.univ_inter, Set.mem_preimage, OpenPartialHomeomorph.prod_source,
      Set.mem_prod, d.zeroChart_source, e.zeroChart_source, Set.mem_ofPred_eq]
    rfl
  have hsrc : C.source = Ω := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    apply inter_eq_right.mpr
    intro x hx
    rw [hsrc₀]
    exact hUi hx
  have hraw (x : D.ker) : (x.val.val : ℂ → (E × F) × (E × F) × (E × F)) =ᵐ[μ]
      jet (fun _ ↦ (eval x).val) := by
    let y := ker x
    let v := (y.1.val.val, y.2.val.val)
    have hv : v = roundDiscProductRawEquiv x.val.val := by
      have h := graphConstantDiscPairKernelEquiv_val P Q d.linearization e.linearization x
      have hh := congrArg (fun w : W(P) × W(Q) ↦ (w.1.val, w.2.val)) h
      exact hh.trans (roundDiscProductDomainEquiv_val (fun _ ↦ P) (fun _ ↦ Q) x.val)
    have hj : roundDiscProductRawJoinL v = x.val.val := by
      change roundDiscProductRawEquiv.symm v = _
      rw [hv, ContinuousLinearEquiv.symm_apply_apply]
    rw [← hj]
    filter_upwards [roundDiscProductRawJoinL_ae v,
      d.kernelEvaluation_raw y.1, e.kernelEvaluation_raw y.2] with z hz hd he
    rw [hz]
    change roundDiscProductSlotEquiv.symm
      ((y.1.val.val : ℂ → E × E × E) z, (y.2.val.val : ℂ → F × F × F) z) = _
    rw [hd, he]
    simp only [surfaceJet, compactDiscNorm, one_smul, fderivWithin_const_apply, zero_apply]
    rw [roundDiscProductSlotEquiv_symm_apply]
    change (((d.kernelEvaluation y.1).val + 0, 0 + (e.kernelEvaluation y.2).val),
      ((0 : E) + 0, (0 : F) + 0), ((0 : E) + 0, (0 : F) + 0)) = _
    simp only [add_zero, zero_add]
    rfl
  have hr := roundDiscProductDerivative_regular d.linearization e.linearization
    d.fredholm e.fredholm d.surjective e.surjective
  have hf0 : f 0 = 0 := by
    apply (roundDiscProductResidual_eq_zero d.residual e.residual 0).2
    rw [G.map_zero]
    exact ⟨d.residual_zero, e.residual_zero⟩
  refine {
    U := U, core := core, map := roundDiscProductMap d.map e.map,
    frame := fun x z ↦ roundDiscProductTangentFrame (d.frame (G x).1 z) (e.frame (G x).2 z),
    residual := f, open_U := hU, zero_core := h0, core_subset := hC, core_dense := hD,
    map_zero := ?_, tube := hT, boundary := ?_, core_smooth := ?_,
    residual_smooth := (roundDiscProductResidual_contDiffOn d.residual_smooth e.residual_smooth).mono hUi,
    residual_zero := hf0, residual_physical := ?_, linearization := D,
    hasFDerivAt_zero := ?_, fredholm := hr.1, surjective := hr.2.2, index_eq := ?_,
    kernelEvaluation := eval, kernelEvaluation_raw := hraw,
    zeroChart := C, zeroChart_source := hsrc, zeroChart_at_zero := ?_, zeroChart_physical := ?_ }
  · funext z
    change (d.map (G 0).1 z, e.map (G 0).2 z) = (a, b)
    rw [G.map_zero]
    exact Prod.ext (congrFun d.map_zero z) (congrFun e.map_zero z)
  · intro x hx w
    exact ⟨d.boundary (G x).1 (hUi hx).1 w, e.boundary (G x).2 (hUi hx).2 w⟩
  · intro x hx
    exact (d.core_smooth (G x).1 (hCi hx).1).prodMk (e.core_smooth (G x).2 (hCi hx).2)
  · intro x hx
    have ho : ∀ᵐ z ∂μ, z ∈ closedDisc := by
      unfold surfaceMeasure
      exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
    filter_upwards [roundDiscProductResidual_ae d.residual e.residual x,
      d.residual_physical (G x).1 (hCi hx).1,
      e.residual_physical (G x).2 (hCi hx).2, ho] with z hres hd he hz
    rw [hres, hd, he]
    exact (roundDiscProductPhysicalResidual_apply A B (d.map (G x).1) (e.map (G x).2) z hz
      (d.frame (G x).1 z) (e.frame (G x).2 z)
      (d.core_smooth (G x).1 (hCi hx).1) (e.core_smooth (G x).2 (hCi hx).2)).symm
  · apply roundDiscProductResidual_hasFDerivAt
    · simpa only [map_zero, Prod.fst_zero] using d.hasFDerivAt_zero
    · simpa only [map_zero, Prod.snd_zero] using e.hasFDerivAt_zero
  · rw [hr.2.1, d.index_eq, e.index_eq]
  · change ((d.zeroChart (Z ⟨0, hf0⟩).1).val, (e.zeroChart (Z ⟨0, hf0⟩).2).val) = (a, b)
    have hz : Z ⟨0, hf0⟩ = (⟨0, d.residual_zero⟩, ⟨0, e.residual_zero⟩) := by
      apply Prod.ext
      · exact Subtype.ext (congrArg Prod.fst G.map_zero)
      · exact Subtype.ext (congrArg Prod.snd G.map_zero)
    rw [hz]
    exact Prod.ext d.zeroChart_at_zero e.zeroChart_at_zero
  · intro x hx z hz
    have hu : x.val ∈ U := by simpa only [hsrc, Ω, Set.mem_ofPred_eq] using hx
    have hd : (Z x).1 ∈ d.zeroChart.source := by
      rw [d.zeroChart_source]
      exact (hUi hu).1
    have he : (Z x).2 ∈ e.zeroChart.source := by
      rw [e.zeroChart_source]
      exact (hUi hu).2
    change (d.map (G x.val).1 z, e.map (G x.val).2 z) =
      ((d.zeroChart (Z x).1).val, (e.zeroChart (Z x).2).val)
    exact Prod.ext (d.zeroChart_physical (Z x).1 hd z hz) (e.zeroChart_physical (Z x).2 he z hz)

end JainFirst.NativeInterface.V2
