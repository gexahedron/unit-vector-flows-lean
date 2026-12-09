module

public import JainFirst.Floer.GraphDiscNativeEvaluation
public import JainFirst.Floer.GraphDiscPiLiftedEvaluation
import all JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphDiscPiLiftedEvaluation
import all JainFirst.Floer.GraphDiscPiEvaluation

/-!
# One intrinsic evaluation on the same marked finite-product source

The active factor is evaluated on its retained slice and the inactive
factors on their original full sources.  Their actual lifted evaluations
assemble into the literal intrinsic product-brane chart.  The source
neighbourhood is open in the actual whole slice; it can subsequently be
intersected with the common physical tube without changing any operator.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {ι E F H N M : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace N] [ChartedSpace H N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- Literal intrinsic product evaluation on the exact product slice and
the kernel of the exact product derivative. -/
def graphDiscPiNativeEvaluation
    (P : ι → ℂ → Submodule ℝ E) (a : ι) (σ : W(P a) →L[ℝ] (ℝ × ℝ))
    (A : ∀ i, W(P i) →L[ℝ] Lp E p μ)
    (U : ∀ i, Set W(P i)) (m : ∀ i, W(P i) → ℂ → M) (embed : N → M)
    (eA : GraphDiscNativeEvaluation (X := σ.ker) I embed (Subtype.val ⁻¹' U a)
      (fun x z ↦ m a x.val z) ((A a).comp σ.ker.subtypeL))
    (eI : ∀ i : {i // i ≠ a}, GraphDiscNativeEvaluation I embed (U i.val)
      (m i.val) (A i.val)) :
    GraphDiscNativeEvaluation (X := (graphDiscPiSlice P a σ).ker) (ModelWithCorners.pi fun _ : ι ↦ I)
      (fun z : ι → N ↦ fun i ↦ embed (z i)) Set.univ
      (fun x : (graphDiscPiSlice P a σ).ker ↦ fun z i ↦
        m i (graphDiscPiDomainEquiv P x.val i) z)
      ((graphDiscPiDerivative P A).comp (graphDiscPiSlice P a σ).ker.subtypeL) := by
  let G := graphDiscPiSliceEquiv P a σ
  let y : ι → N := fun i ↦ if h : i = a then eA.centre else (eI ⟨i, h⟩).centre
  let evalA := eA.evaluation
  let evalI := fun i : {i // i ≠ a} ↦ (eI i).evaluation
  let DA := eA.derivative
  let DI := fun i : {i // i ≠ a} ↦ (eI i).derivative
  refine {
    region := G ⁻¹' (eA.region ×ˢ Set.pi Set.univ (fun i ↦ (eI i).region))
    open_region := (eA.open_region.prod
      (isOpen_set_pi finite_univ (fun i _ ↦ (eI i).open_region))).preimage G.continuous
    zero_mem := ?_
    region_subset := fun _ _ ↦ Set.mem_univ _
    centre := y
    centre_map := ?_
    evaluation := graphDiscPiMarkedEvaluation P a σ evalA evalI
    evaluation_zero := ?_
    lift := ?_
    derivative := graphDiscPiMarkedEvaluationDerivative P a σ DA DI
    hasFDerivAt_zero := graphDiscPiMarkedEvaluation_hasFDerivAt P a σ
      evalA evalI DA DI eA.hasFDerivAt_zero (fun i ↦ (eI i).hasFDerivAt_zero)
    kernel_onto := graphDiscPiMarkedEvaluation_kernel_onto P a σ A DA DI
      eA.kernel_onto (fun i ↦ (eI i).kernel_onto) }
  · change G 0 ∈ eA.region ×ˢ Set.pi Set.univ (fun i ↦ (eI i).region)
    rw [G.map_zero]
    exact ⟨eA.zero_mem, fun i _ ↦ (eI i).zero_mem⟩
  · funext i
    by_cases h : i = a
    · subst i
      simpa only [y, dite_eq_left rfl, Submodule.coe_zero, map_zero, Pi.zero_apply] using eA.centre_map
    · simpa only [y, dite_eq_right h, Submodule.coe_zero, map_zero, Pi.zero_apply] using (eI ⟨i, h⟩).centre_map
  · funext i
    by_cases h : i = a
    · simpa only [graphDiscPiMarkedEvaluation, dite_eq_left h, map_zero,
        Prod.fst_zero, Pi.zero_apply] using eA.evaluation_zero
    · simpa only [graphDiscPiMarkedEvaluation, dite_eq_right h, map_zero,
        Prod.snd_zero, Pi.zero_apply] using (eI ⟨i, h⟩).evaluation_zero
  · intro x hx
    obtain ⟨zA, hzA, hsA, heA⟩ := eA.lift (G x).1 hx.1
    choose zI hzI hsI heI using fun i : {i // i ≠ a} ↦
      (eI i).lift ((G x).2 i) (hx.2 i (Set.mem_univ i))
    let z : ι → N := fun i ↦ if h : i = a then zA else zI ⟨i, h⟩
    refine ⟨z, ?_, (graphDiscPi_extChartAt_source y z).2 ?_, ?_⟩
    · funext i
      by_cases h : i = a
      · subst i
        simpa only [z, dite_eq_left rfl, G, graphDiscPiSliceEquiv_active] using hzA
      · simpa only [z, dite_eq_right h, G, graphDiscPiSliceEquiv_inactive] using hzI ⟨i, h⟩
    · intro i
      by_cases h : i = a
      · subst i
        simpa only [y, z, dite_eq_left rfl] using hsA
      · simpa only [y, z, dite_eq_right h] using hsI ⟨i, h⟩
    · funext i
      simp only [Pi.sub_apply, graphDiscPi_extChartAt_apply]
      by_cases h : i = a
      · subst i
        simpa [graphDiscPiMarkedEvaluation, y, z, G, evalA] using heA
      · simpa [graphDiscPiMarkedEvaluation, h, y, z, G, evalI] using heI ⟨i, h⟩

end JainFirst.NativeInterface.V2
