module

public import JainFirst.Floer.GraphDiscPiEvaluation
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import all JainFirst.Floer.GraphDiscPiEvaluation

/-!
# Intrinsic marked evaluation of a finite graph-disc product

The target coordinates are the actual extended chart of the product
brane. The physical marked lift, its differentiability and its rank use
the same completed product source and the same original sliced derivative.
Only the factor evaluations are supplied; the whole product evaluation
and its kernel preimages are constructed here.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {ι E F H N M : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace N] [ChartedSpace H N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

omit [DecidableEq ι] in
/-- The literal extended chart of the finite product reads each original
intrinsic factor chart, without choosing a replacement chart. -/
theorem graphDiscPi_extChartAt_apply (y z : ι → N) (i : ι) :
    extChartAt (ModelWithCorners.pi fun _ : ι ↦ I) y z i =
      extChartAt I (y i) (z i) := rfl

omit [DecidableEq ι] in
/-- Membership in the original product extended chart is factorwise. -/
theorem graphDiscPi_extChartAt_source (y z : ι → N) :
    z ∈ (extChartAt (ModelWithCorners.pi fun _ : ι ↦ I) y).source ↔
      ∀ i, z i ∈ (extChartAt I (y i)).source := by
  simp only [extChartAt_source, piChartedSpace_chartAt]
  change (∀ i, i ∈ (univ : Set ι) → z i ∈ (chartAt H (y i)).source) ↔ _
  simp only [mem_univ, forall_const]

/-- Assemble the original marked lift and its intrinsic differential for
one active factor and every unchanged constant factor. The output rank
is on the actual native product derivative, not a surrogate model. -/
theorem graphDiscPiLiftedEvaluation
    (P : ι → ℂ → Submodule ℝ E) (a : ι) (σ : W(P a) →L[ℝ] (ℝ × ℝ))
    (A : ∀ i, W(P i) →L[ℝ] Lp E p μ)
    (U : ∀ i, Set W(P i)) (hU : ∀ i, IsOpen (U i)) (h0 : ∀ i, 0 ∈ U i)
    (m : ∀ i, W(P i) → ℂ → M) (embed : N → M) (y : ι → N)
    (evalA : σ.ker → F) (evalI : ∀ i : {i // i ≠ a}, W(P i.val) → F)
    (DA : σ.ker →L[ℝ] F) (DI : ∀ i : {i // i ≠ a}, W(P i.val) →L[ℝ] F)
    (hA0 : evalA 0 = 0) (hI0 : ∀ i, evalI i 0 = 0)
    (hA : HasFDerivAt evalA DA 0) (hI : ∀ i, HasFDerivAt (evalI i) (DI i) 0)
    (hcentre : ∀ i, embed (y i) = m i 0 1)
    (hLiftA : ∀ x : σ.ker, x.val ∈ U a → ∃ z : N,
      embed z = m a x.val 1 ∧ z ∈ (extChartAt I (y a)).source ∧
        evalA x = extChartAt I (y a) z - extChartAt I (y a) (y a))
    (hLiftI : ∀ (i : {i // i ≠ a}) (x : W(P i.val)), x ∈ U i.val → ∃ z : N,
      embed z = m i.val x 1 ∧ z ∈ (extChartAt I (y i.val)).source ∧
        evalI i x = extChartAt I (y i.val) z - extChartAt I (y i.val) (y i.val))
    (hOntoA : ∀ v, ∃ x : σ.ker, A a x.val = 0 ∧ DA x = v)
    (hOntoI : ∀ (i : {i // i ≠ a}) v, ∃ x : W(P i.val), A i.val x = 0 ∧ DI i x = v) :
    let Uπ := graphDiscPiDomainEquiv (p := p) P ⁻¹' pi univ U
    let eval := graphDiscPiMarkedEvaluation P a σ evalA evalI
    let D := graphDiscPiMarkedEvaluationDerivative P a σ DA DI
    IsOpen Uπ ∧ 0 ∈ Uπ ∧ eval 0 = 0 ∧
      (∀ i, embed (y i) = m i (graphDiscPiDomainEquiv P 0 i) 1) ∧
      (∀ x : (graphDiscPiSlice P a σ).ker, x.val ∈ Uπ → ∃ z : ι → N,
        (∀ i, embed (z i) = m i (graphDiscPiDomainEquiv P x.val i) 1) ∧
        z ∈ (extChartAt (ModelWithCorners.pi fun _ : ι ↦ I) y).source ∧
        eval x = extChartAt (ModelWithCorners.pi fun _ : ι ↦ I) y z -
          extChartAt (ModelWithCorners.pi fun _ : ι ↦ I) y y) ∧
      HasFDerivAt eval D 0 ∧
      ∀ v : ι → F, ∃ x : (graphDiscPiSlice P a σ).ker,
        graphDiscPiDerivative P A x.val = 0 ∧ D x = v := by
  let G := graphDiscPiSliceEquiv P a σ
  refine ⟨(isOpen_set_pi finite_univ (fun i _ ↦ hU i)).preimage
      (graphDiscPiDomainEquiv P).continuous, ?_, ?_, ?_, ?_,
      graphDiscPiMarkedEvaluation_hasFDerivAt P a σ evalA evalI DA DI hA hI,
      graphDiscPiMarkedEvaluation_kernel_onto P a σ A DA DI hOntoA hOntoI⟩
  · intro i _
    simpa only [map_zero, Pi.zero_apply] using h0 i
  · funext i
    by_cases h : i = a
    · simpa only [graphDiscPiMarkedEvaluation, dite_eq_left h, map_zero, Prod.fst_zero, Pi.zero_apply] using hA0
    · simpa only [graphDiscPiMarkedEvaluation, dite_eq_right h, map_zero, Prod.snd_zero,
        Pi.zero_apply] using hI0 ⟨i, h⟩
  · intro i
    simpa only [map_zero, Pi.zero_apply] using hcentre i
  · intro x hx
    have hxa : (G x).1.val ∈ U a := hx a (mem_univ a)
    have hxi (i : {i // i ≠ a}) : (G x).2 i ∈ U i.val := hx i.val (mem_univ i.val)
    obtain ⟨zA, hzA, hsA, heA⟩ := hLiftA (G x).1 hxa
    choose zI hzI hsI heI using fun i : {i // i ≠ a} ↦ hLiftI i ((G x).2 i) (hxi i)
    let z : ι → N := fun i ↦ if h : i = a then zA else zI ⟨i, h⟩
    refine ⟨z, ?_, (graphDiscPi_extChartAt_source y z).2 ?_, ?_⟩
    · intro i
      by_cases h : i = a
      · subst i
        simpa only [z, dite_eq_left rfl, G, graphDiscPiSliceEquiv_active] using hzA
      · simpa only [z, dite_eq_right h, G, graphDiscPiSliceEquiv_inactive] using hzI ⟨i, h⟩
    · intro i
      by_cases h : i = a
      · subst i
        simpa only [z, dite_eq_left rfl] using hsA
      · simpa only [z, dite_eq_right h] using hsI ⟨i, h⟩
    · funext i
      simp only [Pi.sub_apply, graphDiscPi_extChartAt_apply]
      by_cases h : i = a
      · subst i
        simpa [graphDiscPiMarkedEvaluation, z, G] using heA
      · simpa [graphDiscPiMarkedEvaluation, h, z, G] using heI ⟨i, h⟩

end JainFirst.NativeInterface.V2
