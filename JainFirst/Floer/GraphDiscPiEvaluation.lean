module

public import JainFirst.Floer.GraphDiscPiMarkedChart
public import JainFirst.Floer.GraphDiscPiRegularity
import all JainFirst.Floer.GraphDiscPiMarkedChart
import all JainFirst.Floer.GraphDiscPiRegularity

/-!
# First-mark evaluation on the original finite-product slice

The active factor is sliced once. The inactive factors retain their full
completed sources. The evaluation and its derivative use those same raw
source coordinates, and surjectivity is proved on the kernel of the actual
product CR derivative. This is the assembly step for the intrinsic factor
evaluations; it does not assert that a completed zero already represents
a point of the native conformal quotient.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {ι E F : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- Vanishing of the literal whole derivative is factorwise vanishing
on the original completed raw jets. -/
theorem graphDiscPiDerivative_eq_zero (P : ι → ℂ → Submodule ℝ E)
    (A : ∀ i, W(P i) →L[ℝ] Lp E p μ) (x : W(graphDiscPiPlanes P)) :
    graphDiscPiDerivative P A x = 0 ↔
      ∀ i, A i (graphDiscPiDomainEquiv P x i) = 0 :=
  graphDiscPiResidual_eq_zero P (fun i ↦ A i) x

/-- The first coordinate of the retained source decomposition reads the
original active raw jet. -/
theorem graphDiscPiSliceEquiv_active (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (σ : W(P a) →L[ℝ] (ℝ × ℝ)) (x : (graphDiscPiSlice P a σ).ker) :
    (graphDiscPiSliceEquiv P a σ x).1.val = graphDiscPiDomainEquiv P x.val a := rfl

/-- Each inactive coordinate reads its own original unsliced raw jet. -/
theorem graphDiscPiSliceEquiv_inactive (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (σ : W(P a) →L[ℝ] (ℝ × ℝ)) (x : (graphDiscPiSlice P a σ).ker)
    (i : {i // i ≠ a}) :
    (graphDiscPiSliceEquiv P a σ x).2 i = graphDiscPiDomainEquiv P x.val i.val := rfl

/-- Assemble the factor first-mark evaluations in the original finite
product order. No second source slice is imposed. -/
def graphDiscPiMarkedEvaluation (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (σ : W(P a) →L[ℝ] (ℝ × ℝ)) (evalA : σ.ker → F)
    (evalI : ∀ i : {i // i ≠ a}, W(P i.val) → F)
    (x : (graphDiscPiSlice P a σ).ker) (i : ι) : F :=
  let G := graphDiscPiSliceEquiv P a σ
  if h : i = a then evalA (G x).1 else evalI ⟨i, h⟩ ((G x).2 ⟨i, h⟩)

/-- The derivative reads the same active and inactive completed vectors
as the nonlinear first-mark evaluation. -/
def graphDiscPiMarkedEvaluationDerivative (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (σ : W(P a) →L[ℝ] (ℝ × ℝ)) (DA : σ.ker →L[ℝ] F)
    (DI : ∀ i : {i // i ≠ a}, W(P i.val) →L[ℝ] F) :
    (graphDiscPiSlice P a σ).ker →L[ℝ] (ι → F) :=
  let G := (graphDiscPiSliceEquiv P a σ).toContinuousLinearMap
  let LA := (ContinuousLinearMap.fst ℝ σ.ker ((i : {i // i ≠ a}) → W(P i.val))).comp G
  let LI := (ContinuousLinearMap.snd ℝ σ.ker ((i : {i // i ≠ a}) → W(P i.val))).comp G
  ContinuousLinearMap.pi fun i ↦
    if h : i = a then DA.comp LA
    else (DI ⟨i, h⟩).comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : {i // i ≠ a} ↦ W(P i.val)) ⟨i, h⟩).comp LI)

/-- The assembled derivative is the genuine derivative of the same
finite-product marked evaluation. -/
theorem graphDiscPiMarkedEvaluation_hasFDerivAt
    (P : ι → ℂ → Submodule ℝ E) (a : ι) (σ : W(P a) →L[ℝ] (ℝ × ℝ))
    (evalA : σ.ker → F) (evalI : ∀ i : {i // i ≠ a}, W(P i.val) → F)
    (DA : σ.ker →L[ℝ] F) (DI : ∀ i : {i // i ≠ a}, W(P i.val) →L[ℝ] F)
    (hA : HasFDerivAt evalA DA 0) (hI : ∀ i, HasFDerivAt (evalI i) (DI i) 0) :
    HasFDerivAt (graphDiscPiMarkedEvaluation P a σ evalA evalI)
      (graphDiscPiMarkedEvaluationDerivative P a σ DA DI) 0 := by
  let G := (graphDiscPiSliceEquiv P a σ).toContinuousLinearMap
  refine (hasFDerivAt_pi' (𝕜 := ℝ) (E := (graphDiscPiSlice P a σ).ker)
    (F' := fun _ : ι ↦ F)
    (Φ := graphDiscPiMarkedEvaluation P a σ evalA evalI)
    (Φ' := graphDiscPiMarkedEvaluationDerivative P a σ DA DI) (x := 0)).2 ?_
  intro i
  by_cases h : i = a
  · let L := (ContinuousLinearMap.fst ℝ σ.ker ((i : {i // i ≠ a}) → W(P i.val))).comp G
    have hd : HasFDerivAt evalA DA (L 0) := by simpa only [map_zero] using hA
    have hL : HasFDerivAt L L (0 : (graphDiscPiSlice P a σ).ker) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := (graphDiscPiSlice P a σ).ker)
        (F := σ.ker) (x := (0 : (graphDiscPiSlice P a σ).ker)) L
    have hc := HasFDerivAt.comp (𝕜 := ℝ) (E := (graphDiscPiSlice P a σ).ker)
      (F := σ.ker) (G := F) (f := L) (f' := L) (g := evalA) (g' := DA)
      (0 : (graphDiscPiSlice P a σ).ker) hd hL
    simpa [graphDiscPiMarkedEvaluation, graphDiscPiMarkedEvaluationDerivative, h, L, G, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.fst, ContinuousLinearMap.snd] using hc
  · let L := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : {i // i ≠ a} ↦ W(P i.val)) ⟨i, h⟩).comp
      ((ContinuousLinearMap.snd ℝ σ.ker ((i : {i // i ≠ a}) → W(P i.val))).comp G)
    have hd : HasFDerivAt (evalI ⟨i, h⟩) (DI ⟨i, h⟩) (L 0) := by
      simpa only [map_zero] using hI ⟨i, h⟩
    have hL : HasFDerivAt L L (0 : (graphDiscPiSlice P a σ).ker) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := (graphDiscPiSlice P a σ).ker)
        (F := W(P i)) (x := (0 : (graphDiscPiSlice P a σ).ker)) L
    have hc := HasFDerivAt.comp (𝕜 := ℝ) (E := (graphDiscPiSlice P a σ).ker)
      (F := W(P i)) (G := F) (f := L) (f' := L) (g := evalI ⟨i, h⟩) (g' := DI ⟨i, h⟩)
      (0 : (graphDiscPiSlice P a σ).ker) hd hL
    simpa [graphDiscPiMarkedEvaluation, graphDiscPiMarkedEvaluationDerivative, h, L, G, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.fst, ContinuousLinearMap.snd] using hc

/-- Independent original factor kernel vectors give every intrinsic
evaluation value on the same whole marked sliced kernel. -/
theorem graphDiscPiMarkedEvaluation_kernel_onto
    (P : ι → ℂ → Submodule ℝ E) (a : ι) (σ : W(P a) →L[ℝ] (ℝ × ℝ))
    (A : ∀ i, W(P i) →L[ℝ] Lp E p μ)
    (DA : σ.ker →L[ℝ] F) (DI : ∀ i : {i // i ≠ a}, W(P i.val) →L[ℝ] F)
    (hA : ∀ v, ∃ x : σ.ker, A a x.val = 0 ∧ DA x = v)
    (hI : ∀ (i : {i // i ≠ a}) v, ∃ x : W(P i.val), A i.val x = 0 ∧ DI i x = v) :
    ∀ v : ι → F, ∃ x : (graphDiscPiSlice P a σ).ker,
      graphDiscPiDerivative P A x.val = 0 ∧
        graphDiscPiMarkedEvaluationDerivative P a σ DA DI x = v := by
  intro v
  obtain ⟨xA, hxA, hvA⟩ := hA (v a)
  choose xI hxI hvI using fun i : {i // i ≠ a} ↦ hI i (v i.val)
  let G := graphDiscPiSliceEquiv P a σ
  let x := G.symm (xA, xI)
  have hx : G x = (xA, xI) := G.apply_symm_apply _
  refine ⟨x, (graphDiscPiDerivative_eq_zero P A x.val).2 ?_, ?_⟩
  · intro i
    by_cases h : i = a
    · subst i
      rw [← graphDiscPiSliceEquiv_active P a σ x]
      change A a (G x).1.val = 0
      rw [hx]
      exact hxA
    · rw [← graphDiscPiSliceEquiv_inactive P a σ x ⟨i, h⟩]
      change A i ((G x).2 ⟨i, h⟩) = 0
      rw [hx]
      exact hxI ⟨i, h⟩
  · funext i
    by_cases h : i = a
    · subst i
      unfold graphDiscPiMarkedEvaluationDerivative
      rw [ContinuousLinearMap.pi_apply, dite_eq_left rfl]
      change DA (G x).1 = v a
      rw [hx]
      exact hvA
    · unfold graphDiscPiMarkedEvaluationDerivative
      rw [ContinuousLinearMap.pi_apply, dite_eq_right h]
      change DI ⟨i, h⟩ ((G x).2 ⟨i, h⟩) = v i
      rw [hx]
      exact hvI ⟨i, h⟩

end JainFirst.NativeInterface.V2
