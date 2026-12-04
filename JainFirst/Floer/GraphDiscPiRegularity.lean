module

public import JainFirst.Floer.GraphDiscPiSection
public import TauCeti.Analysis.Fredholm.Criteria
public import Mathlib.LinearAlgebra.Dimension.Constructions
import all JainFirst.Floer.GraphDiscPiSection
import all JainFirst.Floer.GraphDiscPiDomain

/-!
# Full Fredholm operators on the original finite graph-disc completion

The derivative is obtained by differentiating the already constructed
nonlinear residual. Its source equivalence acts on the original three
raw derivative slots and its target equivalence acts on actual Lp
functions. The index is the sum of the factor indices.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped BigOperators ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

section PiMap

variable {ι : Type} [Fintype ι] {X Y : ι → Type}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- The kernel of the actual block operator is exactly the product of
the factor kernels. -/
def graphDiscPiMapKernelEquiv (a : ∀ i, X i →L[ℝ] Y i) :
    (ContinuousLinearMap.piMap a).ker ≃ₗ[ℝ] ∀ i, (a i).ker where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun x := ⟨fun i ↦ (x i).val, funext fun i ↦ (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
/-- Surjectivity uses a preimage in every actual factor. -/
theorem graphDiscPiMap_surjective (a : ∀ i, X i →L[ℝ] Y i)
    (ha : ∀ i, Surjective (a i)) : Surjective (ContinuousLinearMap.piMap a) := by
  intro y
  choose x hx using fun i ↦ ha i (y i)
  exact ⟨x, funext hx⟩

variable [∀ i, CompleteSpace (X i)] [∀ i, CompleteSpace (Y i)]

/-- A finite family of onto Fredholm operators gives the actual onto
Fredholm block operator, with the sum of the original indices. -/
theorem graphDiscPiMap_regular (a : ∀ i, X i →L[ℝ] Y i)
    (ha : ∀ i, (a i).IsFredholm) (hS : ∀ i, Surjective (a i)) :
    (ContinuousLinearMap.piMap a).IsFredholm ∧
      (ContinuousLinearMap.piMap a).index = ∑ i, (a i).index ∧
      Surjective (ContinuousLinearMap.piMap a) := by
  let : ∀ i, FiniteDimensional ℝ (a i).ker := fun i ↦ (ha i).finite_ker
  let e := graphDiscPiMapKernelEquiv a
  let : FiniteDimensional ℝ (ContinuousLinearMap.piMap a).ker := e.symm.finiteDimensional
  have hs := graphDiscPiMap_surjective a hS
  refine ⟨ContinuousLinearMap.IsFredholm.of_surjective hs, ?_, hs⟩
  rw [ContinuousLinearMap.index_of_surjective _ hs, e.finrank_eq,
    Module.finrank_pi_fintype, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (ContinuousLinearMap.index_of_surjective (a i) (hS i)).symm

end PiMap

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

variable (P : ι → ℂ → Submodule ℝ E)

/-- The full derivative on the literal original graph source and target. -/
def graphDiscPiDerivative (a : ∀ i, W(P i) →L[ℝ] Lp E p μ) :
    W(graphDiscPiPlanes P) →L[ℝ] Lp (ι → E) p μ :=
  (graphDiscPiLpEquiv (ι := ι) (E := E) (p := p) μ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.piMap a).comp (graphDiscPiDomainEquiv (p := p) P).toContinuousLinearMap)

/-- Differentiate the very same nonlinear residual and its retained
source and target coordinate maps. -/
theorem graphDiscPiResidual_hasFDerivAt
    {f : ∀ i, W(P i) → Lp E p μ}
    {a : ∀ i, W(P i) →L[ℝ] Lp E p μ} {x : W(graphDiscPiPlanes P)}
    (ha : ∀ i, HasFDerivAt (f i) (a i) (graphDiscPiDomainEquiv (p := p) P x i)) :
    HasFDerivAt (graphDiscPiResidual P f) (graphDiscPiDerivative P a) x := by
  let G := graphDiscPiDomainEquiv (p := p) P
  have hd : HasFDerivAt (fun y : ∀ i, W(P i) ↦ fun i ↦ f i (y i))
      (ContinuousLinearMap.piMap a) (G x) := by
    apply hasFDerivAt_pi.2
    intro i
    exact (ha i).comp (G x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i ↦ W(P i)) i).hasFDerivAt
  exact (graphDiscPiLpEquiv (ι := ι) (E := E) (p := p) μ).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hd.comp x G.toContinuousLinearMap.hasFDerivAt)

variable [CompleteSpace E]

/-- Full graph-product regularity in the original Sobolev and Lp carriers. -/
theorem graphDiscPiDerivative_regular (a : ∀ i, W(P i) →L[ℝ] Lp E p μ)
    (ha : ∀ i, (a i).IsFredholm) (hS : ∀ i, Surjective (a i)) :
    (graphDiscPiDerivative P a).IsFredholm ∧
      (graphDiscPiDerivative P a).index = ∑ i, (a i).index ∧
      Surjective (graphDiscPiDerivative P a) := by
  let G := graphDiscPiDomainEquiv (p := p) P
  let H := graphDiscPiLpEquiv (ι := ι) (E := E) (p := p) μ
  let : ∀ i, CompleteSpace W(P i) := fun i ↦
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨hf, hi, hs⟩ := graphDiscPiMap_regular a ha hS
  refine ⟨(hf.comp_equiv G).equiv_comp H.symm, ?_,
    H.symm.surjective.comp (hs.comp G.surjective)⟩
  change (H.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.piMap a).comp G.toContinuousLinearMap)).index = _
  rw [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]
  exact hi

end JainFirst.NativeInterface.V2
