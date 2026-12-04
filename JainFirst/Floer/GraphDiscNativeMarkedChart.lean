module

public import JainFirst.Floer.GraphDiscPiMarkedChart
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import all JainFirst.Floer.GraphDiscPiMarkedChart
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Open charts on the original finite-product completed zero slice

The exact native source decomposition is composed with one active
factor chart and the unsliced constant-factor charts.  Source membership
is retained explicitly in the original completed coordinates.  This
construction uses no chosen representatives or new source actions.
Geometric quotient targets and actual representatives are attached in
the graph-specific files.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]


variable (P : ι → ℂ → Submodule ℝ E) (a : ι)
  (σ : (RealCompactDiscW1p (p := p) (P a)) →L[ℝ] (ℝ × ℝ))
  (f : (i : ι) → (RealCompactDiscW1p (p := p) (P i)) → Lp E p (surfaceMeasure compactDiscNorm Floer.openDisc))

variable {A : Type} [TopologicalSpace A]
  {C : {i : ι // i ≠ a} → Type} [∀ i, TopologicalSpace (C i)]

/-- An actual source chart on the full completed slice, with one active
chart and each original inactive zero chart. -/
@[expose] def graphDiscNativeMarkedPiOpenChart (e : OpenPartialHomeomorph {x : σ.ker // f a x.val = 0} A)
    (g : ∀ i : {i : ι // i ≠ a}, OpenPartialHomeomorph {x : (RealCompactDiscW1p (p := p) (P i.val)) // f i.val x = 0} (C i)) :
    OpenPartialHomeomorph {x : (graphDiscPiSlice (p := p) P a σ).ker // graphDiscPiResidual (p := p) P f x.val = 0} (A × ((i : {i : ι // i ≠ a}) → C i)) :=
  (graphDiscPiSlicedZeroHomeomorph (p := p) P a σ f).toOpenPartialHomeomorph.trans (e.prod (OpenPartialHomeomorph.pi g))

/-- The chart evaluates the literal active and inactive completed
variables read by the native zero-space decomposition. -/
theorem graphDiscNativeMarkedPiOpenChart_apply (e : OpenPartialHomeomorph {x : σ.ker // f a x.val = 0} A)
    (g : ∀ i : {i : ι // i ≠ a}, OpenPartialHomeomorph {x : (RealCompactDiscW1p (p := p) (P i.val)) // f i.val x = 0} (C i)) (x : {x : (graphDiscPiSlice (p := p) P a σ).ker // graphDiscPiResidual (p := p) P f x.val = 0}) :
    graphDiscNativeMarkedPiOpenChart P a σ f e g x =
      (e (graphDiscPiSlicedZeroHomeomorph (p := p) P a σ f x).1, fun i ↦ g i ((graphDiscPiSlicedZeroHomeomorph (p := p) P a σ f x).2 i)) := rfl

/-- No extra source restriction appears beyond the individual
retained factor charts. -/
theorem graphDiscNativeMarkedPiOpenChart_mem_source (e : OpenPartialHomeomorph {x : σ.ker // f a x.val = 0} A)
    (g : ∀ i : {i : ι // i ≠ a}, OpenPartialHomeomorph {x : (RealCompactDiscW1p (p := p) (P i.val)) // f i.val x = 0} (C i)) (x : {x : (graphDiscPiSlice (p := p) P a σ).ker // graphDiscPiResidual (p := p) P f x.val = 0}) :
    x ∈ (graphDiscNativeMarkedPiOpenChart P a σ f e g).source ↔
      (graphDiscPiSlicedZeroHomeomorph (p := p) P a σ f x).1 ∈ e.source ∧ ∀ i, (graphDiscPiSlicedZeroHomeomorph (p := p) P a σ f x).2 i ∈ (g i).source := by
  change (True ∧ ((graphDiscPiSlicedZeroHomeomorph (p := p) P a σ f x).1 ∈ e.source ∧
    (graphDiscPiSlicedZeroHomeomorph (p := p) P a σ f x).2 ∈ Set.pi Set.univ (fun i ↦ (g i).source))) ↔ _
  simp only [true_and, Set.mem_pi, Set.mem_univ, forall_const]

/-- Original factor-neighbourhood source clauses become the literal
full native product-neighbourhood clause. -/
theorem graphDiscNativeMarkedPiOpenChart_source
    (U : (i : ι) → Set (RealCompactDiscW1p (p := p) (P i)))
    (e : OpenPartialHomeomorph {x : σ.ker // f a x.val = 0} A)
    (g : ∀ i : {i : ι // i ≠ a}, OpenPartialHomeomorph {x : (RealCompactDiscW1p (p := p) (P i.val)) // f i.val x = 0} (C i))
    (he : e.source = {x | x.val.val ∈ U a})
    (hg : ∀ i, (g i).source = {x | x.val ∈ U i.val}) :
    (graphDiscNativeMarkedPiOpenChart P a σ f e g).source =
      {x | ∀ i, graphDiscPiDomainEquiv (p := p) P x.val.val i ∈ U i} := by
  ext x
  rw [graphDiscNativeMarkedPiOpenChart_mem_source, he]
  simp only [hg, Set.mem_ofPred_eq]
  change ((graphDiscPiDomainEquiv (p := p) P x.val.val a ∈ U a) ∧
    ∀ i : {i : ι // i ≠ a}, graphDiscPiDomainEquiv (p := p) P x.val.val i.val ∈ U i.val) ↔ _
  constructor
  · rintro ⟨ha, hi⟩ i
    by_cases h : i = a
    · subst i
      exact ha
    · exact hi ⟨i, h⟩
  · intro h
    exact ⟨h a, fun i ↦ h i.val⟩

/-- The actual target is the product of the original factor targets. -/
theorem graphDiscNativeMarkedPiOpenChart_mem_target (e : OpenPartialHomeomorph {x : σ.ker // f a x.val = 0} A)
    (g : ∀ i : {i : ι // i ≠ a}, OpenPartialHomeomorph {x : (RealCompactDiscW1p (p := p) (P i.val)) // f i.val x = 0} (C i))
    (y : A × ((i : {i : ι // i ≠ a}) → C i)) :
    y ∈ (graphDiscNativeMarkedPiOpenChart P a σ f e g).target ↔
      y.1 ∈ e.target ∧ ∀ i, y.2 i ∈ (g i).target := by
  change ((y.1 ∈ e.target ∧ y.2 ∈ Set.pi Set.univ (fun i ↦ (g i).target)) ∧ True) ↔ _
  simp only [and_true, Set.mem_pi, Set.mem_univ, forall_const]

end JainFirst.NativeInterface.V2
