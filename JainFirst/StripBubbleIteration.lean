module

public import JainFirst.StripBubbleEnergy
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.WellFounded

/-!
# Finite iteration of energy-consuming bubble extraction

A single extraction step must exhibit its actual component and decrease the
remaining energy by at least that component's energy. A positive uniform gap
makes this relation well founded, at arbitrary initial energy. The finite chain
retains every component and its energy budget, and ends where no further step
exists. The native specialization obtains the gap from the actual strip data.

These are iteration theorems. They do not assume the existence of a complete
bubble tree, nor prove the analytic existence of a single extraction step.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.StripCompactness

/-- A finite sequence of extraction steps, recording every extracted component. -/
inductive ExtractionChain {X B : Type*} (R : X → B → X → Prop) : X → List B → X → Prop
  /-- A chain with no extracted components leaves the state unchanged. -/
  | nil (x : X) : ExtractionChain R x [] x
  /-- Record one extraction step followed by the remaining finite chain. -/
  | cons {x y z : X} {b : B} {bs : List B} :
      R x b y → ExtractionChain R y bs z → ExtractionChain R x (b :: bs) z

variable {X B : Type*} {R : X → B → X → Prop} {energy : X → ℝ} {cost : B → ℝ}

/-- A stepwise energy inequality adds along a finite extraction chain. -/
theorem ExtractionChain.energy_budget
    (hstep : ∀ x b y, R x b y → energy y + cost b ≤ energy x)
    {x y : X} {bs : List B} (h : ExtractionChain R x bs y) :
    energy y + (bs.map cost).sum ≤ energy x := by
  induction h with
  | nil => simp
  | @cons x y z b bs hxy htail ih =>
    have hs := hstep x b y hxy
    simpa only [List.map_cons, List.sum_cons] using (by linarith :
      energy z + (cost b + (bs.map cost).sum) ≤ energy x)

private theorem length_mul_gap_le_sum {δ : ℝ} (hgap : ∀ b, δ ≤ cost b) (bs : List B) :
    (bs.length : ℝ) * δ ≤ (bs.map cost).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    nlinarith [hgap b]

/-- Charging a positive cost to every step makes extraction well founded. The
natural rank is the remaining energy divided by the gap, rounded down. -/
theorem wellFounded_extraction_of_energy_gap {δ : ℝ} (hδ : 0 < δ)
    (hnonneg : ∀ x, 0 ≤ energy x) (hgap : ∀ b, δ ≤ cost b)
    (hstep : ∀ x b y, R x b y → energy y + cost b ≤ energy x) :
    WellFounded (fun y x ↦ ∃ b, R x b y) := by
  apply Subrelation.wf (r := fun y x ↦ ⌊energy y / δ⌋₊ < ⌊energy x / δ⌋₊)
    (q := fun y x ↦ ∃ b, R x b y) ?_
      (InvImage.wf (fun x ↦ ⌊energy x / δ⌋₊) Nat.lt_wfRel.wf)
  rintro y x ⟨b, hb⟩
  have hdec : energy y / δ + 1 ≤ energy x / δ := by
    rw [← div_self hδ.ne', ← add_div, div_le_div_iff_of_pos_right hδ]
    linarith [hstep x b y hb, hgap b]
  have hfloor := Nat.floor_mono hdec
  rw [Nat.floor_add_one (div_nonneg (hnonneg y) hδ.le)] at hfloor
  omega

/-- Arbitrary initial energy permits a finite terminal extraction chain. Its
length is at most the integer part of initial energy divided by the gap, and
the final residual energy plus all extracted energies stays within the budget.
The transition relation and its stepwise energy inequality are explicit inputs. -/
theorem exists_terminal_extraction_of_energy_gap {δ : ℝ} (hδ : 0 < δ)
    (hnonneg : ∀ x, 0 ≤ energy x) (hgap : ∀ b, δ ≤ cost b)
    (hstep : ∀ x b y, R x b y → energy y + cost b ≤ energy x) (x : X) :
    ∃ (bs : List B) (y : X), ExtractionChain R x bs y ∧
      (∀ b z, ¬ R y b z) ∧ energy y + (bs.map cost).sum ≤ energy x ∧
      bs.length ≤ ⌊energy x / δ⌋₊ := by
  classical
  have hwf := wellFounded_extraction_of_energy_gap hδ hnonneg hgap hstep
  have hterminal : ∀ x : X, ∃ (bs : List B) (y : X),
      ExtractionChain R x bs y ∧ ∀ b z, ¬ R y b z := by
    intro x
    induction x using hwf.induction with
    | h x ih =>
      by_cases ht : ∀ b z, ¬ R x b z
      · exact ⟨[], x, .nil x, ht⟩
      · push Not at ht
        obtain ⟨b, y, hxy⟩ := ht
        obtain ⟨bs, z, hc, hz⟩ := ih y ⟨b, hxy⟩
        exact ⟨b :: bs, z, .cons hxy hc, hz⟩
  obtain ⟨bs, y, hc, ht⟩ := hterminal x
  have hbudget := hc.energy_budget hstep
  refine ⟨bs, y, hc, ht, hbudget, ?_⟩
  apply (Nat.le_floor_iff (div_nonneg (hnonneg x) hδ.le)).2
  rw [le_div_iff₀ hδ]
  exact (length_mul_gap_le_sum hgap bs).trans (by linarith [hnonneg y])

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  {N : Fin 2 → Type} [∀ b, TopologicalSpace (N b)] [∀ b, CompactSpace (N b)]
  [∀ b, ChartedSpace H' (N b)] [∀ b, IsManifold I' ∞ (N b)]
  {j : (b : Fin 2) → N b → M} {form : SmoothTwoForm I M} {hω : form.IsNondegenerate}

/-- Native spheres at all strip times and fixed-structure discs on both labels
have a common positive cost, so any energy-accounted extraction procedure
terminates after finitely many actual components, with an explicit length bound.
Single-step geometric extraction and its energy inequality remain inputs. -/
theorem exists_terminal_bubble_extraction (D : Floer.StripData form)
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀)
    (hL : ∀ b, hω.IsLagrangianEmbedding I' (j b))
    {R : X → BubbleComponent D J₀ (fun b ↦ range (j b)) → X → Prop}
    (hnonneg : ∀ x, 0 ≤ energy x)
    (hstep : ∀ x b y, R x b y → energy y + b.energy ≤ energy x) :
    ∃ δ > 0, ∀ x : X, ∃ (bs : List (BubbleComponent D J₀ (fun b ↦ range (j b))))
      (y : X), ExtractionChain R x bs y ∧ (∀ b z, ¬ R y b z) ∧
        energy y + (bs.map BubbleComponent.energy).sum ≤ energy x ∧
        bs.length ≤ ⌊energy x / δ⌋₊ := by
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_bubble_energy_gap D hJ₀ hL
  exact ⟨δ, hδ, exists_terminal_extraction_of_energy_gap hδ hnonneg hgap hstep⟩

end JainFirst.StripCompactness
