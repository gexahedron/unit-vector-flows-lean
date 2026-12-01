module

public import JainFirst.Unconditional.Polygon.Caps.Excision.Assembly
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscCommutators

/-!
# The linear gluing formula LE-5 (node `linear-excision`, assembly)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9) (printed
pp. 154–156), applied to all ends at once as in (12.3), proved by excision (`index_add_of_excision` of
`Caps/ExcisionAlgebra.lean` with the structures `excisionSourceMaps`, `excisionTargetMaps`): the index of the
selected deep polygon operator plus the indices of the cap operators is the index of the glued closed-disc
operator of McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Theorem C.1.10.

* the disc commutator hypotheses with the structure fields: `excisionCommutator₁₃`, `excisionCommutator₂₃`;
* **LE-5**: `excision_index`, `excision_index_centre` (left side `M.centreDerivative.index`, via `selectedDeep_spec`),
  `excision_index_maslov` (right side `rk + μ(excisionLoop M γ c)`, via `excisionOperator_isFredholm_index`).

The hypothesis `0 ≤ L` of the accepted statements is not needed: it follows from `c : ExcisionCut M L`
(`ExcisionCut.L_nonneg`).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre JainFirst.DiscSobolev

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (γ : SelectedCapPaths M)
  (c : ExcisionCut M L)

/-! ### The disc commutators with the structure fields -/

/-- **Commutator `(1,3)`** of `index_add_of_excision` (disc Rellich). -/
theorem excisionCommutator₁₃ :
    IsCompactOperator ⇑((excisionTargetMaps M γ c).a₁₃.comp (selectedDeepOperator M) -
      (excisionOperator M γ c).comp (excisionSourceMaps M γ c).a₁₃) :=
  discCommutator₁₃_isCompact M γ c

/-- **Commutator `(2,3)`** of `index_add_of_excision` (disc Rellich). -/
theorem excisionCommutator₂₃ :
    IsCompactOperator ⇑((excisionTargetMaps M γ c).a₂₃.comp (capOperator₂ M L γ) -
      (excisionOperator M γ c).comp (excisionSourceMaps M γ c).a₂₃) :=
  discCommutator₂₃_isCompact M γ c

/-! ### LE-5 -/

/-- **LE-5, the linear gluing formula** (Seidel (11.9), all ends at once as in (12.3)): the index of the
selected deep polygon operator plus the indices of the output and input cap operators is the index of the
glued closed-disc operator. -/
theorem excision_index :
    (selectedDeepOperator M).index + ((selectedOutputCapOperator M L γ.out).index +
      ∑ j : Fin n, (selectedInputCapOperator M j.succ L (γ.inp j)).index) =
      (excisionOperator M γ c).index := by
  obtain ⟨-, -, h⟩ := index_add_of_excision (excisionSourceMaps M γ c) (excisionTargetMaps M γ c)
    (selectedDeepOperator M) (capOperator₂ M L γ) (excisionOperator M γ c) (stripOperator₄ M)
    (excisionOperator_isFredholm_index M γ c).1 (stripOperator₄_isFredholm_index M).1
    (excisionCommutator₁₃ M γ c) (excisionCommutator₂₃ M γ c) (excisionCommutator₁₄ M γ c)
    (excisionCommutator₂₄ M γ c)
  rw [← capOperator₂_index M L γ c.L_nonneg, h, (stripOperator₄_isFredholm_index M).2, add_zero]

/-- **LE-5 for the centre derivative** (`selectedDeep_spec`: the deep operator has the index of
`M.centreDerivative`). -/
theorem excision_index_centre :
    M.centreDerivative.index + ((selectedOutputCapOperator M L γ.out).index +
      ∑ j : Fin n, (selectedInputCapOperator M j.succ L (γ.inp j)).index) =
      (excisionOperator M γ c).index := by
  rw [← (selectedDeep_spec M).2.1]
  exact excision_index M γ c

/-- **LE-5 with the Maslov index** (McDuff–Salamon Theorem C.1.10 for the glued loop). -/
theorem excision_index_maslov :
    (selectedDeepOperator M).index + ((selectedOutputCapOperator M L γ.out).index +
      ∑ j : Fin n, (selectedInputCapOperator M j.succ L (γ.inp j)).index) =
      (Fintype.card (Dart Eg) : ℤ) + (excisionLoop M γ c).maslovIndex := by
  rw [excision_index M γ c, (excisionOperator_isFredholm_index M γ c).2]

end JainFirst.Unconditional.Polygon.Caps.Excision
