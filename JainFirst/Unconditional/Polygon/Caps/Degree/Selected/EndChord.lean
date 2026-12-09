module

public import JainFirst.Unconditional.Polygon.Caps.CapOrientation

/-!
# The chosen end chord is the end chord of the generators (node `cap-degree`, CD-1)

Lemma 2 of C3 (`selectedEndModel_spec`) chooses at every end `i` of the selected centre a chart `ψ` and a chord `g`
(`selectedEndChart M i`, `selectedEndChord M i`). The last three components of its per-end clause (base edits E1–E3)
say that the chord is the end chord of the generators, that the constant end model is invertible on an interval
`|ν| < ε` with `δ⋆ < ε`, and that the source frame of the end model is the fibre derivative of the end chart tube.

* **`selectedEndChord_endPaths`** (CD-1): `(selectedGeometry G φ a).endPaths X x z i = (selectedEndChord M i).val`;
* `selectedEndModel_invertible_interval`: the interval of invertibility of the constant end model (input of Floer's
  strip index theorem, Seidel Lemma 11.9);
* `selectedEndModel_C_eq`: the source frame `C` of the end model (input of the Maslov parity of the glued loop, CD-5).
-/

public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis JainFirst.Analysis
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)

/-- The three components of the per-end clause of `selectedEndModel_spec` appended by the base edits E1–E3, for the
chosen chart `selectedEndChart M i` and chord `selectedEndChord M i`. -/
theorem selectedEndChord_spec_ext (M : SelectedLocalModel G φ a hn X d₀ x z u) (i : Fin (n + 1)) :
    (selectedGeometry G φ a).endPaths X x z i = (selectedEndChord M i).val ∧
      (∃ ε > selectedWeight G φ, ∀ ν : ℝ, |ν| < ε →
        (Native.Slice.Block.stripConstantPrincipal ((selectedEndModel M i).c.principal 0) ν
          (selectedEndModel M i).c.planes 4).IsInvertible) ∧
      (selectedEndModel M i).C = fun q ↦ chartFibreFDeriv
        (polygonEndChartTube (FloerGeometry.stripDataAtEnd (Base) X i) (selectedEndChart M i)
          (StripLikeEnd.toFun (AffineEndRadii.chart (harmonicAffineEndRadii d₀.val hn) i))
          (M.A.tube G φ (FloerGeometry.sideLabels X))) q 0 := by
  obtain ⟨-, -, -, -, -, -, h₇, h₈, h₉⟩ :=
    Classical.choose_spec (Classical.choose_spec ((selectedEndModel_spec M).2.1 i))
  exact ⟨h₇, h₈, h₉⟩

/-- **CD-1: the chosen end chord is the end chord of the generators.** -/
theorem selectedEndChord_endPaths (M : SelectedLocalModel G φ a hn X d₀ x z u) (i : Fin (n + 1)) :
    (selectedGeometry G φ a).endPaths X x z i = (selectedEndChord M i).val :=
  (selectedEndChord_spec_ext M i).1

/-- **The constant end model is invertible on an interval around the selected weight.** -/
theorem selectedEndModel_invertible_interval (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (i : Fin (n + 1)) :
    ∃ ε > selectedWeight G φ, ∀ ν : ℝ, |ν| < ε →
      (Native.Slice.Block.stripConstantPrincipal ((selectedEndModel M i).c.principal 0) ν
        (selectedEndModel M i).c.planes 4).IsInvertible :=
  (selectedEndChord_spec_ext M i).2.1

/-- **The source frame of the end model is the fibre derivative of the end chart tube.** -/
theorem selectedEndModel_C_eq (M : SelectedLocalModel G φ a hn X d₀ x z u) (i : Fin (n + 1)) :
    (selectedEndModel M i).C = fun q ↦ chartFibreFDeriv
      (polygonEndChartTube (FloerGeometry.stripDataAtEnd (Base) X i) (selectedEndChart M i)
        (StripLikeEnd.toFun (AffineEndRadii.chart (harmonicAffineEndRadii d₀.val hn) i))
        (M.A.tube G φ (FloerGeometry.sideLabels X))) q 0 :=
  (selectedEndChord_spec_ext M i).2.2

end JainFirst.Unconditional.Polygon.Caps.Degree
