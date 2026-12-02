module

public import JainFirst.Unconditional.Polygon.Caps.Excision.AssemblyIndex
public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.CapDegreeFinal
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.LoopCover
public import JainFirst.Unconditional.Polygon.Capping.CappingArithmetic

/-!
# The index of the selected polygon operator (node `polygon-index`, the fixed-domain operator)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §12a, (12.2)–(12.3) (printed pp. 176–177): gluing the
linearized polygon operator `D_{S,u}` to orientation operators at the inputs gives an orientation operator at the
output, so `i(y₀) = index(D_{S,u}) + i(y₁) + ⋯ + i(y_d)`. Here the orientation operators are the cap operators of
node `cap-spaces`, the gluing formula is the linear gluing formula of node `linear-excision` together with the disc
index theorem of node `disc-index` (McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Theorem C.1.10), and the
indices of the caps modulo two are the degrees of the generators by node `cap-degree` (Seidel, Lemma 11.11).

At every selected centre `(a, d₀, x, z, u)`, for the fixed-domain derivative `M.centreDerivative` of a selected local
model `M`:

* `exists_matchedCapPaths`: cap paths matched to the brane orientations exist at the output and at every input;
* **`centreDerivative_index_add_caps`** (the integer formula relative to caps, Seidel (12.3)): for every family of
  cap paths and every cut,
  `ind D + (ind C_out + Σ_j ind C_in(j)) = |Dart E| + μ(glued loop)`;
* **`centreDerivative_index_mod_two`** (the parity, Seidel (12.2) modulo two):
  `(ind D : ZMod 2) = Σ_j deg (x j) - deg z`;
* **`SelectedNativeChart.centreParity`**: every shared selected native chart has the centre parity (package C3 of
  `Centre/SelectedCover.lean`).

The domain parameters (`index A = index fixed + n - 2`) are part of `PolygonChart.RealizedExceptParity`
(`Regular/ExceptParity.lean`), and the translation quotient of a strip (`StripIndexRealization`) is part of
`PairRegularityAcceptance` for the selected pairs (`Spec/SelectedPair.lean`); neither is repeated here.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.Unconditional.Polygon.Caps.Degree
  JainFirst.Unconditional.Polygon.Centre JainFirst.DiscSobolev

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

/-- **Matched cap paths exist**: an output cap path and one input cap path for every input end, each matched to the
brane orientations. -/
theorem exists_matchedCapPaths (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∃ γ : SelectedCapPaths M, OutputBraneCompatible M γ.out ∧
      ∀ j : Fin n, InputBraneCompatible M j.succ (γ.inp j) := by
  obtain ⟨γo, ho⟩ := exists_outputBraneCompatible M
  choose γi hi using fun j : Fin n ↦ exists_inputBraneCompatible M j.succ
  exact ⟨⟨γo, γi⟩, ho, hi⟩

/-- **The integer index formula relative to caps** (Seidel (12.3)): the index of the fixed-domain derivative at the
centre plus the indices of the output and input caps is the rank plus the Maslov index of the glued loop. -/
theorem centreDerivative_index_add_caps (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ}
    (γ : SelectedCapPaths M) (c : ExcisionCut M L) :
    M.centreDerivative.index + ((selectedOutputCapOperator M L γ.out).index +
      ∑ j : Fin n, (selectedInputCapOperator M j.succ L (γ.inp j)).index) =
      (Fintype.card Dt : ℤ) + (excisionLoop M γ c).maslovIndex := by
  rw [excision_index_centre M γ c, (excisionOperator_isFredholm_index M γ c).2]

/-- **The parity of the fixed-domain polygon index** (Seidel (12.2) modulo two): the index of the fixed-domain
derivative at the centre is congruent modulo two to the sum of the degrees of the input generators minus the degree
of the output generator. -/
theorem centreDerivative_index_mod_two (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    (M.centreDerivative.index : ZMod 2) =
      (∑ j : Fin n, (selectedGeometry G φ a).degree (X j.castSucc) (X j.succ) (x j)) -
        (selectedGeometry G φ a).degree (X 0) (X (Fin.last n)) z := by
  obtain ⟨γ, hout, hin⟩ := exists_matchedCapPaths M
  obtain ⟨L, hL₀⟩ := exists_excisionCut M
  obtain ⟨c⟩ := hL₀ L le_rfl
  have hL : 3 ≤ L := by linarith [c.five_lt_L]
  refine fixedIndex_parity_of_capping M.centreDerivative.index
    (fun j : Fin n ↦ (selectedInputCapOperator M j.succ L (γ.inp j)).index)
    (selectedOutputCapOperator M L γ.out).index (Fintype.card Dt : ℤ) (excisionLoop M γ c).maslovIndex
    _ _ ?_ (fun j ↦ selectedInputCap_index_mod_two M j hL (γ.inp j) (hin j)) ?_
    (excisionLoop_maslov_even M γ c hout hin)
  · have h := centreDerivative_index_add_caps M γ c
    linarith
  · rw [Int.cast_natCast]
    exact selectedOutputCap_index_mod_two M hL γ.out hout

/-- **Every shared selected native chart has the centre parity** (package C3): the fixed-domain index of the chart at
its centre is congruent modulo two to the chord degree difference of the centre. -/
theorem _root_.JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.centreParity
    (c : SelectedNativeChart G φ a hn X d₀ x z u) : c.CentreParity :=
  centreDerivative_index_mod_two c.model

end JainFirst.Unconditional.Polygon.Index
