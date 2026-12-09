module

public import JainFirst.Unconditional.Polygon.Caps.SelectedCapNeck
public import JainFirst.Native.StripAnalysis.StripPiFredholm
public import JainFirst.Native.BlockF2FibreTransport

/-!
# Shared parameters of the excision (node `linear-excision`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the linear gluing formula (11.9)
(printed pp. 154–156), applied to all ends at once as in (12.3) and proved by excision: the broken
problem (polygon `D₁` ⊕ caps `D₂`) and the glued problem (closed disc `D₃` ⊕ full strips `D₄`) are
compared through the rotation of `ExcisionMaps`.

This module fixes the data shared by the two halves of the excision:

* `SelectedCapPaths M`: one cap path for the output end (reversed convention, the paths admitted by
  `selectedOutputCapOperator`) and one for every input end `j.succ` (the paths admitted by
  `selectedInputCapOperator`);
* `ExcisionCut M L`: the cutting depths `ρ k` of the ends, `selectedDeepDepth M k + 1 < ρ k` and
  `ρ k + 1 < L`, and `exists_excisionCut` (every large `L` admits a cut);
* the broken cap problem `capSourceSpace` (`X₂`), `capTargetSpace` (`Y₂`), `capOperator₂` (`D₂`):
  `capOperator₂_isFredholm` and `capOperator₂_index` (the sum of the cap indices);
* the full strips `stripSourceSpace` (`X₄`), `stripTargetSpace` (`Y₄`), `stripOperator₄` (`D₄`),
  the constant model `∂_s + J_k ∂_t` of every end in the polygon's end coordinates:
  `stripOperator₄_isFredholm`, `stripOperator₄_index` (`= 0`, from `EndFrameModel.const_invertible`).
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Capping
  JainFirst.Unconditional.Polygon.Caps
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "δ⋆" => selectedWeight G φ

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

/-! ### Cap paths and cuts -/

/-- **The cap paths of the excision**: the output cap path (from the upper to the lower plane of
end `0`, the paths admitted by `selectedOutputCapOperator`) and one input cap path for every input
end `j.succ` (from the lower to the upper plane, the paths admitted by `selectedInputCapOperator`). -/
structure SelectedCapPaths (M : SelectedLocalModel G φ a hn X d₀ x z u) where
  /-- The output cap path. -/
  out : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
    (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane
  /-- The input cap path of end `j.succ`. -/
  inp : ∀ j : Fin n, CapPath (selectedEndModel M j.succ).c.form
    (selectedEndModel M j.succ).c.complexStructure (selectedEndModel M j.succ).c.lowerPlane
    (selectedEndModel M j.succ).c.upperPlane

/-- **The cut of the excision at cap depth `L`**: end `k` is cut at depth `ρ k`, strictly beyond
the depth `selectedDeepDepth M k + 1` from which the deep operator is the constant model, and the
window `[ρ k, ρ k + 1]` of the rotation lies strictly inside the cap's neck `dep < L`. -/
structure ExcisionCut (M : SelectedLocalModel G φ a hn X d₀ x z u) (L : ℝ) where
  /-- The cutting depth of end `k`. -/
  ρ : Fin (n + 1) → ℝ
  /-- The cut lies beyond the constant region of the deep operator. -/
  deep : ∀ k, selectedDeepDepth M k + 1 < ρ k
  /-- The rotation window lies inside the cap neck. -/
  cap : ∀ k, ρ k + 1 < L

/-- The threshold for the cap depth beyond which the standard cut `ρ k = selectedDeepDepth M k + 2`
is admissible. -/
@[expose] def excisionThreshold (M : SelectedLocalModel G φ a hn X d₀ x z u) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (selectedDeepDepth M) + 4

/-- **The standard cut** `ρ k = selectedDeepDepth M k + 2` at every cap depth `L` beyond
`excisionThreshold M`. -/
@[expose] def standardCut (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ}
    (hL : excisionThreshold M ≤ L) : ExcisionCut M L where
  ρ k := selectedDeepDepth M k + 2
  deep _ := by linarith
  cap k := by
    have hk := Finset.le_sup' (selectedDeepDepth M) (Finset.mem_univ k)
    unfold excisionThreshold at hL
    linarith

/-- **Every large cap depth admits a cut.** -/
theorem exists_excisionCut (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, Nonempty (ExcisionCut M L) :=
  ⟨excisionThreshold M, fun _ hL ↦ ⟨standardCut M hL⟩⟩

namespace ExcisionCut

variable {M : SelectedLocalModel G φ a hn X d₀ x z u} {L : ℝ} (c : ExcisionCut M L)

/-- The cut lies beyond `start + 4` of the end model. -/
theorem start_add_four_lt (k : Fin (n + 1)) : (selectedEndModel M k).start + 4 < c.ρ k := by
  have h := selectedDeep_start_add_four_le M k (le_refl (selectedDeepDepth M k + 1))
  linarith [c.deep k]

/-- The cut depth is larger than `4`. -/
theorem four_lt (k : Fin (n + 1)) : 4 < c.ρ k := by
  linarith [c.start_add_four_lt k, (selectedEndModel M k).start_nonneg]

/-- The cap depth of a cut is larger than `5`. -/
theorem five_lt_L (c : ExcisionCut M L) : 5 < L := by
  linarith [c.four_lt 0, c.cap 0]

theorem L_nonneg (c : ExcisionCut M L) : 0 ≤ L := by linarith [c.five_lt_L]

end ExcisionCut

/-! ### The broken cap problem `D₂ : X₂ → Y₂` -/

section Generic

set_option backward.isDefEq.respectTransparency true in
/-- A product of two Fredholm operators is Fredholm, of index the sum of the indices. -/
theorem fredholm_index_prodMap {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {T : E₁ →L[ℝ] F₁} {S : E₂ →L[ℝ] F₂}
    (hT : T.IsFredholm) (hS : S.IsFredholm) :
    (T.prodMap S).IsFredholm ∧ (T.prodMap S).index = T.index + S.index := by
  have := hT.finite_ker
  have := hT.finite_coker
  have := hS.finite_ker
  have := hS.finite_coker
  exact ⟨hT.prodMap hS, ContinuousLinearMap.index_prodMap T S⟩

end Generic

section Caps

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) (L : ℝ) (γ : SelectedCapPaths M)

/-- **`X₂`**: the output cap space times the product of the input cap spaces. -/
abbrev capSourceSpace : Type :=
  selectedOutputCapW M L γ.out × ∀ j : Fin n, selectedInputCapW M j.succ L (γ.inp j)

/-- **`Y₂`**: the output cap target times the product of the input cap targets. -/
abbrev capTargetSpace : Type :=
  selectedOutputCapY M L × ∀ j : Fin n, selectedInputCapY M j.succ L

/-- **`D₂`**: the product of the literal cap operators. -/
@[expose] def capOperator₂ : capSourceSpace M L γ →L[ℝ] capTargetSpace M L :=
  (selectedOutputCapOperator M L γ.out).prodMap
    (ContinuousLinearMap.piMap fun j : Fin n ↦ selectedInputCapOperator M j.succ L (γ.inp j))

theorem capOperator₂_apply (v : capSourceSpace M L γ) :
    capOperator₂ M L γ v = (selectedOutputCapOperator M L γ.out v.1,
      fun j ↦ selectedInputCapOperator M j.succ L (γ.inp j) (v.2 j)) := rfl

/-- **`D₂` is Fredholm, of index the sum of the cap indices** (Seidel §11g; node `cap-fredholm`). -/
theorem capOperator₂_isFredholm_index (hL : 0 ≤ L) :
    (capOperator₂ M L γ).IsFredholm ∧
      (capOperator₂ M L γ).index = (selectedOutputCapOperator M L γ.out).index +
        ∑ j : Fin n, (selectedInputCapOperator M j.succ L (γ.inp j)).index := by
  have hO := selectedOutputCapOperator_isFredholm M hL γ.out
  obtain ⟨hP, hPi⟩ := fredholm_index_piMap
    (fun j : Fin n ↦ selectedInputCapOperator M j.succ L (γ.inp j))
    (fun j ↦ selectedInputCapOperator_isFredholm M j.succ hL (γ.inp j))
  obtain ⟨h₁, h₂⟩ := fredholm_index_prodMap (T := selectedOutputCapOperator M L γ.out)
    (E₂ := ∀ j : Fin n, selectedInputCapW M j.succ L (γ.inp j))
    (F₂ := ∀ j : Fin n, selectedInputCapY M j.succ L)
    (S := ContinuousLinearMap.piMap fun j : Fin n ↦ selectedInputCapOperator M j.succ L (γ.inp j))
    hO (by exact hP)
  exact ⟨h₁, h₂.trans (by rw [hPi])⟩

theorem capOperator₂_isFredholm (hL : 0 ≤ L) : (capOperator₂ M L γ).IsFredholm :=
  (capOperator₂_isFredholm_index M L γ hL).1

theorem capOperator₂_index (hL : 0 ≤ L) :
    (capOperator₂ M L γ).index = (selectedOutputCapOperator M L γ.out).index +
      ∑ j : Fin n, (selectedInputCapOperator M j.succ L (γ.inp j)).index :=
  (capOperator₂_isFredholm_index M L γ hL).2

theorem capSourceSpace_completeSpace : CompleteSpace (capSourceSpace M L γ) := inferInstance

theorem capTargetSpace_completeSpace : CompleteSpace (capTargetSpace M L) := inferInstance

end Caps

/-! ### The full strips `D₄ : X₄ → Y₄` -/

/-- The weighted strip completion is complete (closed span in a complete `Lp`). -/
instance stripW1p_completeSpace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (δ : ℝ) (P : Bool → ℝ → Submodule ℝ E) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (StripW1p δ P p) :=
  Submodule.topologicalClosure.completeSpace _

section Strips

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- **`X₄`**: one full weighted strip per end, with the constant end planes of the end model, in
the polygon's end coordinates `(s, t)` (the output end included). -/
abbrev stripSourceSpace : Type :=
  ∀ k : Fin (n + 1), StripW1p (δ⋆) (selectedEndModel M k).c.planes 4

/-- **`Y₄`**: the `L⁴` strip targets. -/
abbrev stripTargetSpace (_M : SelectedLocalModel G φ a hn X d₀ x z u) : Type :=
  Fin (n + 1) → StripLp (E := Fibre) 4

/-- **`D₄`**: the constant model `∂_s + J_k ∂_t` on every strip, `J_k = (selectedEndModel M k).c.principal 0`. -/
@[expose] def stripOperator₄ : stripSourceSpace M →L[ℝ] stripTargetSpace M :=
  ContinuousLinearMap.piMap fun k : Fin (n + 1) ↦
    stripConstantPrincipal ((selectedEndModel M k).c.principal 0) (δ⋆)
      (selectedEndModel M k).c.planes 4

theorem stripOperator₄_apply (w : stripSourceSpace M) (k : Fin (n + 1)) :
    stripOperator₄ M w k = stripConstantPrincipal ((selectedEndModel M k).c.principal 0) (δ⋆)
      (selectedEndModel M k).c.planes 4 (w k) := rfl

/-- **`D₄` is invertible** (each factor is, `EndFrameModel.const_invertible`). -/
theorem stripOperator₄_isInvertible : (stripOperator₄ M).IsInvertible := by
  have h : ∀ k : Fin (n + 1), ∃ e : StripW1p (δ⋆) (selectedEndModel M k).c.planes 4 ≃L[ℝ]
      StripLp (E := Fibre) 4, (e : StripW1p (δ⋆) (selectedEndModel M k).c.planes 4 →L[ℝ]
        StripLp (E := Fibre) 4) = stripConstantPrincipal ((selectedEndModel M k).c.principal 0)
          (δ⋆) (selectedEndModel M k).c.planes 4 :=
    fun k ↦ (selectedEndModel M k).const_invertible
  choose e he using h
  refine ⟨ContinuousLinearEquiv.piCongrRight e, ?_⟩
  ext1 w
  funext k
  change e k (w k) = stripConstantPrincipal ((selectedEndModel M k).c.principal 0) (δ⋆)
    (selectedEndModel M k).c.planes 4 (w k)
  rw [← he k]
  rfl

/-- **`D₄` is Fredholm of index `0`.** -/
theorem stripOperator₄_isFredholm_index :
    (stripOperator₄ M).IsFredholm ∧ (stripOperator₄ M).index = 0 := by
  obtain ⟨hF, hB⟩ :=
    ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp (stripOperator₄_isInvertible M)
  exact ⟨hF, ContinuousLinearMap.index_eq_zero_of_bijective _ hB⟩

theorem stripOperator₄_isFredholm : (stripOperator₄ M).IsFredholm :=
  (stripOperator₄_isFredholm_index M).1

theorem stripOperator₄_index : (stripOperator₄ M).index = 0 :=
  (stripOperator₄_isFredholm_index M).2

theorem stripSourceSpace_completeSpace : CompleteSpace (stripSourceSpace M) := inferInstance

theorem stripTargetSpace_completeSpace : CompleteSpace (stripTargetSpace M) := inferInstance

end Strips

end JainFirst.Unconditional.Polygon.Caps.Excision
