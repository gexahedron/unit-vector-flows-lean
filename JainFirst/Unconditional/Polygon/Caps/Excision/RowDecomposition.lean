module

public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedLoop

/-!
# The three coefficients of the literal deep row (node `linear-excision`, LE-2)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9): the glued operator is the
polygon operator conjugated by the complex trivialization. The literal row of
`selectedDeepOperator M` (`selectedDeepRow M`) acts on the weighted jet `(a, b, c)`
(value, `∂_f`, `∂_{if}`) as `rowA a + rowB b + rowC c`. This module reads the three coefficients:

* `selectedDeepRow_decomp`;
* body (`∀ k, dep_k ≤ a_k`): `rowA = Bc`, `rowB = −Jc`, `rowC = 1` (`excisionRow_body`, from
  `selectedReplacementRow_apply`);
* deep (`start_k < depth`, open strip, through the LITERAL frames `T`, `Ti`, `C` and the deep symbol
  `sym'`): `rowB = Ti C`, `rowC = Ti (jetPrincipal sym') C`, `rowA v = Ti (sym' (SFJ C (v, 0, 0)))`
  (`excisionRow_deep`, from the deep identity of `selectedDeep_spec`);
* `chartCoordinate_mem_openStrip`, `excisionRow_deep_at`: the same read at an open-disc point `w`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre
open JainFirst.Native.Slice.Block (stripFibreJetField)

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "Point" => (ℝ × ℝ)
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- The value coefficient `rowA` of the literal deep row. -/
@[expose] def excisionRowA (w : ℂ) : Fibre →L[ℝ] Fibre :=
  selectedDeepRow M w ∘L ContinuousLinearMap.inl ℝ Fibre (Fibre × Fibre)

/-- The `∂_f` coefficient `rowB` of the literal deep row. -/
@[expose] def excisionRowB (w : ℂ) : Fibre →L[ℝ] Fibre :=
  selectedDeepRow M w ∘L (ContinuousLinearMap.inr ℝ Fibre (Fibre × Fibre) ∘L
    ContinuousLinearMap.inl ℝ Fibre Fibre)

/-- The `∂_{if}` coefficient `rowC` of the literal deep row. -/
@[expose] def excisionRowC (w : ℂ) : Fibre →L[ℝ] Fibre :=
  selectedDeepRow M w ∘L (ContinuousLinearMap.inr ℝ Fibre (Fibre × Fibre) ∘L
    ContinuousLinearMap.inr ℝ Fibre Fibre)

theorem excisionRowA_apply (w : ℂ) (v : Fibre) : excisionRowA M w v = selectedDeepRow M w (v, 0, 0) :=
  rfl

theorem excisionRowB_apply (w : ℂ) (v : Fibre) : excisionRowB M w v = selectedDeepRow M w (0, v, 0) :=
  rfl

theorem excisionRowC_apply (w : ℂ) (v : Fibre) : excisionRowC M w v = selectedDeepRow M w (0, 0, v) :=
  rfl

/-- **The decomposition of the literal row.** -/
theorem selectedDeepRow_decomp (w : ℂ) (j : Jet) :
    selectedDeepRow M w j = excisionRowA M w j.1 + excisionRowB M w j.2.1 + excisionRowC M w j.2.2 := by
  obtain ⟨p, q, r⟩ := j
  have h : ((p, q, r) : Jet) = (p, 0, 0) + (0, q, 0) + (0, 0, r) := by simp
  conv_lhs => rw [h, map_add, map_add]
  rfl

/-! ### The body region -/

/-- Off the deep regions the literal deep row is the body row. -/
theorem selectedDeepRow_eq_replacement {w : ℂ}
    (h : ∀ k, (Rh).endDepth k w ≤ selectedDeepDepth M k) :
    selectedDeepRow M w = selectedReplacementRow M w := by
  refine ((selectedDeep_spec M).2.2.2.1) w fun k q hq he ↦ ?_
  have hqH : q ∈ endHalfStrip (decide (k = 0)) := interior_subset hq
  have h1 : ((Rh).chart k).toFun q = w := ((selectedEndModel M k).end_eq hqH).symm.trans he
  have h2 : (Rh).chartCoordinate k w = q := by
    rw [← h1]
    exact (Rh).chartCoordinate_chart k hqH.2
  rw [← h2, ← endDepth_eq_signed]
  exact h k

/-- **The body coefficients**: `rowA = Bc`, `rowB = −Jc`, `rowC = 1`. -/
theorem excisionRow_body {w : ℂ} (hw : w ∈ d₀.val.surface)
    (h : ∀ k, (Rh).endDepth k w ≤ selectedDeepDepth M k) :
    excisionRowA M w = selectedBodyB M w ∧ excisionRowB M w = -selectedBodyJ M w ∧
      excisionRowC M w = 1 := by
  have hr := selectedDeepRow_eq_replacement M h
  refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, ContinuousLinearMap.ext fun v ↦ ?_,
    ContinuousLinearMap.ext fun v ↦ ?_⟩
  · rw [excisionRowA_apply, hr, selectedReplacementRow_apply M hw]
    simp
  · rw [excisionRowB_apply, hr, selectedReplacementRow_apply M hw]
    simp
  · rw [excisionRowC_apply, hr, selectedReplacementRow_apply M hw]
    simp

/-! ### The deep regions -/

/-- **The deep coefficients** through the literal frames, from the deep identity. -/
theorem excisionRow_deep {k : Fin (n + 1)} {q : Point} (hq : q ∈ openStrip)
    (hl : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q) :
    excisionRowB M (((Kd).endChart k).toFun q) =
        (selectedEndModel M k).Ti q ∘L (selectedEndModel M k).C q ∧
      excisionRowC M (((Kd).endChart k).toFun q) =
        (selectedEndModel M k).Ti q ∘L jetPrincipal (selectedDeepSymbol M k q) ∘L
          (selectedEndModel M k).C q ∧
      ∀ v, excisionRowA M (((Kd).endChart k).toFun q) v = (selectedEndModel M k).Ti q
        (selectedDeepSymbol M k q (stripFibreJetField (selectedEndModel M k).C q (v, 0, 0))) := by
  have hdq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
    ⟨hl, Ioo_subset_Icc_self hq⟩
  have hdeep := ((selectedDeep_spec M).2.2.2.2 k).2.1 q hq hl
  have hds := ((selectedDeep_spec M).2.2.2.2 k).2.2.2.2.1 q
  have hrow : ∀ j, selectedDeepRow M (((Kd).endChart k).toFun q) j =
      (selectedEndModel M k).Ti q
        (selectedDeepSymbol M k q (stripFibreJetField (selectedEndModel M k).C q j)) := by
    intro j
    rw [hdeep j, (selectedEndModel M k).T_inv q hdq]
  refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, ContinuousLinearMap.ext fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [excisionRowB_apply, hrow, stripFibreJetField_zero_value, map_zero, hds]
    rfl
  · rw [excisionRowC_apply, hrow, stripFibreJetField_zero_value, map_zero]
    rfl
  · rw [excisionRowA_apply, hrow]

/-- The chart coordinate of an open-disc point of the deep part of end `k` lies in the open strip. -/
theorem chartCoordinate_mem_openStrip {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ openDisc)
    (hl : (selectedEndModel M k).start < (Rh).endDepth k w) :
    (Rh).chartCoordinate k w ∈ openStrip := by
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  set q := (Rh).chartCoordinate k w with hqdef
  have hqC : q ∈ Floer.closedStrip := (Rh).chartCoordinate_mem_closedStrip k hwS
  have hqH : q ∈ endHalfStrip (decide (k = 0)) :=
    endHalfStrip_of_deep M k hqC (by rw [← endDepth_eq_signed]; exact hl)
  have hcw : ((Rh).chart k).toFun q = w := (Rh).chart_chartCoordinate k hwS
  have hnb : w ∉ discBoundary := by
    intro hb
    have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have h2 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hb
    linarith
  have ht : q.2 ∈ Icc (0 : ℝ) 1 := hqC
  refine ⟨lt_of_le_of_ne ht.1 fun h ↦ hnb ?_, lt_of_le_of_ne ht.2 fun h ↦ hnb ?_⟩
  · rw [← hcw]
    exact ((Rh).chart k).boundary q hqH (Or.inl h.symm)
  · rw [← hcw]
    exact ((Rh).chart k).boundary q hqH (Or.inr h)

/-- **The deep coefficients at an open-disc point** `w` of the deep part of end `k`, read at
`q = Γ_k w`. -/
theorem excisionRow_deep_at {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ openDisc)
    (hl : (selectedEndModel M k).start < (Rh).endDepth k w) :
    excisionRowB M w = (selectedEndModel M k).Ti ((Rh).chartCoordinate k w) ∘L
        (selectedEndModel M k).C ((Rh).chartCoordinate k w) ∧
      excisionRowC M w = (selectedEndModel M k).Ti ((Rh).chartCoordinate k w) ∘L
        jetPrincipal (selectedDeepSymbol M k ((Rh).chartCoordinate k w)) ∘L
          (selectedEndModel M k).C ((Rh).chartCoordinate k w) ∧
      ∀ v, excisionRowA M w v = (selectedEndModel M k).Ti ((Rh).chartCoordinate k w)
        (selectedDeepSymbol M k ((Rh).chartCoordinate k w)
          (stripFibreJetField (selectedEndModel M k).C ((Rh).chartCoordinate k w) (v, 0, 0))) := by
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  have he := endChart_chartCoordinate M hwS hl
  have h := excisionRow_deep M (chartCoordinate_mem_openStrip M hw hl)
    (show (selectedEndModel M k).start < signedStripTailLength (decide (k = 0))
      ((Rh).chartCoordinate k w) by rw [← endDepth_eq_signed]; exact hl)
  rw [he] at h
  exact h

end JainFirst.Unconditional.Polygon.Caps.Excision
