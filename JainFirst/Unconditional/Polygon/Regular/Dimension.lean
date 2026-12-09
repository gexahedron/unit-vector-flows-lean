module

public import JainFirst.Unconditional.Polygon.Regular.Zeros
public import JainFirst.PolygonFredholmExcision
public import TauCeti.Analysis.Fredholm.LevelSet.Basic

/-!
# The local dimension of the regular zero sets (zero- and one-dimensional regularity)

Source: McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Theorem 3.1.6 (i) and
Theorem A.3.3 (at a regular point the zero set of a Fredholm section is a manifold of dimension the
index); Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9j (the zero-dimensional part of
a regular moduli space consists of isolated points; the one-dimensional parts are curves).

For a regular zero `b` (`RegularZero c a d x z u b`) of the literal native section at the parameter
`a`, with derivative `A` of `y ↦ section (a, y)` at `b`:

* `RegularZero.index_eq`: `A.index = index (c.2.model.centreDerivative) + (n - 2)` (the domain
  directions, `PolygonFredholm.fredholm_index_with_parameters`).
* `RegularZero.hasStrictFDerivAt`: the slice section is strictly differentiable at `b`.
* **`RegularZero.exists_chart`**: the zero set `{y | section (a, y) = 0}` is, near `b`, an open
  partial homeomorph of an open subset of `ℝ^k`, with `k = index (centreDerivative) + (n - 2)`, its
  source inside the universal neighbourhood (TauCeti `levelSetChartModel`, implicit function
  theorem).
* **`RegularZero.not_accPt_of_index_eq_zero`**: if that index is `0`, `b` is an isolated zero
  (zero-dimensional regularity); **`RegularZero.accPt_of_index_ne_zero`**: otherwise zeros
  accumulate at `b` (for index `1` the chart of `exists_chart` is one-dimensional).

No value of the index is computed here (that is node `polygon-index`).
-/

@[expose] public noncomputable section

open Filter Function Module Set Topology TauCeti
open scoped ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Chart

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

namespace RegularZero

variable {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {c : CentredChart G φ hn X} {a : Λ}
  {d : PolygonDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
    ((selectedGeometry G φ a).endPaths X x z)}
  {b : c.chart.W × (Fin (n - 2) → ℝ)}

/-- The slice section is `C^∞` at a regular zero. -/
theorem contDiffAt (h : RegularZero c a d x z u b) :
    ContDiffAt ℝ ∞ (fun y ↦ c.chart.sectionMap (a, y)) b :=
  (c.chart.regular _ h.1).1.comp b (contDiffAt_const.prodMk contDiffAt_id)

/-- The slice section is strictly differentiable at a regular zero. -/
theorem hasStrictFDerivAt (h : RegularZero c a d x z u b) :
    HasStrictFDerivAt (fun y ↦ c.chart.sectionMap (a, y))
      (fderiv ℝ (fun y ↦ c.chart.sectionMap (a, y)) b) b :=
  h.contDiffAt.hasStrictFDerivAt (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt (by simp)

/-- **The index of the slice derivative**: the index of the literal centre derivative plus the
`n - 2` domain directions. -/
theorem index_eq (h : RegularZero c a d x z u b) :
    (fderiv ℝ (fun y ↦ c.chart.sectionMap (a, y)) b).index =
      c.2.model.centreDerivative.index + (n - 2 : ℕ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hFF, hFFi⟩ := h
  set A := fderiv ℝ (fun y ↦ c.chart.sectionMap (a, y)) b
  have hcop := (PolygonFredholm.fredholm_index_with_parameters
    (A.comp (ContinuousLinearMap.inl ℝ c.chart.W (Fin (n - 2) → ℝ)))
    (A.comp (ContinuousLinearMap.inr ℝ c.chart.W (Fin (n - 2) → ℝ))) hFF).2
  rw [coprod_comp_inl_inr, hFFi, Module.finrank_fin_fun] at hcop
  exact hcop

/-- The dimension of the kernel of the slice derivative at a regular zero. -/
theorem finrank_ker (h : RegularZero c a d x z u b) :
    (finrank ℝ (fderiv ℝ (fun y ↦ c.chart.sectionMap (a, y)) b).ker : ℤ) =
      c.2.model.centreDerivative.index + (n - 2 : ℕ) := by
  rw [← h.index_eq, ContinuousLinearMap.index_of_surjective _ h.2.2.2.2.2.2.2.1]

/-- **The regular zero set near a regular zero is a chart of dimension
`index (centreDerivative) + (n - 2)`** (implicit function theorem for the surjective Fredholm slice
derivative), inside the universal neighbourhood. -/
theorem exists_chart (h : RegularZero c a d x z u b) :
    ∃ (k : ℕ) (e : OpenPartialHomeomorph ↥{y | c.chart.sectionMap (a, y) = 0} (Fin k → ℝ)),
      (k : ℤ) = c.2.model.centreDerivative.index + (n - 2 : ℕ) ∧
      (⟨b, h.2.1⟩ : ↥{y | c.chart.sectionMap (a, y) = 0}) ∈ e.source ∧
      ∀ y ∈ e.source, (a, y.val) ∈ c.chart.U := by
  have hF := h.2.2.2.2.2.2.1
  have hsurj := h.2.2.2.2.2.2.2.1
  set A := fderiv ℝ (fun y ↦ c.chart.sectionMap (a, y)) b
  have hfin := hF.finite_ker
  have hk : finrank ℝ A.ker = (finrank ℝ A.ker) := rfl
  let e₀ := levelSetChartModel h.hasStrictFDerivAt (LinearMap.range_eq_top.2 hsurj)
    hF.closedComplemented_ker hfin hk h.2.1
  let s : Set ↥{y | c.chart.sectionMap (a, y) = 0} := {y | (a, y.val) ∈ c.chart.U}
  have hs : IsOpen s :=
    c.chart.isOpen_U.preimage (continuous_const.prodMk continuous_subtype_val)
  refine ⟨finrank ℝ A.ker, e₀.restrOpen s hs, h.finrank_ker, ?_, fun y hy ↦ ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨mem_levelSetChartModel_source h.hasStrictFDerivAt (LinearMap.range_eq_top.2 hsurj)
      hF.closedComplemented_ker hfin hk h.2.1, h.1⟩
  · rw [OpenPartialHomeomorph.restrOpen_source] at hy
    exact hy.2

/-- **Zero-dimensional regularity**: a regular zero of index `0` is isolated among the zeros. -/
theorem not_accPt_of_index_eq_zero (h : RegularZero c a d x z u b)
    (h0 : c.2.model.centreDerivative.index + (n - 2 : ℕ) = 0) :
    ¬ AccPt b (𝓟 {y | c.chart.sectionMap (a, y) = 0}) := by
  have hF := h.2.2.2.2.2.2.1
  have hsurj := h.2.2.2.2.2.2.2.1
  exact not_accPt_levelSet_of_index_eq_zero h.hasStrictFDerivAt.hasFDerivAt
    (LinearMap.range_eq_top.2 hsurj) hF.finite_ker (h.index_eq.trans h0)

/-- In positive dimension the zeros accumulate at a regular zero. -/
theorem accPt_of_index_ne_zero (h : RegularZero c a d x z u b)
    (h0 : c.2.model.centreDerivative.index + (n - 2 : ℕ) ≠ 0) :
    AccPt b (𝓟 {y | c.chart.sectionMap (a, y) = 0}) := by
  have hF := h.2.2.2.2.2.2.1
  have hsurj := h.2.2.2.2.2.2.2.1
  exact accPt_levelSet_of_index_ne_zero h.hasStrictFDerivAt (LinearMap.range_eq_top.2 hsurj)
    hF.closedComplemented_ker (h.index_eq.trans_ne h0) h.2.1

end RegularZero

end JainFirst.Unconditional.Polygon.Regular
