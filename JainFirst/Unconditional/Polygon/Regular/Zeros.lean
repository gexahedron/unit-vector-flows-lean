module

public import JainFirst.Unconditional.Polygon.Regular.Residual

/-!
# Regular zeros of the native sections at generic parameters (PR-3)

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9j (the regularity condition:
at every point `(r, u)` of every moduli space `M^{d+1}(y₀, …, y_d)`, `d ≥ 2`, the linearized
operator including the domain directions `T R^{d+1}` is onto) and §9k (it holds for generic
consistent perturbation data); McDuff–Salamon, *J-holomorphic curves and symplectic topology*,
Theorem 3.1.6 (ii) (`D_u` onto for every solution, for a residual set of parameters).

* `RegularZero c a d x z u b`: `b` is a zero at the parameter `a` of the literal section of the
  centred native chart `c`, in its universal neighbourhood, representing the native polygon `u` on
  `d` with the transported chords, and the derivative `A` of `y ↦ section (a, y)` at `b` (state and
  domain directions) is Fredholm and surjective, with `A.index` the state index of the chart at its
  centre, and the fixed-domain part `A ∘ inl` Fredholm of the index of the literal centre
  derivative `c.2.model.centreDerivative` (the operator of packages C2/C3).
* `CentredChart.regularZero_of_covers`: a covering zero with surjective slice derivative is a
  regular zero (Fredholm property and indices from the universal neighbourhood).
* `SelectedPolygonRegularAt G φ a`: every normalized native polygon of every stable profile at `a`
  is a regular zero of some centred native chart.
* **`NativeCover.regularNear`**: for a countable native cover, every universal solution `s` has a
  chart of the cover representing, as regular zeros, all solutions of the profile of `s` near `s`
  whose parameter is regular for the cover.
* **`residual_selectedPolygonRegularAt`**: `{a | SelectedPolygonRegularAt G φ a} ∈ residual Λ`;
  `dense_selectedPolygonRegularAt`, `exists_selectedPolygonRegularAt_mem` (inside any residual set).

No index value and no parity enters: these are statements about surjectivity only, for moduli
spaces of every dimension (in particular dimensions zero and one).
-/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti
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

section RegularZero

variable {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

/-- **A regular zero of the literal native section** of the centred chart `c` at the parameter `a`,
representing the native polygon `u` on `d` with the transported centre chords. -/
def RegularZero (c : CentredChart G φ hn X) (a : Λ) (d : PolygonDomain n)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ a).endPaths X x z))
    (b : c.chart.W × (Fin (n - 2) → ℝ)) : Prop :=
  (a, b) ∈ c.chart.U ∧ c.chart.sectionMap (a, b) = 0 ∧
    (∀ i, x i = selectedGeneratorsSeedEquiv G φ c.chart.a a _ _ (c.chart.x i)) ∧
    z = selectedGeneratorsSeedEquiv G φ c.chart.a a _ _ c.chart.z ∧
    (harmonicNormalizedSource hn c.chart.d₀).domain b.2 = d ∧
    EqOn (c.chart.T.map b.1 ∘ (harmonicNormalizedSource hn c.chart.d₀).discTransportInverse b.2)
      u.toFun d.surface ∧
    (fderiv ℝ (fun y ↦ c.chart.sectionMap (a, y)) b).IsFredholm ∧
    Surjective (fderiv ℝ (fun y ↦ c.chart.sectionMap (a, y)) b) ∧
    (fderiv ℝ (fun y ↦ c.chart.sectionMap (a, y)) b).index =
      ((fderiv ℝ c.chart.sectionMap (c.chart.a, c.chart.centre)).comp
        (ContinuousLinearMap.inr ℝ Λ (c.chart.W × (Fin (n - 2) → ℝ)))).index ∧
    ((fderiv ℝ (fun y ↦ c.chart.sectionMap (a, y)) b).comp
      (ContinuousLinearMap.inl ℝ c.chart.W (Fin (n - 2) → ℝ))).IsFredholm ∧
    ((fderiv ℝ (fun y ↦ c.chart.sectionMap (a, y)) b).comp
      (ContinuousLinearMap.inl ℝ c.chart.W (Fin (n - 2) → ℝ))).index =
      c.2.model.centreDerivative.index

/-- **A covering zero with surjective slice derivative is a regular zero.** -/
theorem CentredChart.regularZero_of_covers (c : CentredChart G φ hn X) (a : Λ)
    (d : PolygonDomain n)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ a).endPaths X x z))
    (b : c.chart.W × (Fin (n - 2) → ℝ)) (hbU : (a, b) ∈ c.chart.U)
    (hb0 : c.chart.sectionMap (a, b) = 0)
    (hx : ∀ i, x i = selectedGeneratorsSeedEquiv G φ c.chart.a a _ _ (c.chart.x i))
    (hz : z = selectedGeneratorsSeedEquiv G φ c.chart.a a _ _ c.chart.z)
    (hdom : (harmonicNormalizedSource hn c.chart.d₀).domain b.2 = d)
    (hEq : EqOn (c.chart.T.map b.1 ∘ (harmonicNormalizedSource hn c.chart.d₀).discTransportInverse b.2)
      u.toFun d.surface)
    (hsurj : Surjective (fderiv ℝ (fun y ↦ c.chart.sectionMap (a, y)) b)) :
    RegularZero c a d x z u b := by
  obtain ⟨hsm, -, hF, hFi, hFF, hFFi⟩ := c.chart.regular _ hbU
  have hdiff : DifferentiableAt ℝ c.chart.sectionMap (a, b) := hsm.differentiableAt (by simp)
  have hslice := fderiv_slice_eq hdiff
  refine ⟨hbU, hb0, hx, hz, hdom, hEq, ?_, hsurj, ?_, ?_, ?_⟩
  · rw [hslice]
    exact hF
  · rw [hslice]
    exact hFi
  · rw [hslice]
    exact hFF
  · rw [hslice]
    exact hFFi

end RegularZero

variable (G φ) in
/-- **Polygon regularity at the parameter `a`** (Seidel §9j, parity-free): every normalized
native polygon of every stable profile at `a` is a regular zero of a centred native chart. -/
def SelectedPolygonRegularAt (a : Λ) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d : NormalizedDomain n)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d.val)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ a).endPaths X x z)),
    ∃ (c : CentredChart G φ hn X) (b : c.chart.W × (Fin (n - 2) → ℝ)),
      RegularZero c a d.val x z u b

namespace NativeCover

variable (cov : NativeCover G φ)

/-- At a regular parameter of the cover, every covering zero of a chart of the cover is regular. -/
theorem regularZero_of_covers {a : Λ} (ha : cov.RegularAt a) {n : ℕ} {hn : 2 ≤ n}
    {X : Fin (n + 1) → Label} (j : cov.ι n hn X) {d : PolygonDomain n}
    {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
    {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ a).endPaths X x z)}
    (h : (cov.chart n hn X j).chart.Covers a d x z u) :
    ∃ b, RegularZero (cov.chart n hn X j) a d x z u b := by
  obtain ⟨b, hbU, hb0, hx, hz, hdom, hEq⟩ := h
  exact ⟨b, (cov.chart n hn X j).regularZero_of_covers a d x z u b hbU hb0 hx hz hdom hEq
    (ha n hn X j b hbU hb0)⟩

/-- **Local regular coverage by the same native chart.** Every universal solution `s` has a chart
of the cover representing, as regular zeros of its literal section, all solutions of the profile
of `s` near `s` whose parameter is regular for the cover. -/
theorem regularNear (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
    (s : UniversalSolution G φ hn X) :
    ∃ j : cov.ι n hn X, ∀ᶠ t in 𝓝 s, t.profile = s.profile → cov.RegularAt t.a →
      ∃ b, RegularZero (cov.chart n hn X j) t.a t.d.val t.x t.z t.u b := by
  obtain ⟨j, hj⟩ := cov.covers n hn X s
  refine ⟨j, ?_⟩
  filter_upwards [hj] with t ht hprof hreg
  exact cov.regularZero_of_covers hreg j (ht hprof)

/-- At a regular parameter of the cover, polygon regularity holds. -/
theorem selectedPolygonRegularAt {a : Λ} (ha : cov.RegularAt a) :
    SelectedPolygonRegularAt G φ a := by
  intro n hn X d x z u
  let s : UniversalSolution G φ hn X := ⟨a, d, x, z, u⟩
  obtain ⟨j, hj⟩ := cov.covers n hn X s
  obtain ⟨b, hb⟩ := cov.regularZero_of_covers ha j (hj.self_of_nhds rfl)
  exact ⟨cov.chart n hn X j, b, hb⟩

end NativeCover

variable (G φ)

/-- **PR-3: polygon regularity holds on a residual set of parameters.** -/
theorem residual_selectedPolygonRegularAt :
    {a | SelectedPolygonRegularAt G φ a} ∈ residual Λ := by
  obtain ⟨cov⟩ := nonempty_nativeCover G φ
  filter_upwards [cov.residual_regularAt] with a ha
  exact cov.selectedPolygonRegularAt ha

/-- The regular parameters are dense (Baire: `ℓ¹` is complete). -/
theorem dense_selectedPolygonRegularAt : Dense {a | SelectedPolygonRegularAt G φ a} :=
  dense_of_mem_residual (residual_selectedPolygonRegularAt G φ)

/-- **A regular parameter inside any residual set** (so it can be chosen simultaneously with any
other generic condition on the same family). -/
theorem exists_selectedPolygonRegularAt_mem {S : Set Λ} (hS : S ∈ residual Λ) :
    ∃ a ∈ S, SelectedPolygonRegularAt G φ a := by
  have h : S ∩ {a | SelectedPolygonRegularAt G φ a} ∈ residual Λ :=
    inter_mem hS (residual_selectedPolygonRegularAt G φ)
  obtain ⟨a, ha⟩ := (dense_of_mem_residual h).nonempty
  exact ⟨a, ha.1, ha.2⟩

end JainFirst.Unconditional.Polygon.Regular
