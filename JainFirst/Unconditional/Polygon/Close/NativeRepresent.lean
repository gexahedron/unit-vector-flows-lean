module

public import JainFirst.Floer.GeometricCounts
public import JainFirst.Floer.PolygonNativeFilling

/-!
# Representatives of chart zeros (conjunct (12) of `PolygonChart.Realized`)

A chart whose zeros are native polygons on the chart's moving domains gives configurations
in `D.Configurations X x z`: the native polygon is filled over the explicit expansion of the
geometry (`Polygon.exists_filled`, closed branes), and the energy condition is vacuous in
arity `n ≠ 1`.

* `exists_zeroRepresent`: a representative map of the zeros in a region with
  `(represent b).val.1 = dom b.val` and `(represent b).val.2.solution.toFun = map b.val`,
  i.e. conjunct (12) of `JainFirst.NativeInterface.V2.PolygonChart.Realized` for
  `c.domain = dom`, `c.map = map` (for the native chart `Chart.nativePolygonChart`:
  `dom b = (harmonicNormalizedSource hn d₀).domain b.2`, `map b = T.map b.1 ∘ discTransportInverse b.2`,
  whose zero clause is the last conjunct of `Chart.exists_selectedNativeChartData`).
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Close

open JainFirst.Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- **Conjunct (12).** If every zero `b` of `N` in `region` is a native polygon on the domain
`dom b` with map `map b`, and the branes are closed, then in arity `n ≠ 1` there is a
representative map into `D.Configurations X x z` with domain `dom b` and solution map
`map b`. -/
theorem exists_zeroRepresent {Model Y : Type*} [Zero Y] (hn : n ≠ 1)
    (hL : ∀ a, IsClosed (L a)) (N : Model → Y) (region : Set Model)
    (dom : Model → PolygonDomain n) (map : Model → ℂ → M)
    (hzero : ∀ b ∈ region, N b = 0 →
      ∃ w : Polygon (D.polygonData n X (dom b)) (L ∘ FloerGeometry.sideLabels X)
        (D.endPaths X x z), w.toFun = map b) :
    ∃ represent : {b // b ∈ region ∧ N b = 0} → D.Configurations X x z,
      ∀ b, (represent b).val.1 = dom b.val ∧ (represent b).val.2.solution.toFun = map b.val := by
  classical
  have hL' : ∀ i, IsClosed ((L ∘ FloerGeometry.sideLabels X) i) := fun i ↦ hL _
  have hfill : ∀ b : {b // b ∈ region ∧ N b = 0},
      ∃ F : FilledPolygon (D.expand n X (dom b.val)) (L ∘ FloerGeometry.sideLabels X)
        (D.endPaths X x z), F.solution.toFun = map b.val := by
    intro b
    obtain ⟨w, hw⟩ := hzero b.val b.property.1 b.property.2
    obtain ⟨F, hF⟩ := Polygon.exists_filled (D.expand n X (dom b.val)) w hL'
    exact ⟨F, by rw [hF, hw]⟩
  choose F hF using hfill
  refine ⟨fun b ↦ ⟨⟨dom b.val, F b⟩, fun h ↦ absurd h hn⟩, fun b ↦ ⟨rfl, hF b⟩⟩

end JainFirst.Unconditional.Polygon.Close
