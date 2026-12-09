module

public import JainFirst.Unconditional.Polygon.Lift.QuotientChart

/-!
# Injectivity modulo reparametrization for a `PolygonChart`

Input (I) of `exists_quotientChartRealization` for the literal chart structure
`JainFirst.NativeInterface.V2.PolygonChart`, from fields of `PolygonChart.Realized` (domains
given by the normalized `domainChart`, the transport bijection and its inverse, the represented
configurations) and one comparison with a value tube `T` on the reference surface (the chart's
reference map is `T.map` of the first coordinate, as in the local model
`exists_graphPolygonSeed_localModel`). The normalized domain chart is a slice by
`normalized_rigid`.
-/

public noncomputable section

open Filter Function Set Topology TauCeti
open scoped ENNReal ContDiff Manifold

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Lift

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- **(I) for a polygon chart.** Represented zeros of a `PolygonChart` with normalized domains,
whose reference maps are those of a value tube `T` in its radius, have injective moduli points. -/
theorem moduliPoint_injective_of_polygonChart (hn : 2 ≤ n) {pe : ℝ≥0∞} [Fact (1 ≤ pe)]
    (c : PolygonChart D X x z pe)
    (T : PolygonValueTube (I := I) (M := M) c.reference c.normData c.planes pe)
    (hS : c.normData.Valid c.reference)
    (hrad : ∀ b ∈ c.region, ‖T.read b.1‖ < T.radius)
    (hdom : ∀ b ∈ c.region, b.2 ∈ c.domainChart.source ∧
      c.domain b.2 = (c.domainChart b.2).val)
    (hbij : ∀ b ∈ c.region,
      BijOn (c.transport b.2) c.reference.surface (c.domain b.2).surface)
    (hleft : ∀ b ∈ c.region, ∀ w ∈ c.reference.surface,
      c.inverseTransport b.2 (c.transport b.2 w) = w)
    (hright : ∀ b ∈ c.region, ∀ w ∈ (c.domain b.2).surface,
      c.transport b.2 (c.inverseTransport b.2 w) = w)
    (hT : ∀ b ∈ c.region,
      EqOn (fun w ↦ c.map b (c.transport b.2 w)) (T.map b.1) c.reference.surface)
    (hrepr : ∀ b : {b // b ∈ c.region ∧ c.sectionMap b = 0},
      (c.represent b).val.1 = c.domain b.val.2 ∧
        (c.represent b).val.2.solution.toFun = c.map b.val)
    (b b' : {b // b ∈ c.region ∧ c.sectionMap b = 0})
    (h : moduliPoint D X x z (c.represent b) = moduliPoint D X x z (c.represent b')) :
    b = b' := by
  let Q : Set (Fin (n - 2) → ℝ) := Prod.snd '' c.region
  have hQdom : ∀ q ∈ Q, ∃ b ∈ c.region, b.2 = q := fun q ⟨b, hb, hq⟩ ↦ ⟨b, hb, hq⟩
  have hslice : ∀ p ∈ Q, ∀ q ∈ Q, ∀ f : DiscAutomorphism,
      (∀ i, f.toFun ((c.domain p).puncture i) = (c.domain q).puncture i) →
        p = q ∧ EqOn f.toFun id closedDisc := by
    intro p hp q hq f hf
    obtain ⟨bp, hbp, rfl⟩ := hQdom p hp
    obtain ⟨bq, hbq, rfl⟩ := hQdom q hq
    obtain ⟨hps, hpd⟩ := hdom bp hbp
    obtain ⟨hqs, hqd⟩ := hdom bq hbq
    have hpN : c.domain bp.2 ∈ NormalizedDomain n := hpd ▸ (c.domainChart bp.2).2
    have hqN : c.domain bq.2 ∈ NormalizedDomain n := hqd ▸ (c.domainChart bq.2).2
    obtain ⟨hid, heq⟩ := normalized_rigid hn hpN hqN f hf
    refine ⟨c.domainChart.injOn hps hqs (Subtype.ext ?_), hid⟩
    rw [← hpd, ← hqd, heq]
  have hσ : ∀ q ∈ Q, SurjOn (c.inverseTransport q) (c.domain q).surface c.reference.surface := by
    intro q hq y hy
    obtain ⟨b, hb, rfl⟩ := hQdom q hq
    exact ⟨c.transport b.2 y, (hbij b hb).mapsTo hy, hleft b hb y hy⟩
  let Zs : Set c.Model := {b | b ∈ c.region ∧ c.sectionMap b = 0}
  have hZs : Zs ⊆ T.region Q := fun b hb ↦ ⟨hrad b hb.1, ⟨b, hb.1, rfl⟩⟩
  have hmap : ∀ b : Zs, EqOn (c.represent b).val.2.solution.toFun
      (T.map b.val.1 ∘ c.inverseTransport b.val.2) (c.domain b.val.2).surface := by
    intro b w hw
    rw [(hrepr b).2]
    have hb := b.property.1
    have hy : c.inverseTransport b.val.2 w ∈ c.reference.surface := by
      obtain ⟨y, hy, rfl⟩ := (hbij b.val hb).surjOn hw
      rw [hleft b.val hb y hy]
      exact hy
    calc c.map b.val w = c.map b.val (c.transport b.val.2 (c.inverseTransport b.val.2 w)) := by
          rw [hright b.val hb w hw]
      _ = T.map b.val.1 (c.inverseTransport b.val.2 w) := hT b.val hb hy
  exact moduliPoint_injective_of_transported D X x z T hS c.domain c.inverseTransport hslice hσ
    hZs c.represent (fun b ↦ (hrepr b).1) hmap b b' h

end JainFirst.Unconditional.Polygon.Lift
