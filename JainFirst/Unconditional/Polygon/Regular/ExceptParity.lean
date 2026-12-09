module

public import JainFirst.NativeInterface.V2.Analysis

/-!
# The parity-free realization predicate (statement of node `polygon-regularity`)

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9j–9k (regularity of the moduli
spaces: surjectivity of the linearized operator with the domain directions, for generic consistent
data); McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Theorem 3.1.6 (the moduli
space near a regular solution is a manifold of dimension the Fredholm index, charted by the zero set
of the section in a slice). Neither statement computes the index modulo two; that is node
`polygon-index`.

* `PolygonChart.RealizedExceptParity`: every conjunct of `PolygonChart.Realized`
  (`NativeInterface/V2/Analysis.lean`) verbatim, the last one without its mod-two degree equality:
  at every zero the realized sliced index law `PolygonIndexRealization hn fixed A A.index` (Fredholm
  fixed part, Fredholm full derivative, `index A = index fixed + n - 2`) is kept.
* `PolygonChart.ParityFormula`: the removed equality
  `(A.index : ZMod 2) = Σ deg (x i) - deg z + n` at every zero of the region.
* **`PolygonChart.realized_iff`**: `Realized ↔ RealizedExceptParity ∧ ParityFormula`.
* `PolygonRegularityAcceptanceExceptParity`: `PolygonRegularityAcceptance` with
  `RealizedExceptParity` for the covering charts; `polygonRegularityAcceptance_of_exceptParity`:
  covering charts that also satisfy `ParityFormula` give the literal `PolygonRegularityAcceptance`.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- **Every conjunct of `PolygonChart.Realized` except the mod-two degree equality.** The last
conjunct keeps the realized sliced index law `PolygonIndexRealization hn fixed A A.index`. -/
def PolygonChart.RealizedExceptParity {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : PolygonChart D X x z p) (hn : 2 ≤ n)
    (branes : O → BraneData I M) (δ : ℝ) (gap : Fin (n + 1) → ℝ) : Prop :=
  (∀ a, (branes a).support = L a) ∧ AdmissibleExponent p ∧
    (∀ b ∈ c.core, SobolevRealization (D.polygonData n X c.reference) c.normData
      δ (gap 0) p (branes ∘ Floer.FloerGeometry.sideLabels X)
      (fun w ↦ c.map b (c.transport b.2 w)) (c.frame b) c.planes) ∧
    (IsOpen c.region ∧ c.core ⊆ c.region ∧ c.region ⊆ closure c.core ∧
      ContDiffOn ℝ ∞ c.sectionMap c.region ∧
      ∀ b ∈ c.core,
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (c.map b) (c.domain b.2).surface ∧
        (c.sectionMap b : ℂ → E) =ᵐ[c.normData.measure]
          (fun w ↦ c.normData.weight w • c.frame b w
            ((D.polygonData n X (c.domain b.2)).residualAlong (c.map b) (c.transport b.2 w)
              (fderivWithin ℝ (c.transport b.2) c.reference.surface w (c.normData.first w))))) ∧
    (∀ b ∈ c.region,
      Set.BijOn (c.transport b.2) c.reference.surface (c.domain b.2).surface ∧
      (∀ w ∈ c.reference.surface, c.inverseTransport b.2 (c.transport b.2 w) = w) ∧
      (∀ w ∈ (c.domain b.2).surface, c.transport b.2 (c.inverseTransport b.2 w) = w) ∧
      (∀ i w, w ∈ c.reference.side i → c.transport b.2 w ∈ (c.domain b.2).side i) ∧
      ContDiffOn ℝ ∞ (c.transport b.2) c.reference.surface ∧
      ContDiffOn ℝ ∞ (c.inverseTransport b.2) (c.domain b.2).surface) ∧
    (∀ b ∈ c.region, ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : Floer.ChordInterval),
      (if i = 0 then s ≤ -R else R ≤ s) →
      c.transport b.2 (((D.polygonData n X c.reference).endChart i).toFun (s, t)) =
        ((D.polygonData n X (c.domain b.2)).endChart i).toFun (s, t)) ∧
    TubularChartRealization (I := I) c.reference.surface c.normData.measure p
      (weightedJet c.normData c.reference)
      (ContinuousLinearMap.fst ℝ _ _) (PolygonW1p c.normData c.reference c.planes p).subtypeL
      Prod.snd c.region c.core (fun b w ↦ c.map b (c.transport b.2 w)) ∧
    VariationRealization c.normData c.planes p (ContinuousLinearEquiv.refl ℝ _)
      c.region c.core (fun b w ↦ c.map b (c.transport b.2 w)) c.frame ∧
    (∀ b ∈ c.region, b.2 ∈ c.domainChart.source ∧
      c.domain b.2 = (c.domainChart b.2).val) ∧
    (∀ i, ∃ (γ : ℝ → ℂ)
      (trace : PolygonW1p c.normData c.reference c.planes p →L[ℝ]
        Lp E p (volume.restrict (Ioo (0 : ℝ) 1))),
      TraceRealization c.normData c.planes p γ i trace) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun b : c.Model ↦ (c.domain b.2).angle i) c.region) ∧
    (∀ b : {b // b ∈ c.region ∧ c.sectionMap b = 0},
      (c.represent b).val.1 = c.domain b.val.2 ∧
      (c.represent b).val.2.solution.toFun = c.map b.val) ∧
    QuotientChartRealization D X x z c.sectionMap c.region c.represent c.quotientChart ∧
    SectionDerivativeRegularity c.sectionMap c.region (fderiv ℝ c.sectionMap) ∧
    ∀ b ∈ c.region, c.sectionMap b = 0 →
      let A := fderiv ℝ c.sectionMap b
      let fixed := A.comp (ContinuousLinearMap.inl ℝ
        (PolygonW1p c.normData c.reference c.planes p) (Fin (n - 2) → ℝ))
      PolygonIndexRealization hn fixed A A.index

/-- **The mod-two degree equality** (the content of node `polygon-index`) at every zero of the
chart region. -/
def PolygonChart.ParityFormula {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : PolygonChart D X x z p) : Prop :=
  ∀ b ∈ c.region, c.sectionMap b = 0 →
    ((fderiv ℝ c.sectionMap b).index : ZMod 2) =
      (∑ i, D.degree (X i.castSucc) (X i.succ) (x i)) -
        D.degree (X 0) (X (Fin.last n)) z + n

/-- **Consistency**: `Realized` is exactly the parity-free realization together with the mod-two
degree equality. -/
theorem PolygonChart.realized_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : PolygonChart D X x z p)
    (hn : 2 ≤ n) (branes : O → BraneData I M) (δ : ℝ) (gap : Fin (n + 1) → ℝ) :
    c.Realized D X x z hn branes δ gap ↔
      c.RealizedExceptParity D X x z hn branes δ gap ∧ c.ParityFormula D X x z := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      fun b hb h0 ↦ (h15 b hb h0).1⟩, fun b hb h0 ↦ (h15 b hb h0).2⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, hpar⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      fun b hb h0 ↦ ⟨h15 b hb h0, hpar b hb h0⟩⟩

/-- **Parity-free polygon regularity acceptance**: `PolygonRegularityAcceptance` with
`RealizedExceptParity` in place of `Realized` for the covering charts. -/
def PolygonRegularityAcceptanceExceptParity (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (branes : O → BraneData I M) (δ : ℝ) (gap : Fin (n + 1) → ℝ) : Prop :=
  AdmissibleExponent p ∧ 0 < δ ∧ (∀ i, AdmissibleWeight δ (gap i)) ∧
  ∃ charts : Set (PolygonChart D X x z p),
    (∀ c ∈ charts, c.RealizedExceptParity D X x z hn branes δ gap) ∧
    ∀ u : D.Moduli X x z, ∃ c ∈ charts, u ∈ c.quotientChart.target

/-- **Adding the parity to the same charts gives the literal acceptance.** -/
theorem polygonRegularityAcceptance_of_exceptParity {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    {branes : O → BraneData I M} {δ : ℝ} {gap : Fin (n + 1) → ℝ}
    (hp : AdmissibleExponent p) (hδ : 0 < δ) (hgap : ∀ i, AdmissibleWeight δ (gap i))
    (charts : Set (PolygonChart D X x z p))
    (hreal : ∀ c ∈ charts, c.RealizedExceptParity D X x z hn branes δ gap)
    (hpar : ∀ c ∈ charts, c.ParityFormula D X x z)
    (hcov : ∀ u : D.Moduli X x z, ∃ c ∈ charts, u ∈ c.quotientChart.target) :
    PolygonRegularityAcceptance D X x z p hn branes δ gap :=
  ⟨hp, hδ, hgap, charts, fun c hc ↦ (c.realized_iff D X x z hn branes δ gap).2
    ⟨hreal c hc, hpar c hc⟩, hcov⟩

/-- The literal acceptance implies the parity-free one. -/
theorem PolygonRegularityAcceptance.exceptParity {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 2 ≤ n}
    {branes : O → BraneData I M} {δ : ℝ} {gap : Fin (n + 1) → ℝ}
    (h : PolygonRegularityAcceptance D X x z p hn branes δ gap) :
    PolygonRegularityAcceptanceExceptParity D X x z p hn branes δ gap := by
  obtain ⟨hp, hδ, hgap, charts, hreal, hcov⟩ := h
  exact ⟨hp, hδ, hgap, charts,
    fun c hc ↦ ((c.realized_iff D X x z hn branes δ gap).1 (hreal c hc)).1, hcov⟩

end JainFirst.NativeInterface.V2
