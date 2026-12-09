module

public import JainFirst.Floer.V3.PositiveCounts
public import JainFirst.Floer.PolygonResidualFrame
public import TauCeti.Analysis.Fredholm.Basic
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.ModuliCount
import all JainFirst.FloerCountData

/-!
# Slice charts in transported coordinates

`V4.OperatorChart.Realizes` reads the residual of `map b` at the point `w` of the moving domain
`domain b`, through an observation independent of `b` (see `research/agents/gate2/STATE.md` §4:
with moving punctures this clause loses one derivative). The native polygon chart of the selected
geometry (`JainFirst.Floer.V4.exists_graphPolygonSeed_localModel`) is a chart in *transported*
coordinates: a fixed reference marked disc, a source transport `transport b` from the reference
surface onto `(domain b).surface`, and the residual read at `transport b w` along the transported
direction `fderivWithin ℝ (transport b) _ w (direction w)`. Its domain parameter is the normalized
one, so it is a **slice** for conformal reparametrization.

* `SliceChart D X`: coordinate data only. The target is a literal `L⁴` space of the declared
  measure: there is no free observation map.
* `SliceChart.RealizesAt x z d f`: the chart is centred at the native polygon `f` on the domain `d`,
  its section is `C¹` on an open neighbourhood `U` of `0` (package C1d), its source transports are
  diffeomorphisms (C1c), it equals the weighted framed transported residual almost everywhere at
  every smooth parameter of `U` (C1e), and its zeros in `U` are native polygons.
* `RegularSliceRepresentatives D`: every isolated orbit of stable arity has a representative with a
  realizing slice chart that is Fredholm, surjective, of index `0`, with the index parity formula.
* `countParity_of_regularSliceRepresentatives`: this premise and the unary (strip) parity give
  `CountParity D fR`, the only analytic input of the direct endpoint.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Chart

/-- The exponent of the target completions. -/
instance fact_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Coordinate data of a chart in transported coordinates. No realization, Fredholm or index
statement is a field. -/
structure SliceChart (D : FloerGeometry (form := form) L) {n : ℕ} (X : Fin (n + 1) → O) where
  /-- The completed source space. -/
  source : Type
  /-- Its normed additive structure. -/
  [sourceNorm : NormedAddCommGroup source]
  /-- Its real scalar structure. -/
  [sourceSpace : NormedSpace ℝ source]
  /-- Completeness of the source. -/
  [sourceComplete : CompleteSpace source]
  /-- The measure of the target completion, on the reference coordinates. -/
  measure : Measure ℂ
  /-- The fixed reference marked disc. -/
  reference : PolygonDomain n
  /-- The marked domain at each parameter. -/
  domain : source → PolygonDomain n
  /-- The source transport from the reference surface onto the surface of `domain b`. -/
  transport : source → ℂ → ℂ
  /-- The off-shell map on the surface of `domain b`. -/
  map : source → ℂ → M
  /-- The smooth parameters. -/
  smoothParameters : Set source
  /-- The nonlinear section with values in the literal `L⁴` target. -/
  nonlinear : source → Lp E 4 measure
  /-- The scalar weight of the target norm. -/
  weight : ℂ → ℝ
  /-- The source direction along which the residual is read. -/
  direction : ℂ → ℂ
  /-- The residual trivialization at the transported point. -/
  frame : ∀ (b : source) (w : ℂ), TangentSpace I (map b (transport b w)) ≃L[ℝ] E

attribute [instance] SliceChart.sourceNorm SliceChart.sourceSpace SliceChart.sourceComplete

variable {D : FloerGeometry (form := form) L} {n : ℕ} {X : Fin (n + 1) → O}

/-- The actual derivative of the chosen nonlinear section at the centre. -/
abbrev SliceChart.linearization (A : SliceChart D X) := fderiv ℝ A.nonlinear 0

/-- The transported residual read by the chart at a reference point. -/
def SliceChart.transportedResidual (A : SliceChart D X) (b : A.source) (w : ℂ) : E :=
  A.weight w • A.frame b w ((D.polygonData n X (A.domain b)).residualAlong (A.map b)
    (A.transport b w) (fderivWithin ℝ (A.transport b) A.reference.surface w (A.direction w)))

variable (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- **Realization in transported coordinates** at the native polygon `f` on the domain `d`.
Packages C1c (transport), C1d (`C¹` section), C1e (pinning at every smooth parameter) and the
zero clause. The pinning determines the section on the dense smooth set, hence on `U`. -/
def SliceChart.RealizesAt (A : SliceChart D X) (d : PolygonDomain n) (f : ℂ → M) : Prop :=
  ∃ U : Set A.source, IsOpen U ∧ (0 : A.source) ∈ U ∧ U ⊆ closure (U ∩ A.smoothParameters) ∧
    ContDiffOn ℝ 1 A.nonlinear U ∧
    A.domain 0 = d ∧ EqOn (A.map 0) f d.surface ∧
    (∀ b ∈ U, BijOn (A.transport b) A.reference.surface (A.domain b).surface ∧
      ContDiffOn ℝ ∞ (A.transport b) A.reference.surface ∧
      MapsTo (A.transport b) openDisc openDisc) ∧
    (∀ w ∈ A.reference.surface, 0 < A.weight w ∧ A.direction w ≠ 0) ∧
    A.measure = A.measure.restrict openDisc ∧
    (∀ V : Set ℂ, IsOpen V → (V ∩ openDisc).Nonempty → A.measure V ≠ 0) ∧
    (∀ b ∈ U, b ∈ A.smoothParameters →
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (A.map b) (A.domain b).surface ∧
      (A.nonlinear b : ℂ → E) =ᵐ[A.measure] A.transportedResidual b) ∧
    ∀ b ∈ U, A.nonlinear b = 0 →
      ∃ w : Polygon (D.polygonData n X (A.domain b)) (L ∘ FloerGeometry.sideLabels X)
        (D.endPaths X x z), EqOn w.toFun (A.map b) (A.domain b).surface

section Count

variable (D)

/-- **The consumed analytic content, in slice charts.** Every isolated orbit of stable arity (at
least two inputs) has a representative with a realizing slice chart whose linearization is
Fredholm, surjective, of index `0`, and satisfies the index parity formula. -/
def RegularSliceRepresentatives : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 3) → O)
    (x : ∀ k : Fin (n + 2), D.Generators (X k.castSucc) (X k.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 2)))) (q : D.Moduli X x z),
    IsOpen ({q} : Set (D.Moduli X x z)) →
    ∃ (u : D.Configurations X x z) (A : SliceChart D X), Quotient.mk _ u = q ∧
      A.RealizesAt x z u.val.1 u.val.2.solution.toFun ∧
      A.linearization.IsFredholm ∧ Surjective A.linearization ∧ A.linearization.index = 0 ∧
      ((A.linearization.index : ZMod 2) =
        (∑ k, D.degree (X k.castSucc) (X k.succ) (x k)) -
          D.degree (X 0) (X (Fin.last (n + 2))) z + 2 - (n + 2 : ℕ))

/-- The degree law of the unary (strip) counts. It does not come from slice charts (strips are
not stable); it is the strip theory of the pair data. -/
def UnaryCountParity (fR : PositiveRigidFiniteness D) : Prop :=
  ∀ (X : Fin 2 → O) (x : ∀ k : Fin 1, D.Generators (X k.castSucc) (X k.succ))
    (z : D.Generators (X 0) (X (Fin.last 1))),
    (positiveClassCounts D fR).coeff 1 X x z ≠ 0 →
      D.degree _ _ z = (∑ k, D.degree _ _ (x k)) + (2 - 1 : ZMod 2)

/-- **Count parity from slice charts.** The unary parity and one regular slice representative per
isolated stable orbit give `CountParity`. -/
theorem countParity_of_regularSliceRepresentatives (fR : PositiveRigidFiniteness D)
    (hU : UnaryCountParity D fR) (h : RegularSliceRepresentatives D) : CountParity D fR := by
  intro n X x z hz
  match n, X, x, z, hz with
  | 0, _, _, _, hz => exact (hz rfl).elim
  | 1, X, x, z, hz => exact hU X x z hz
  | n + 2, X, x, z, hz =>
    let := fR (n + 1) X x z
    have hne : Nonempty (D.Rigid X x z) := by
      by_contra hn
      let : IsEmpty (D.Rigid X x z) := ⟨fun u ↦ hn ⟨u⟩⟩
      exact hz (by simp [positiveClassCounts, modTwoClassCount])
    obtain ⟨q, hq⟩ := hne
    obtain ⟨u, A, -, -, -, -, hzero, hind⟩ := h n X x z q hq
    rw [hzero] at hind
    have he : (0 : ZMod 2) =
        (∑ k, D.degree (X k.castSucc) (X k.succ) (x k)) -
          D.degree (X 0) (X (Fin.last (n + 2))) z + 2 - (n + 2 : ℕ) := by
      simpa using hind
    push_cast at he ⊢
    linear_combination he

end Count

end JainFirst.Unconditional.Polygon.Chart
