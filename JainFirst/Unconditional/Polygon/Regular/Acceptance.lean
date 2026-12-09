module

public import JainFirst.Unconditional.Polygon.Regular.Zeros
public import JainFirst.Unconditional.Polygon.Regular.Dimension
public import JainFirst.Unconditional.Perturbation.RegularityPremises
public import JainFirst.Unconditional.Polygon.Orbit.SelectedStableLaw
public import JainFirst.Unconditional.Polygon.Chart.OrbitLaw
public import JainFirst.Unconditional.Polygon.Orbit.SelectedNormalize
public import JainFirst.Unconditional.Polygon.Orbit.TransportUniform

/-!
# Coherent polygon regularity of the selected family (node `polygon-regularity`)

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9j (regularity of all moduli
spaces `M^{d+1}`, `d ≥ 2`: the linearized operator with the domain directions is onto), §9k and
Remark 9.9 (achieved within the consistent class by deformations supported in the free region,
Sard–Smale over a dense Banach space of deformations), Lemma 9.5 (consistency); McDuff–Salamon,
*J-holomorphic curves and symplectic topology*, Theorem 3.1.6 (ii), §3.2, Theorem A.5.1.

* **`selectedPolygonRegularity`** (the node statement, PR-1–PR-4 of `research/agents/polyreg/STATE.md`):
  (1) a countable native cover whose regular parameters form a residual set, and near every
  universal solution one chart of the cover represents all solutions of its profile at regular
  parameters as regular zeros of its literal section; (2) `{a | SelectedPolygonRegularAt G φ a}`
  is residual; (3) for EVERY parameter the family member has the frozen pair data and is realized
  coherent on the harmonic atlas with `J₀`; (4) the frozen pairs (arity one) are regular
  (`PairRegularityAcceptance` at `δ⋆` with the selected flows and gaps); (5) inside every residual
  set of parameters there is a regular one. So one coherent admissible parameter `a⋆` carries the
  regularity of every polygon moduli space (all dimensions, in particular zero and one) on the
  same native sections, and it can be chosen inside any further generic condition.
* **`selectedPolygonRegularAt_dimension`**: at such a parameter every normalized native polygon is
  a regular zero `b` of a native chart near which the zero set of the literal section is a chart
  onto an open subset of `ℝ^k`, `k = index (centreDerivative) + (n - 2)`, inside the universal
  neighbourhood; for `k = 0` the zero `b` is isolated (zero-dimensional regularity), for `k = 1`
  the chart is one-dimensional.
* **`selectedZeroRegular_of_polygonRegularAt`** (consumer adapter for `polygon-count-parity`):
  with the centre parity of the native charts (`SelectedNativeChart.CentreParity`, the mod-2
  content of `polygon-index`, NOT proved here) polygon regularity gives the zero input
  `Orbit.SelectedZeroRegular G φ a` of the stable orbit law; `stableOrbitLaw_of_polygonRegularAt`
  composes it with `Orbit.stableOrbitLaw_selected` and the proved `Orbit.selected_hE` (consumer
  form check only; the parity stays a hypothesis).
* `stableOrbitLaw_of_mem_selectedRegular`: the literal regular set of
  `NativeInterface.V2.CoherentRegularityAcceptance` (HRE-5) already implies the stable degree law
  at every isolated orbit, i.e. index information. This is why that predicate is NOT the
  acceptance statement of this node (its realized charts carry the mod-2 index formula).
-/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Perturbation

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "Atlas" => affineNormalizedCenteredAtlas (Option V2.Label)
local notation "Transition" => affineNormalizedCenteredCornerTransition (Option V2.Label)
local notation "J₀" => V4.potentialProductStructure (Dart E)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Node `polygon-regularity`: coherent polygon regularity of the selected family.** -/
theorem selectedPolygonRegularity :
    (∃ cov : NativeCover G φ, {a | cov.RegularAt a} ∈ residual Λ ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s : UniversalSolution G φ hn X),
        ∃ j : cov.ι n hn X, ∀ᶠ t in 𝓝 s, t.profile = s.profile → cov.RegularAt t.a →
          ∃ b, RegularZero (cov.chart n hn X j) t.a t.d.val t.x t.z t.u b) ∧
    {a | SelectedPolygonRegularAt G φ a} ∈ residual Λ ∧
    (∀ a : Λ, (selectedGeometry G φ a).pairData = selectedPair G φ ∧
      V2.Coherent (selectedGeometry G φ a) Atlas Transition (fun _ ↦ J₀)) ∧
    (∀ X Y : Label, PairRegularityAcceptance (selectedPair G φ X Y) hσ
      (Chart.selectedBranes G φ X) (Chart.selectedBranes G φ Y) 4 (selectedWeight G φ)
      (selectedFlow G φ X Y) (selectedGap G φ X Y)) ∧
    ∀ S ∈ residual Λ, ∃ aStar ∈ S, SelectedPolygonRegularAt G φ aStar := by
  obtain ⟨cov⟩ := nonempty_nativeCover G φ
  refine ⟨⟨cov, cov.residual_regularAt, fun n hn X s ↦ cov.regularNear n hn X s⟩,
    residual_selectedPolygonRegularAt G φ,
    fun a ↦ ⟨selectedGeometry_pairData G φ a, selectedGeometry_realizedCoherent G φ a⟩,
    selectedGap_spec G φ, fun S hS ↦ exists_selectedPolygonRegularAt_mem G φ hS⟩

/-- **One coherent admissible regular parameter** (Baire): some `a⋆` at which the family member
is realized coherent with the frozen pairs and every stable polygon is a regular zero of a native
chart. -/
theorem exists_coherent_selectedPolygonRegularAt :
    ∃ aStar : Λ, SelectedPolygonRegularAt G φ aStar ∧
      (selectedGeometry G φ aStar).pairData = selectedPair G φ ∧
      V2.Coherent (selectedGeometry G φ aStar) Atlas Transition (fun _ ↦ J₀) := by
  obtain ⟨a, -, ha⟩ := exists_selectedPolygonRegularAt_mem G φ univ_mem
  exact ⟨a, ha, selectedGeometry_pairData G φ a, selectedGeometry_realizedCoherent G φ a⟩

/-- **Zero- and one-dimensional polygon regularity at a regular parameter**: every normalized
native polygon is a regular zero of a native chart, near which the zero set of the literal section
is a chart of dimension `k = index (centreDerivative) + (n - 2)`; isolated when `k = 0`. -/
theorem selectedPolygonRegularAt_dimension {a : Λ} (ha : SelectedPolygonRegularAt G φ a)
    (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d : NormalizedDomain n)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d.val)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ a).endPaths X x z)) :
    ∃ (c : CentredChart G φ hn X) (b : c.chart.W × (Fin (n - 2) → ℝ)) (k : ℕ)
      (e : OpenPartialHomeomorph ↥{y | c.chart.sectionMap (a, y) = 0} (Fin k → ℝ)),
      RegularZero c a d.val x z u b ∧ (k : ℤ) = c.2.model.centreDerivative.index + (n - 2 : ℕ) ∧
      (∃ hb : c.chart.sectionMap (a, b) = 0,
        (⟨b, hb⟩ : ↥{y | c.chart.sectionMap (a, y) = 0}) ∈ e.source) ∧
      (∀ y ∈ e.source, (a, y.val) ∈ c.chart.U) ∧
      (k = 0 → ¬ AccPt b (𝓟 {y | c.chart.sectionMap (a, y) = 0})) := by
  obtain ⟨c, b, hb⟩ := ha n hn X d x z u
  obtain ⟨k, e, hk, hbe, hU⟩ := hb.exists_chart
  refine ⟨c, b, k, e, hb, hk, ⟨hb.2.1, hbe⟩, hU, fun h0 ↦ hb.not_accPt_of_index_eq_zero ?_⟩
  rw [← hk, h0, Nat.cast_zero]

/-- **Consumer adapter (`polygon-count-parity`)**: with the centre parity of every native chart
(the mod-2 index of `polygon-index`, a hypothesis here), polygon regularity at `a` gives the zero
input `Orbit.SelectedZeroRegular G φ a` of the stable orbit law. INTERMEDIATE in the parity. -/
theorem selectedZeroRegular_of_polygonRegularAt
    (hpar : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
      (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.CentreParity)
    {a : Λ} (ha : SelectedPolygonRegularAt G φ a) : Orbit.SelectedZeroRegular G φ a := by
  intro n hn X d x z u
  obtain ⟨c, b, hbU, hb0, hx, hz, hdom, hEq, -, hsurj, -⟩ := ha n hn X d x z u
  exact c.chart.selectedZeroRegularAt_of_covers G φ (hpar n hn X c.1 c.2) a d.val x z u b hbU hb0
    hx hz hdom hEq hsurj

/-- **Consumer form check**: with the centre parity of the native charts (hypothesis), polygon
regularity at `a` gives the stable orbit law of `D⋆ a`. INTERMEDIATE in the parity. -/
theorem stableOrbitLaw_of_polygonRegularAt
    (hpar : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
      (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.CentreParity)
    {a : Λ} (ha : SelectedPolygonRegularAt G φ a) :
    Chart.StableOrbitLaw (selectedGeometry G φ a) :=
  Orbit.stableOrbitLaw_selected G φ a (selectedZeroRegular_of_polygonRegularAt G φ hpar ha)
    Orbit.selected_hE

/-- **The literal regular set of `CoherentRegularityAcceptance` carries index information**:
membership gives the stable degree law at every isolated orbit (through the mod-2 index clause of
`PolygonChart.Realized`). Evidence that `selectedRegular G φ ∈ residual Λ` is not a pure
transversality statement. -/
theorem stableOrbitLaw_of_mem_selectedRegular {q : Λ} (hq : q ∈ selectedRegular G φ) :
    Chart.StableOrbitLaw (selectedGeometry G φ q) :=
  Chart.stableOrbitLaw_of_polygonRegularityAcceptance _ fun n hn X x z ↦
    ⟨4, inferInstance, Chart.selectedBranes G φ, selectedWeight G φ, _, hq (n + 2) hn X x z⟩

end JainFirst.Unconditional.Polygon.Regular
