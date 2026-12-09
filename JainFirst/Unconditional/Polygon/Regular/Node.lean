module

public import JainFirst.Unconditional.Polygon.Regular.RealizedChart
public import JainFirst.Unconditional.Polygon.Regular.Acceptance
import all JainFirst.NativeInterface.V2.Analysis

/-!
# Node `polygon-regularity`: one coherent admissible parameter with realized regular charts

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9j (regularity of all moduli
spaces `M^{d+1}`, `d ≥ 2`), §9k and Remark 9.9 (generic consistent data by Sard–Smale), Lemma 9.5;
McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Theorem 3.1.6 (i)–(ii) with its proof
in §3.2 (regular parameters form a residual set; at a regular parameter the moduli space is a
manifold charted by the zero sets of the section in slices), Theorem A.3.3, Theorem A.5.1.

* `selectedRegularExceptParity G φ`: exactly `Perturbation.selectedRegular G φ` (the regular set of
  `CoherentRegularityAcceptance`) with `PolygonRegularityAcceptance` replaced by its parity-free
  version `PolygonRegularityAcceptanceExceptParity` (same data: exponent `4`, selected branes, weight
  `δ⋆`, the actual chord gaps).
* `goodCover_charts`: at a regular parameter of a good cover, for every stable profile and chords,
  a set of native polygon charts of the literal sections, each `RealizedExceptParity`, covering the
  actual moduli space `(D⋆ q).Moduli X x z`, and satisfying `ParityFormula` whenever every native
  chart has the centre parity.
* **`selectedRegularExceptParity_residual`**: `selectedRegularExceptParity G φ ∈ residual Λ`.
* **`polygonRegularity_node`** (the node statement): the residual set of parameters at which the
  selected family is parity-free regular (realized charts covering every stable moduli space) AND
  every normalized native polygon is a regular zero of a native chart (`SelectedPolygonRegularAt`,
  whose dimension statement is `selectedPolygonRegularAt_dimension`); realized coherence with the
  frozen pair data at every parameter; regularity of the sixteen frozen pairs; a regular parameter
  inside every residual set.
* **`selectedRegular_residual_of_centreParity`** (adapter for `polygon-index`): if every native chart
  has the centre parity (`SelectedNativeChart.CentreParity`, NOT proved here), then the literal
  `Perturbation.selectedRegular G φ` is residual (the same charts are `Realized`), hence
  `coherentRegularityAcceptance_of_centreParity`.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Perturbation

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "Atlas" => affineNormalizedCenteredAtlas (Option V2.Label)
local notation "Transition" => affineNormalizedCenteredCornerTransition (Option V2.Label)
local notation "J₀" => V4.potentialProductStructure (Dart E)

/-- **The parity-free regular set** (`Perturbation.selectedRegular` with `RealizedExceptParity`). -/
def selectedRegularExceptParity : Set Λ :=
  {q | ∀ n (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
    (x : ∀ i : Fin n, (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last n))),
      PolygonRegularityAcceptanceExceptParity (selectedGeometry G φ q) X x z 4 hn
        (Chart.selectedBranes G φ) (selectedWeight G φ)
        (Fin.cases (selectedActualGap G φ q _ _ z) (fun i ↦ selectedActualGap G φ q _ _ (x i)))}

variable {G φ}

/-- Every moduli point is the point of a configuration. -/
theorem exists_moduliPoint_eq {q : Λ} {n : ℕ} {X : Fin (n + 1) → Label}
    {x : ∀ i : Fin n, (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last n))}
    (u : (selectedGeometry G φ q).Moduli X x z) :
    ∃ v, moduliPoint (selectedGeometry G φ q) X x z v = u := by
  obtain ⟨v, rfl⟩ := Quotient.exists_rep u
  exact ⟨v, rfl⟩

/-- The actual gaps are admissible above `δ⋆`. -/
theorem selectedActualGap_admissible (q : Λ) (Y Z : Label)
    (g : (selectedGeometry G φ q).Generators Y Z) :
    AdmissibleWeight (selectedWeight G φ) (selectedActualGap G φ q Y Z g) :=
  ((selectedGap_spec G φ Y Z).2.2.2.2.2.2.2.1 _).1

private theorem exists_polygon_of_eq₅ {n : ℕ} {X : Fin (n + 1) → Label} (a : Λ)
    {d d' : PolygonDomain n} (hd : d' = d)
    {e : Fin (n + 1) → C(ChordInterval, Dart E → UnitSphere)}
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e) :
    ∃ w : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d')
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e, w.toFun = u.toFun := by
  subst hd
  exact ⟨u, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Realized native charts covering the moduli space at a regular parameter** (arity `m + 2`). -/
theorem goodCover_charts (cov : GoodCover G φ) {q : Λ} (hq : cov.RegularAt q) {m : ℕ}
    (hn : 2 ≤ m + 2) (X : Fin (m + 3) → Label)
    (x : ∀ i : Fin (m + 2), (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last (m + 2))))
    (gap : Fin (m + 3) → ℝ) (hgap : selectedWeight G φ < gap 0) :
    ∃ charts : Set (PolygonChart (selectedGeometry G φ q) X x z 4),
      (∀ C ∈ charts, C.RealizedExceptParity (selectedGeometry G φ q) X x z hn
        (Chart.selectedBranes G φ) (selectedWeight G φ) gap) ∧
      ((∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
          (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.CentreParity) →
        ∀ C ∈ charts, C.ParityFormula (selectedGeometry G φ q) X x z) ∧
      ∀ u : (selectedGeometry G φ q).Moduli X x z, ∃ C ∈ charts, u ∈ C.quotientChart.target := by
  classical
  -- the chart attached to a cover chart with matching chords and a zero in its good region
  let Data := Σ j : cov.ι (m + 2) hn X,
    PLift ((∀ i, x i = selectedGeneratorsSeedEquiv G φ (cov.chart (m + 2) hn X j).1.a q _ _
        ((cov.chart (m + 2) hn X j).1.x i)) ∧
      z = selectedGeneratorsSeedEquiv G φ (cov.chart (m + 2) hn X j).1.a q _ _
        (cov.chart (m + 2) hn X j).1.z) ×
    {b // b ∈ goodRegion (cov.chart (m + 2) hn X j) q ∧
      (cov.chart (m + 2) hn X j).2.model.sectionMap (q, b) = 0}
  have hex : ∀ k : Data, ∃ C : PolygonChart (selectedGeometry G φ q) X x z 4,
      C.RealizedExceptParity (selectedGeometry G φ q) X x z hn (Chart.selectedBranes G φ)
        (selectedWeight G φ) gap ∧
      (∀ (b : {b // b ∈ goodRegion (cov.chart (m + 2) hn X k.1) q ∧
          (cov.chart (m + 2) hn X k.1).2.model.sectionMap (q, b) = 0})
        (v : (selectedGeometry G φ q).Configurations X x z),
        v.val.1 = (harmonicNormalizedSource hn (cov.chart (m + 2) hn X k.1).1.d).domain b.val.2 →
        EqOn v.val.2.solution.toFun ((cov.chart (m + 2) hn X k.1).2.model.T.map b.val.1 ∘
          (harmonicNormalizedSource hn (cov.chart (m + 2) hn X k.1).1.d).discTransportInverse
            b.val.2) v.val.1.surface →
        moduliPoint (selectedGeometry G φ q) X x z v ∈ C.quotientChart.target) ∧
      ((cov.chart (m + 2) hn X k.1).2.CentreParity →
        C.ParityFormula (selectedGeometry G φ q) X x z) :=
    fun k ↦ exists_goodRealizedChart cov hq k.1 k.2.1.down.1 k.2.1.down.2 k.2.2 gap hgap
  choose chartOf hreal hcov hpar using hex
  refine ⟨range chartOf, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hreal k
  · rintro hall _ ⟨k, rfl⟩
    exact hpar k (hall _ _ _ _ _)
  · intro u
    obtain ⟨v, rfl⟩ := exists_moduliPoint_eq u
    set s := normalizedSolution G φ (hn := hn) q v with hs
    obtain ⟨j, hjprof, hj⟩ := cov.covers (m + 2) hn X s
    set c := cov.chart (m + 2) hn X j with hc
    obtain ⟨-, ξ, hU, hgood, hEq⟩ := hj.self_of_nhds rfl
    obtain ⟨hx, hz⟩ := chords_of_profile c.2.toUniversalChart c.1 s
      c.2.toUniversalChart_centredAt hjprof.symm
    have hdom : (harmonicNormalizedSource hn c.1.d).domain (domainParameter hn s.d) = s.d.val :=
      source_domain_domainParameter hn c.1.d s.d
    have hbV : (ξ, domainParameter hn s.d) ∈ c.2.model.valueRegion c.2.valueRadius := (c.2.U_subset hU).2
    obtain ⟨w, hw⟩ := exists_polygon_of_eq₅ (G := G) (φ := φ) (X := X) q hdom s.u
    have hzero : c.2.model.sectionMap (q, (ξ, domainParameter hn s.d)) = 0 := by
      refine c.2.exact (ξ, domainParameter hn s.d) hbV.1 hbV.2 q _ w ?_
      intro y hy
      rw [hw]
      exact (hEq (hdom ▸ hy)).symm
    have hconf_dom : s.toConfiguration.val.1 =
        (harmonicNormalizedSource hn c.1.d).domain (domainParameter hn s.d) := hdom.symm
    have hconf_sol : EqOn s.toConfiguration.val.2.solution.toFun
        (c.2.model.T.map ξ ∘ (harmonicNormalizedSource hn c.1.d).discTransportInverse
          (domainParameter hn s.d)) s.toConfiguration.val.1.surface := by
      intro y hy
      rw [UniversalSolution.toConfiguration_solution]
      exact (hEq hy).symm
    have hmod : moduliPoint (selectedGeometry G φ q) X x z s.toConfiguration =
        moduliPoint (selectedGeometry G φ q) X x z v := moduliPoint_normalizedSolution v
    let b : {b // b ∈ goodRegion c q ∧ c.2.model.sectionMap (q, b) = 0} :=
      ⟨(ξ, domainParameter hn s.d), ⟨hU, hgood⟩, hzero⟩
    let k : Data := ⟨j, ⟨⟨hx, hz⟩⟩, b⟩
    have hmem := hcov k b s.toConfiguration hconf_dom hconf_sol
    rw [hmod] at hmem
    exact ⟨chartOf k, mem_range_self k, hmem⟩

/-- The admissibility clauses of the acceptance with the actual gaps. -/
theorem actualGap_admissible (q : Λ) {n : ℕ} (X : Fin (n + 1) → Label)
    (x : ∀ i : Fin n, (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last n))) (i : Fin (n + 1)) :
    AdmissibleWeight (selectedWeight G φ)
      ((Fin.cases (selectedActualGap G φ q _ _ z) (fun i ↦ selectedActualGap G φ q _ _ (x i)) :
        Fin (n + 1) → ℝ) i) := by
  cases i using Fin.cases with
  | zero => exact selectedActualGap_admissible q _ _ z
  | succ k => exact selectedActualGap_admissible q _ _ (x k)

/-- **At a regular parameter of a good cover the selected family is parity-free regular**, and it is
regular in the literal sense when every native chart has the centre parity. -/
theorem mem_selectedRegular_of_regularAt (cov : GoodCover G φ) {q : Λ} (hq : cov.RegularAt q) :
    q ∈ selectedRegularExceptParity G φ ∧
      ((∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
          (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.CentreParity) →
        q ∈ selectedRegular G φ) := by
  have key : ∀ n (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
      (x : ∀ i : Fin n, (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ))
      (z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last n))),
      ∃ charts : Set (PolygonChart (selectedGeometry G φ q) X x z 4),
        (∀ C ∈ charts, C.RealizedExceptParity (selectedGeometry G φ q) X x z hn
          (Chart.selectedBranes G φ) (selectedWeight G φ)
          (Fin.cases (selectedActualGap G φ q _ _ z) (fun i ↦ selectedActualGap G φ q _ _ (x i)))) ∧
        ((∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
            (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.CentreParity) →
          ∀ C ∈ charts, C.ParityFormula (selectedGeometry G φ q) X x z) ∧
        ∀ u : (selectedGeometry G φ q).Moduli X x z, ∃ C ∈ charts, u ∈ C.quotientChart.target := by
    intro n hn X x z
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact goodCover_charts cov hq hn X x z _ (actualGap_admissible q X x z 0).2
  refine ⟨fun n hn X x z ↦ ?_, fun hall n hn X x z ↦ ?_⟩
  · obtain ⟨charts, hreal, -, hcov⟩ := key n hn X x z
    exact ⟨⟨by norm_num, by simp⟩, selectedWeight_pos G φ, actualGap_admissible q X x z, charts,
      hreal, hcov⟩
  · obtain ⟨charts, hreal, hpar, hcov⟩ := key n hn X x z
    exact polygonRegularityAcceptance_of_exceptParity _ X x z hn ⟨by norm_num, by simp⟩
      (selectedWeight_pos G φ) (actualGap_admissible q X x z) charts hreal (hpar hall) hcov

variable (G φ)

/-- **The parity-free regular set is residual.** -/
theorem selectedRegularExceptParity_residual : selectedRegularExceptParity G φ ∈ residual Λ := by
  obtain ⟨cov⟩ := nonempty_goodCover G φ
  filter_upwards [cov.residual_regularAt] with q hq
  exact (mem_selectedRegular_of_regularAt cov hq).1

/-- **Node `polygon-regularity`.** -/
theorem polygonRegularity_node :
    {a | a ∈ selectedRegularExceptParity G φ ∧ SelectedPolygonRegularAt G φ a} ∈ residual Λ ∧
    (∀ a : Λ, (selectedGeometry G φ a).pairData = selectedPair G φ ∧
      V2.Coherent (selectedGeometry G φ a) Atlas Transition (fun _ ↦ J₀)) ∧
    (∀ X Y : Label, PairRegularityAcceptance (selectedPair G φ X Y) hσ
      (Chart.selectedBranes G φ X) (Chart.selectedBranes G φ Y) 4 (selectedWeight G φ)
      (selectedFlow G φ X Y) (selectedGap G φ X Y)) ∧
    ∀ S ∈ residual Λ, ∃ aStar ∈ S, aStar ∈ selectedRegularExceptParity G φ ∧
      SelectedPolygonRegularAt G φ aStar := by
  have hres : {a | a ∈ selectedRegularExceptParity G φ ∧ SelectedPolygonRegularAt G φ a} ∈
      residual Λ :=
    inter_mem (selectedRegularExceptParity_residual G φ) (residual_selectedPolygonRegularAt G φ)
  refine ⟨hres, fun a ↦ ⟨selectedGeometry_pairData G φ a, selectedGeometry_realizedCoherent G φ a⟩,
    selectedGap_spec G φ, fun S hS ↦ ?_⟩
  obtain ⟨a, ha⟩ := (dense_of_mem_residual (inter_mem hS hres)).nonempty
  exact ⟨a, ha.1, ha.2⟩

/-- **One coherent admissible parameter with realized parity-free regular charts.** -/
theorem exists_coherent_regularExceptParity :
    ∃ aStar : Λ, aStar ∈ selectedRegularExceptParity G φ ∧ SelectedPolygonRegularAt G φ aStar ∧
      (selectedGeometry G φ aStar).pairData = selectedPair G φ ∧
      V2.Coherent (selectedGeometry G φ aStar) Atlas Transition (fun _ ↦ J₀) := by
  obtain ⟨-, hcoh, -, hS⟩ := polygonRegularity_node G φ
  obtain ⟨a, -, ha, ha'⟩ := hS univ univ_mem
  exact ⟨a, ha, ha', hcoh a⟩

/-- **Adapter for `polygon-index`**: with the centre parity of every native chart (hypothesis),
the literal regular set of `CoherentRegularityAcceptance` is residual. -/
theorem selectedRegular_residual_of_centreParity
    (hpar : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
      (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.CentreParity) :
    selectedRegular G φ ∈ residual Λ := by
  obtain ⟨cov⟩ := nonempty_goodCover G φ
  filter_upwards [cov.residual_regularAt] with q hq
  exact (mem_selectedRegular_of_regularAt cov hq).2 hpar

/-- **Adapter for `polygon-index`**: with the centre parity of every native chart (hypothesis),
`CoherentRegularityAcceptance` holds at some parameter (INTERMEDIATE in the parity). -/
theorem coherentRegularityAcceptance_of_centreParity
    (hpar : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X)
      (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u), c.CentreParity) :
    ∃ chosen : Λ, CoherentRegularityAcceptance (selectedGeometry G φ) chosen hσ
      (Chart.selectedBranes G φ) 4 (selectedWeight G φ) (selectedFlow G φ) (selectedPair G φ)
      (selectedGap G φ) (selectedActualGap G φ) Atlas Transition (fun _ ↦ J₀) := by
  have hres := selectedRegular_residual_of_centreParity G φ hpar
  obtain ⟨a, ha⟩ := (dense_of_mem_residual hres).nonempty
  exact ⟨a, selectedFamily_coherentRegularityAcceptance_of_regular G φ hres ha⟩

end JainFirst.Unconditional.Polygon.Regular
