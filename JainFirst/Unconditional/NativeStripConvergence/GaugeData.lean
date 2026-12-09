module

public import JainFirst.Unconditional.Extraction.StripChainExtraction
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import JainFirst.Floer.V4.Cards.NodesDomains

/-!
# Native strip convergence, G1: the gauge data of native convergence to a strip chain

Blueprint action `collar-coverage--native-strip-convergence`.

`ChainGaugeData y v u` lists exactly the consequences of the native convergence
`ParametrizedConverges … u (stripChainBuilding D J hU y v)` (`NativeInterface/V2/Boundary.lean`)
that the strip reading (Möbius analysis of the gauges, centres) uses, stated for the literal
objects of the chain building (`Extraction/StripChain.lean`): gauges `r i m` of the levels with

* `map`: smooth convergence of `u m ∘ r i m` to the level map in every sphere chart on the
  punctured disc of the level (`AllChartMapConverges`, the first clause of native convergence);
* `domain`: compact subsets of the punctured disc of the level are eventually sent into the
  punctured disc of `u m`;
* `side`: compact subsets of a labelled side of the level are eventually sent into a side of
  `u m` with the same label;
* `collapseDown`, `collapseUp`: collapse of the relative gauges across every chord break;
* `external`: the external-end clause, specialized to the chain (ends `[y i, y (i+1)]`, end
  points the two punctures);
* `energy`, `classEq`: energy convergence and eventual class.

The equation clause, the node clauses (there are no nodes) and the affine smooth clause (the
identity chart of `map`) are not used. `chainGaugeData_of_parametrizedConverges` proves the
data from native convergence to the chain building.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {a b : O}

/-- The clauses of native convergence to a strip chain used by the strip reading, for given
gauges `r i m` of the levels `i`. -/
structure ChainGauges {N : ℕ} (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0))
    (r : Fin (N + 1) → ℕ → SphereAutomorphism) : Prop where
  /-- Smooth convergence in every sphere chart on the punctured disc of each level. -/
  map : ∀ i, AllChartMapConverges (I := I)
    (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
    (fun w ↦ w.elim ((v i).val.2.solution.toFun 0) (v i).val.2.solution.toFun) (r i)
    ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' (v i).val.1.surface)
  /-- Compact subsets of the punctured disc of a level eventually land in the punctured disc. -/
  domain : ∀ i (K : Set ℂ), IsCompact K → K ⊆ (v i).val.1.surface →
    ∀ᶠ m in atTop, ∀ w ∈ K,
      r i m (w : OnePoint ℂ) ∈ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface
  /-- Compact subsets of the side `j` of a level eventually land in a side with the same label. -/
  side : ∀ i (j : Fin 2) (K : Set ℂ), IsCompact K → K ⊆ (v i).val.1.side j →
    ∀ᶠ m in atTop, ∀ w ∈ K, ∃ j' : Fin 2,
      Floer.FloerGeometry.sideLabels ![a, b] j' = Floer.FloerGeometry.sideLabels ![a, b] j ∧
      ((r i m (w : OnePoint ℂ)).elim 0 id) ∈ (u m).val.1.side j'
  /-- Across the break `e`, the lower level sees the upper level collapse onto its input. -/
  collapseDown : ∀ e : Fin N,
    Collapses (fun m w ↦ (r e.castSucc m).symm (r e.succ m w))
      ((v e.succ).val.1.puncture 0 : OnePoint ℂ) ((v e.castSucc).val.1.puncture 1 : OnePoint ℂ)
  /-- Across the break `e`, the upper level sees the lower level collapse onto its output. -/
  collapseUp : ∀ e : Fin N,
    Collapses (fun m w ↦ (r e.succ m).symm (r e.castSucc m w))
      ((v e.castSucc).val.1.puncture 1 : OnePoint ℂ) ((v e.succ).val.1.puncture 0 : OnePoint ℂ)
  /-- The external-end clause of the chain: the two free ends are external, matched with the
  chords of the sequence, and the punctures of `u m` converge under the inverse gauges. -/
  external : ∃ ext : Fin 2 → Fin (N + 1) × ℕ, Function.Injective ext ∧
    (∀ i, ([(y (ext i).1.castSucc).val, (y (ext i).1.succ).val] :
        List C(ChordInterval, M))[(ext i).2]? =
      some (D.endPaths ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) i)) ∧
    (∀ (w : Fin (N + 1)) (k : ℕ), k < 2 →
      (∀ e : Fin N, ¬ (e.castSucc = w ∧ 1 = k) ∧ ¬ (e.succ = w ∧ 0 = k)) →
      ∃ j, ext j = (w, k)) ∧
    ∀ i (h : (ext i).2 < 2),
      Tendsto (fun m ↦ (r (ext i).1 m).symm ((u m).val.1.puncture i : OnePoint ℂ)) atTop
        (𝓝 ((v (ext i).1).val.1.puncture ⟨(ext i).2, h⟩ : OnePoint ℂ))
  /-- Energy convergence. -/
  energy : Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop
    (𝓝 (∑ i, (v i).val.2.solution.energy))
  /-- Eventual class. -/
  classEq : ∀ᶠ m in atTop,
    D.configurationClass ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) (u m) =
      ∑ i, D.configurationClass ![a, b] (unaryInputs D a b (y i.succ)) (y i.castSucc) (v i)

/-- **The gauge data of native convergence to a strip chain**: some gauges satisfy
`ChainGauges`. -/
def ChainGaugeData {N : ℕ} (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0)) :
    Prop :=
  ∃ r : Fin (N + 1) → ℕ → SphereAutomorphism, ChainGauges (I := I) y v u r

variable {J : O → SmoothAlmostComplexStructure I M}

theorem chain_endPoint_one {N : ℕ} {y : Fin (N + 2) → D.Generators a b} {v : ChainLevels D y}
    {i : Fin (N + 1)} {p : OnePoint ℂ}
    (h : ((stripChainData D J y v).component i).endPoint D J 1 = some p) :
    ((v i).val.1.puncture 1 : OnePoint ℂ) = p := by
  rw [stripChain_endPoint, dite_eq_left (show 1 < 2 by norm_num), Option.some_inj] at h
  exact h

theorem chain_endPoint_zero {N : ℕ} {y : Fin (N + 2) → D.Generators a b} {v : ChainLevels D y}
    {i : Fin (N + 1)} {p : OnePoint ℂ}
    (h : ((stripChainData D J y v).component i).endPoint D J 0 = some p) :
    ((v i).val.1.puncture 0 : OnePoint ℂ) = p := by
  rw [stripChain_endPoint, dite_eq_left (show 0 < 2 by norm_num), Option.some_inj] at h
  exact h

/-- **G1.** Native convergence to the chain building gives the gauge data. -/
theorem chainGaugeData_of_parametrizedConverges (hU : UnaryComponentStable D J) {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0))
    (h : ParametrizedConverges D J ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) u
      (stripChainBuilding D J hU y v)) :
    ChainGaugeData (I := I) y v u := by
  obtain ⟨r, h1, -, -, -, h5, h6, h7, h8, -, h10, h11⟩ := h
  refine ⟨r, ⟨fun i ↦ ?_, fun i K hK hKS ↦ ?_, fun i j K hK hKS ↦ ?_, fun e ↦ ?_, fun e ↦ ?_,
    ?_, h10, h11⟩⟩
  · have h1i := h1 i
    rwa [buildingLocus_stripChain] at h1i
  · exact h5 i K hK (by rw [smoothBuildingLocus_stripChain]; exact hKS)
  · have hKS' : K ⊆ smoothBuildingLocus D J (stripChainBuilding D J hU y v) i := by
      rw [smoothBuildingLocus_stripChain]
      exact fun w hw ↦ PolygonDomain.side_subset_surface _ j (hKS hw)
    exact h8 i (Floer.FloerGeometry.sideLabels ![a, b] j) K hK hKS'
      (fun w hw ↦ ⟨w, ⟨j, rfl, hKS hw⟩, rfl⟩)
  · obtain ⟨p, q, hp, hq, hc, -⟩ := h6 e 1 0 rfl
    obtain rfl := chain_endPoint_one (y := y) (v := v) (i := e.castSucc) hp
    obtain rfl := chain_endPoint_zero (y := y) (v := v) (i := e.succ) hq
    exact hc
  · obtain ⟨p, q, hp, hq, -, hc⟩ := h6 e 1 0 rfl
    obtain rfl := chain_endPoint_one (y := y) (v := v) (i := e.castSucc) hp
    obtain rfl := chain_endPoint_zero (y := y) (v := v) (i := e.succ) hq
    exact hc
  · obtain ⟨ext, hinj, hends, hcov, hlim, -⟩ := h7
    refine ⟨ext, hinj, hends, fun w k hk hfree ↦ ?_, fun i hi ↦ ?_⟩
    · refine hcov w k ([(y w.castSucc).val, (y w.succ).val] : List C(ChordInterval, M))[k]
        ?_ ?_
      · exact List.getElem?_eq_getElem (by change k < 2; exact hk)
      · intro e k' l' hl
        cases hl
        exact hfree e
    · exact hlim i _ (dite_eq_left hi)

end JainFirst.Unconditional.NativeStripConvergence
