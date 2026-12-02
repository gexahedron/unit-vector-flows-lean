module

public import JainFirst.Unconditional.Polygon.Index.CentreParity
public import JainFirst.Unconditional.Polygon.Regular.Node
public import JainFirst.Unconditional.Polygon.Recover.Recovery
import all JainFirst.Unconditional.Polygon.Chart.SelectedRealized

/-!
# Node `polygon-index`: the index of the actual polygon operator

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §12a, (12.2)–(12.3) (printed pp. 176–177). With the centre
parity of every shared selected native chart (`SelectedNativeChart.centreParity`, `Index/CentreParity.lean`) the
statements of the regularity, recovery and coverage packages that carried the parity as a named hypothesis hold
without it:

* `selectedExactParityCharts`, `selectedNativeCharts`, `selectedLocalCoverage`, `selectedUniversalCoverage`: the
  covering statements of `Cover/LocalReduction.lean` and `Recover/NativeCoverage.lean`;
* **`selectedRegular_residual`**: the literal regular set of `CoherentRegularityAcceptance` is residual. At each of
  its parameters every stable polygon moduli space is covered by charts that are `PolygonChart.Realized`: at every
  zero the full derivative `A` and its fixed-domain part are Fredholm, `index A = index fixed + n - 2` (the domain
  parameters) and `(index A : ZMod 2) = Σ deg (x i) - deg z + n`;
* **`exists_coherentRegularityAcceptance`**: `CoherentRegularityAcceptance` holds at some parameter;
* `selectedZeroRegular_of_regularAt`, `stableOrbitLaw_of_regularAt`: the consumer forms of `Regular/Acceptance.lean`;
* **`polygonIndex_node`**: the node statement, which also records the strip case: the translation quotient
  (`StripIndexRealization`, inside `PairRegularityAcceptance`) and the strip parity (`PairIndexParityAcceptance`) of
  every selected pair, both proved in `Spec/SelectedPair.lean`.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Perturbation
  JainFirst.Unconditional.Polygon.Regular JainFirst.Unconditional.Polygon.Recover

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "Atlas" => affineNormalizedCenteredAtlas (Option V2.Label)
local notation "Transition" => affineNormalizedCenteredCornerTransition (Option V2.Label)
local notation "J₀" => V4.potentialProductStructure (Dart E)

/-- **Every native chart at every universal solution has the centre parity.** -/
theorem nativeChart_centreParity (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
    (s₀ : UniversalSolution G φ hn X)
    (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u) : c.CentreParity :=
  c.centreParity

/-- **Exact universal charts with the centre parity exist at every normalized universal solution.** -/
theorem selectedExactParityCharts : SelectedExactParityCharts G φ :=
  selectedExactParityCharts_of_nativeParity G φ fun _ _ _ _ _ _ _ _ c ↦ c.centreParity

/-- **Native charts with parity and recovery exist at every universal solution.** -/
theorem selectedNativeCharts : SelectedNativeCharts G φ :=
  selectedNativeCharts_of_parity G φ (nativeChart_centreParity G φ)

/-- **Local coverage of the universal solution set.** -/
theorem selectedLocalCoverage : SelectedLocalCoverage G φ :=
  selectedLocalCoverage_of_nativeParity G φ (nativeChart_centreParity G φ)

/-- **Universal coverage by countably many charts with the centre parity.** -/
theorem selectedUniversalCoverage : SelectedUniversalCoverage G φ :=
  selectedUniversalCoverage_of_nativeParity G φ (nativeChart_centreParity G φ)

/-- **The literal regular set of `CoherentRegularityAcceptance` is residual**: at a residual set of parameters every
stable polygon moduli space is covered by realized charts, with the index law `index A = index fixed + n - 2` and the
parity `(index A : ZMod 2) = Σ deg (x i) - deg z + n` at every zero. -/
theorem selectedRegular_residual : selectedRegular G φ ∈ residual Λ :=
  selectedRegular_residual_of_centreParity G φ (nativeChart_centreParity G φ)

/-- **`CoherentRegularityAcceptance` holds at some parameter.** -/
theorem exists_coherentRegularityAcceptance :
    ∃ chosen : Λ, CoherentRegularityAcceptance (selectedGeometry G φ) chosen hσ
      (Chart.selectedBranes G φ) 4 (selectedWeight G φ) (selectedFlow G φ) (selectedPair G φ)
      (selectedGap G φ) (selectedActualGap G φ) Atlas Transition (fun _ ↦ J₀) :=
  coherentRegularityAcceptance_of_centreParity G φ (nativeChart_centreParity G φ)

/-- **Polygon regularity at a parameter gives the zero input of the stable orbit law.** -/
theorem selectedZeroRegular_of_regularAt {a : Λ} (ha : SelectedPolygonRegularAt G φ a) :
    Orbit.SelectedZeroRegular G φ a :=
  selectedZeroRegular_of_polygonRegularAt G φ (nativeChart_centreParity G φ) ha

/-- **Polygon regularity at a parameter gives the stable orbit law** of the selected geometry there. -/
theorem stableOrbitLaw_of_regularAt {a : Λ} (ha : SelectedPolygonRegularAt G φ a) :
    Chart.StableOrbitLaw (selectedGeometry G φ a) :=
  stableOrbitLaw_of_polygonRegularAt G φ (nativeChart_centreParity G φ) ha

/-- **Node `polygon-index`.** For the selected data:

1. every shared selected native chart has the centre parity: the index of its fixed-domain derivative at the centre
   is congruent modulo two to the sum of the input degrees minus the output degree;
2. the regular set of `CoherentRegularityAcceptance` is residual: there every stable polygon moduli space is covered
   by realized charts, with `index A = index fixed + n - 2` and `(index A : ZMod 2) = Σ deg (x i) - deg z + n` at
   every zero;
3. every selected pair has realized strip charts, in which the sliced derivative has index `index fixed - 1` (the
   translation quotient);
4. at every strip of every selected pair the index of the full-state derivative is congruent modulo two to the degree
   of the input minus the degree of the output. -/
theorem polygonIndex_node :
    (∀ (a : Λ) (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d₀ : NormalizedDomain n)
      (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
      (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
      (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
        ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z))
      (c : SelectedNativeChart G φ a hn X d₀ x z u), c.CentreParity) ∧
    selectedRegular G φ ∈ residual Λ ∧
    (∀ X Y : Label, PairRegularityAcceptance (selectedPair G φ X Y) hσ
      (Chart.selectedBranes G φ X) (Chart.selectedBranes G φ Y) 4 (selectedWeight G φ)
      (selectedFlow G φ X Y) (selectedGap G φ X Y)) ∧
    ∀ X Y : Label, PairIndexParityAcceptance (selectedPair G φ X Y)
      (L₀ := V2.decoratedLabels G X) (L₁ := V2.decoratedLabels G Y)
      (Chart.selectedBranes G φ X) (Chart.selectedBranes G φ Y) 4 (selectedWeight G φ)
      (selectedDegree G φ X Y) :=
  ⟨fun _ _ _ _ _ _ _ _ c ↦ c.centreParity, selectedRegular_residual G φ,
    (polygonRegularity_node G φ).2.2.1, fun X Y ↦ selectedPair_indexParityAcceptance G φ X Y⟩

end JainFirst.Unconditional.Polygon.Index
