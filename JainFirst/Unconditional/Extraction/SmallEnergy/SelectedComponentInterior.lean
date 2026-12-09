module

public import JainFirst.Unconditional.Extraction.SmallEnergy.ComponentChartData
public import JainFirst.Unconditional.Extraction.SmallEnergy.NativeBoundaryData
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedInterior
import all JainFirst.Unconditional.Extraction.SmallEnergy.NativeReparametrization
import all JainFirst.Unconditional.Extraction.SmallEnergy.ComponentWindowData

/-! Small-energy estimates on the actual selected polygons in interior component windows. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (enumeration : ∀ v, Fin 3 ≃ G.Incident v) (a : V5.Native.HamiltonianSeedParameters)

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Dₛ" => Polygon.selectedGeometry G enumeration a
local notation "formₛ" => sphereProductForm (Dart E)

/-- Uniform small-energy control on an interior window of an actual selected
stable component. The threshold is chosen before the polygon and radius.
The energy on the right is the native polygon energy on the exact image of the ball. -/
theorem selectedComponent_smallEnergy_interior {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Fin (n + 2) → Option V2.Label) (Y : Fin (m + 2) → Option V2.Label)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) {π : Fin (n + 2) → Fin (m + 2)}
    (hφ : V4.ComponentLimit X Y ds d φ π)
    (g : ℂ → ℂ) {U W : Set Point} (hU : IsOpen U) (hW : IsCompact W) (hWU : W ⊆ U)
    (hg : ∀ q ∈ U, ContDiffAt ℝ ∞ g (Complex.equivRealProdCLM.symm q))
    (hhol : ∀ q ∈ U, DifferentiableAt ℂ g (Complex.equivRealProdCLM.symm q))
    (hmap : MapsTo (toReal g) U openDisc) (hinj : InjOn (toReal g) U) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (k : ℕ),
      ∀ (chord : Fin (n + 2) → C(ChordInterval, Mₛ))
        (u : Polygon ((Dₛ).polygonData (n + 1) X (ds k))
          (fun i ↦ V2.decoratedLabels G (FloerGeometry.sideLabels X i)) chord)
        ⦃z : Point⦄ ⦃r : ℝ⦄, 0 < r → ball z r ⊆ W →
      let f := componentGaugeExtension (φ k) ∘ g
      let mass := r ^ 2 + ∫ y in toReal f '' ball z r,
        ((Dₛ).polygonData (n + 1) X (ds k)).energyDensity u.toFun y
      mass < δ →
        r ^ 2 * ‖fderiv ℝ (V4.sphereProductInclusion (Dart E) ∘ nativeChartMap u f) z‖ ^ 2
          ≤ C * mass ∧ r ^ 2 * nativeChartEnergy u f z ≤ C * mass := by
  let hω := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hCons := (Polygon.selectedGeometry_perturbationCoherence G enumeration a).2.2.2
  let F := fun k : ℕ ↦ componentGaugeExtension (φ k) ∘ g
  let P := fun k : ℕ ↦ (Dₛ).polygonData (n + 1) X (ds k)
  have hmapU : MapsTo (g ∘ Complex.equivRealProdCLM.symm) U d.surface :=
    fun q hq ↦ DiscBoundaryExpansion.openDisc_subset_surface d (hmap hq)
  have hφU (k : ℕ) : MapsTo ((φ k).toFun ∘ g ∘ Complex.equivRealProdCLM.symm) U (ds k).surface :=
    fun q hq ↦ DiscBoundaryExpansion.openDisc_subset_surface (ds k) ((φ k).interior (hmap hq))
  have hFu (k : ℕ) (q : Point) (hq : q ∈ U) :
      F k (Complex.equivRealProdCLM.symm q) = (φ k).toFun (g (Complex.equivRealProdCLM.symm q)) :=
    componentGaugeExtension_eqOn (φ k) (hmapU hq).1
  have hFS (k : ℕ) : MapsTo (toReal (F k)) U (ds k).surface := by
    intro q hq
    change F k (Complex.equivRealProdCLM.symm q) ∈ (ds k).surface
    rw [hFu k q hq]
    exact hφU k hq
  have hFI (k : ℕ) : MapsTo (toReal (F k)) U openDisc := by
    intro q hq
    change F k (Complex.equivRealProdCLM.symm q) ∈ openDisc
    rw [hFu k q hq]
    exact (φ k).interior (hmap hq)
  have hFsmooth (k : ℕ) : ContDiffOn ℝ ∞ (toReal (F k)) U := by
    intro q hq
    have hF : ContDiffAt ℝ ∞ (F k) (Complex.equivRealProdCLM.symm q) :=
      (componentGaugeExtension_contDiffAt (φ k) (hmapU hq).1).comp
        (Complex.equivRealProdCLM.symm q) (hg q hq)
    exact (hF.comp q Complex.equivRealProdCLM.symm.contDiff.contDiffAt).contDiffWithinAt
  have hFhol (k : ℕ) (q : Point) (hq : q ∈ U) :
      DifferentiableAt ℂ (F k) (Complex.equivRealProdCLM.symm q) :=
    (componentGaugeExtension_differentiableAt (φ k) (hmap hq)).comp
      (Complex.equivRealProdCLM.symm q) (hhol q hq)
  have hFinj (k : ℕ) : InjOn (toReal (F k)) U := by
    intro q hq q' hq' he
    apply hinj hq hq'
    change F k (Complex.equivRealProdCLM.symm q) = F k (Complex.equivRealProdCLM.symm q') at he
    rw [hFu k q hq, hFu k q' hq'] at he
    have he' := congrArg (φ k).invFun he
    exact ((φ k).inverse.1 (hmapU hq).1).symm.trans
      (he'.trans ((φ k).inverse.1 (hmapU hq').1))
  let J := componentWindowStructure Dₛ X Y ds d φ g
  have hJt : ∀ p : OnePoint ℕ, ∀ q ∈ W, ∀ x : Mₛ, (hω.symplecticFormAt x).Tames (J p q x) := by
    intro p q hq x
    induction p using OnePoint.rec with
    | infty => exact nativeChartStructure_tames hω ((Dₛ).polygonData (m + 1) Y d) g (hmapU (hWU hq)) x
    | coe k => exact nativeChartStructure_tames hω (P k) (F k) (hFS k (hWU hq)) x
  have hdata := componentWindow_chartDataConverge Dₛ hω hCons hn hm X Y ds d φ hφ g
    hU hWU hg hmapU hφU
  obtain ⟨δ, hδ, C, hC, hbound⟩ :=
    selected_smallEnergy_interior (Dart E) hU hW hWU hdata hJt
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro k chords u z r hr hball
  let w := nativeChartMap u (F k)
  have hUball : ball z r ⊆ U := hball.trans hWU
  have hWsm := (nativeChart_smoothOn u (F k) ((hFsmooth k).mono hUball)
    ((hFS k).mono hUball Subset.rfl)).of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)
  have heq q (hq : q ∈ ball z r) :=
    nativeChart_solvesAt u (F k) (hFhol k q (hUball hq)).hasDerivAt (hFI k (hUball hq))
  have hI := nativeChart_energyOn u (F k) measurableSet_ball
    ((hFinj k).mono hUball) (fun q hq ↦ hFhol k q (hUball hq)) ((hFI k).mono hUball Subset.rfl)
  dsimp only
  intro hmass
  have hsmall : r ^ 2 + ∫ q in ball z r, nativeChartEnergy u (F k) q < δ := by
    rw [hI.2]
    exact hmass
  have h := hbound (p := (k : OnePoint ℕ)) (u := w) hr hball hWsm heq hI.1 hsmall
  change _ ≤ C * (r ^ 2 + ∫ q in ball z r, nativeChartEnergy u (F k) q) ∧
    r ^ 2 * nativeChartEnergy u (F k) z ≤ C * (r ^ 2 + ∫ q in ball z r, nativeChartEnergy u (F k) q) at h
  rw [hI.2] at h
  exact h

end JainFirst.Unconditional.Extraction.SmallEnergy
