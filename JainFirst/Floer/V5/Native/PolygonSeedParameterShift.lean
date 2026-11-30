module

public import JainFirst.Floer.V5.Native.PolygonSeedSelectedSingleton

/-! Native Hamiltonian slopes remain the same at every parameter center of
the one chosen coherent family. -/

open TauCeti
open scoped ContDiff ENNReal Manifold

public noncomputable section

namespace JainFirst.Floer.V5.Native

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

local notation "A" => HamiltonianSeedParameters
local notation "F" => (ℂ →L[ℝ] ℝ)

variable {M E H O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {L : O → Set M}
  (κ : ℕ → ℂ → M → A →L[ℝ] F)
  (hκ : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
    (fun p : A × ℂ × M ↦ κ r p.2.1 p.2.2 p.1 v))

local notation "G" => blockSeedParameterGeometry (fun r a z x ↦ κ r z x a) hκ

/-- Computing the coherent form at an arbitrary center plus an increment
gives the center form plus the same literal native linear coefficient. -/
theorem blockSeedParameterGeometry_form_shift_eq_add_native
    (D : FloerGeometry (form := σ) L) {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n)
    (z : ℂ) (x : M) (v : ℂ) (a₀ a : A) :
    (((G) D (a₀+a)).polygonData n X d).hamiltonianForm z x v =
      (((G) D a₀).polygonData n X d).hamiltonianForm z x v + blockSeedFamilyParameterCLM κ d z x v a := by
  have h₀ := blockSeedParameterGeometry_form_eq_add_native κ hκ D X d z x v a₀
  rw [blockSeedParameterGeometry_form_eq_add_native κ hκ D X d z x v (a₀+a),
    map_add,← add_assoc,← h₀]

/-- The same positive tagged singleton acts in the original polygon at every
center of the shared Banach parameter, including nonzero centers. -/
theorem blockSeedParameterGeometry_form_shift_eq_add_selectedSingleton
    (f : ℕ → OnePoint ℂ × M → F) (w : ℕ → ℝ)
    (hTag : ∀ r s j ζ x, κ r ζ x (lp.single (1 : ℝ≥0∞) (Nat.pair s j) 1) =
      if s = r then w (Nat.pair s j) • f j ((ζ : OnePoint ℂ),x) else 0)
    (D : FloerGeometry (form := σ) L) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin (n+1) → O) (d : PolygonDomain n) (j : ℕ) (z : ℂ) (x : M) (v : ℂ) (a₀ : A) :
    (((G) D (a₀ + lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1)).polygonData n X d).hamiltonianForm z x v =
      (((G) D a₀).polygonData n X d).hamiltonianForm z x v +
        w (Nat.pair n j) * blockSeedHamiltonian n (fun ζ y ↦ f j ((ζ : OnePoint ℂ),y)) d z x v := by
  rw [blockSeedParameterGeometry_form_shift_eq_add_native κ hκ,
    blockSeedFamilyParameterCLM_apply_selectedSingleton κ f w hTag hn]

end JainFirst.Floer.V5.Native

