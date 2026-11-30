module

public import JainFirst.Floer.V5.Native.CountableHamiltonianSeedParameters
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyAction
public import JainFirst.Floer.PolygonBlockSeedSourceFeatures
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily

/-! A tagged singleton in the selected Banach parameter gives one exact native
Hamiltonian slope in both physical slots, from the same chosen geometry. -/

open Complex Function TauCeti
open scoped ContDiff ENNReal Manifold

public noncomputable section

namespace JainFirst.Floer.V5.Native

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

local notation "A" => HamiltonianSeedParameters
local notation "F" => (ℂ →L[ℝ] ℝ)

variable {M : Type} (κ : ℕ → ℂ → M → A →L[ℝ] F)
    (f : ℕ → OnePoint ℂ × M → F) (w : ℕ → ℝ)
    (hRead : ∀ r s j ζ x, κ r ζ x (lp.single (1 : ℝ≥0∞) (Nat.pair s j) 1) =
      if s = r then w (Nat.pair s j) • f j ((ζ : OnePoint ℂ),x) else 0)

include hRead in
/-- The actual finite block sum applies exactly the one positive weighted
tagged singleton throughout the original fixed physical polygon. -/
theorem blockSeedFamilyParameterCLM_apply_selectedSingleton
    {n : ℕ} (hn : 2 ≤ n) (d : PolygonDomain n) (j : ℕ) (z : ℂ) (x : M) (v : ℂ) :
    blockSeedFamilyParameterCLM κ d z x v (lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1) =
      w (Nat.pair n j) * blockSeedHamiltonian n (fun ζ y ↦ f j ((ζ : OnePoint ℂ),y)) d z x v := by
  let p : A := lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1
  let g (ζ : ℂ) (y : M) := f j ((ζ : OnePoint ℂ),y)
  let k := w (Nat.pair n j)
  have hTag (r : ℕ) (ζ : ℂ) (y : M) : κ r ζ y p = if r = n then k • g ζ y else 0 := by
    change κ r ζ y (lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1) = _
    rw [hRead]
    by_cases h : r = n
    · simp [h,g,k]
    · simp [h,Ne.symm h]
  change blockSeedFamilyParameterCLM κ d z x v p = k * blockSeedHamiltonian n g d z x v
  rw [blockSeedFamilyParameterCLM_apply_singleton κ n hn (fun ζ y ↦ k • g ζ y) d z x v p hTag]
  let a : ℂ → ℂ := fun _ ↦ v
  change blockSeedHamiltonian n (fun ζ y ↦ k • g ζ y) d z x (a z) =
    k * blockSeedHamiltonian n g d z x (a z)
  rw [blockSeedHamiltonian_eq_sourceFeatures d hn _ a z x,
    blockSeedHamiltonian_eq_sourceFeatures d hn g a z x]
  simp only [smul_apply,smul_eq_mul]

variable {E H O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {L : O → Set M}
  (hκ : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
    (fun p : A × ℂ × M ↦ κ r p.2.1 p.2.2 p.1 v))

local notation "G" => blockSeedParameterGeometry (fun r a z x ↦ κ r z x a) hκ

/-- The actual chosen Hamiltonian data are affine in the parameter with this
literal covector increment on the whole prescribed marked polygon. -/
theorem blockSeedParameterGeometry_form_eq_add_native
    (D : FloerGeometry (form := σ) L) {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n)
    (z : ℂ) (x : M) (v : ℂ) (a : A) :
    (((G) D a).polygonData n X d).hamiltonianForm z x v =
      (((G) D 0).polygonData n X d).hamiltonianForm z x v + blockSeedFamilyParameterCLM κ d z x v a := by
  have hValue (q : A) :
      (((G) D q).polygonData n X d).hamiltonianForm z x v =
        (D.polygonData n X d).hamiltonianForm z x v + blockSeedFamilyParameterCLM κ d z x v q := by
    rw [blockSeedParameterGeometry,blockSeedFamilyFloerGeometry_form,add_apply,
      blockSeedFamilyParameterCLM_apply]
  rw [hValue a,hValue 0,map_zero,add_zero]

include hRead in
theorem blockSeedParameterGeometry_form_eq_add_selectedSingleton
    (D : FloerGeometry (form := σ) L) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin (n+1) → O) (d : PolygonDomain n) (j : ℕ) (z : ℂ) (x : M) (v : ℂ) :
    (((G) D (lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1)).polygonData n X d).hamiltonianForm z x v =
      (((G) D 0).polygonData n X d).hamiltonianForm z x v +
        w (Nat.pair n j) * blockSeedHamiltonian n (fun ζ y ↦ f j ((ζ : OnePoint ℂ),y)) d z x v := by
  rw [blockSeedParameterGeometry_form_eq_add_native κ hκ,
    blockSeedFamilyParameterCLM_apply_selectedSingleton κ f w hRead hn]

end JainFirst.Floer.V5.Native

