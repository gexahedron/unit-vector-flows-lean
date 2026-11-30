module

public import JainFirst.Floer.AffineHamiltonianPlateaus

/-! Common prescribed Hamiltonian profiles under finite blending on a marked polygon. -/

public noncomputable section

open Complex Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer

variable {E H M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  (s : Finset ι) (a : ι → ℝ) (D : ι → PolygonData d form) (F : PolygonData d form)
  (hForm : ∀ z ∈ d.surface, ∀ x, F.hamiltonianForm z x = ∑ i ∈ s, a i • (D i).hamiltonianForm z x)

private theorem sum_eq_of_active_eq {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (hMass : ∑ i ∈ s, a i = 1) (u : ι → V) (v : V)
    (hu : ∀ i ∈ s, a i ≠ 0 → u i = v) : ∑ i ∈ s, a i • u i = v := by
  calc
    _ = ∑ i ∈ s, a i • v := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hz : a i = 0
      · simp [hz]
      · rw [hu i hi hz]
    _ = v := by rw [← Finset.sum_smul,hMass,one_smul]

include hForm in
/-- The finite affine blend keeps the complete harmonic or other selected
input and output profiles if each active coefficient uses that profile. -/
theorem hamiltonianPlateaus_of_weighted (R : AffineEndRadii d hn) (P : Fin (n + 1) → StripData form)
    (hMass : ∑ i ∈ s, a i = 1)
    (hD : ∀ i ∈ s, a i ≠ 0 → R.HamiltonianPlateaus (D i) P) :
    R.HamiltonianPlateaus F P where
  input j {z} hz hCap x := by
    rw [hForm z hz x]
    exact sum_eq_of_active_eq s a hMass _ _ (fun i hi h₀ ↦ (hD i hi h₀).input j hz hCap x)
  output {z} hz hExt x := by
    rw [hForm z hz x]
    exact sum_eq_of_active_eq s a hMass _ _ (fun i hi h₀ ↦ (hD i hi h₀).output hz hExt x)

include hForm in
/-- Zero tangential boundary restriction is preserved by the same blend. -/
theorem hamiltonianForm_tangent_eq_zero_of_weighted
    (hD : ∀ i ∈ s, a i ≠ 0 → ∀ z ∈ d.surface, z ∈ discBoundary → ∀ x,
      (D i).hamiltonianForm z x (Complex.I * z) = 0)
    {z : ℂ} (hz : z ∈ d.surface) (hb : z ∈ discBoundary) (x : M) :
    F.hamiltonianForm z x (Complex.I * z) = 0 := by
  rw [hForm z hz x]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h₀ : a i = 0
  · simp [h₀]
  · rw [hD i hi h₀ z hz hb x,mul_zero]

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii
