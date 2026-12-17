module

public import JainFirst.Floer.ConsecutiveBlockSeedGeometry
public import JainFirst.Floer.ConsecutiveBlockSeedSmooth
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.Cards.BookkeepingPerturbation
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.AffineHamiltonianPlateaus

/-! A family with one source-isolated Hamiltonian seed at each stable arity. -/

public noncomputable section

open Complex Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {M : Type} {n : ℕ}

theorem blockSeedHamiltonian_eq_zero_of_arity_lt (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain n) (h : n < r) (z : ℂ) (x : M) : blockSeedHamiltonian r η d z x = 0 := by
  have hB (B : ConsecutiveMarkBlock n) : blockSeedSelector r (finiteCoordinate d) B = 0 := by
    apply blockSeedSelector_eq_zero_of_small
    rw [blockGapIndices_card]
    have hn := B.last.isLt
    omega
  simp only [blockSeedHamiltonian,hB,zero_mul,zero_smul,Finset.sum_const_zero,smul_zero]

theorem blockSeedHamiltonian_zero_seed (r : ℕ) (d : PolygonDomain n) (z : ℂ) (x : M) :
    blockSeedHamiltonian r (fun _ (_ : M) ↦ 0) d z x = 0 := by
  ext v
  simp only [blockSeedHamiltonian,smul_apply,sum_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    zero_apply,mul_zero,Finset.sum_const_zero]

/-- Only seeds of arity at most the number of inputs can affect this marked domain. -/
@[expose] def blockSeedFamilyHamiltonian (η : ℕ → ℂ → M → ℂ →L[ℝ] ℝ) (d : PolygonDomain n)
    (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  ∑ r ∈ Finset.Icc 2 n, blockSeedHamiltonian r (η r) d z x

theorem blockSeedFamilyHamiltonian_eq_sum (η : ℕ → ℂ → M → ℂ →L[ℝ] ℝ) (d : PolygonDomain n)
    (z : ℂ) (x : M) {N : ℕ} (hN : n ≤ N) :
    blockSeedFamilyHamiltonian η d z x = ∑ r ∈ Finset.Icc 2 N, blockSeedHamiltonian r (η r) d z x := by
  unfold blockSeedFamilyHamiltonian
  apply Finset.sum_subset
  · intro r hr
    obtain ⟨h₂,hn⟩ := Finset.mem_Icc.mp hr
    exact Finset.mem_Icc.mpr ⟨h₂,hn.trans hN⟩
  · intro r hr hOut
    apply blockSeedHamiltonian_eq_zero_of_arity_lt
    exact lt_of_not_ge fun h ↦ hOut (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,h⟩)

theorem blockSeedFamilyHamiltonian_singleton (r : ℕ) (hr : 2 ≤ r) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain n) (z : ℂ) (x : M) :
    blockSeedFamilyHamiltonian (fun k ↦ if k = r then η else fun _ _ ↦ 0) d z x =
      blockSeedHamiltonian r η d z x := by
  rw [blockSeedFamilyHamiltonian_eq_sum _ d z x (Nat.le_max_left n r)]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_Icc.mpr ⟨hr,Nat.le_max_right n r⟩)]
  · rw [ite_eq_left rfl]
  · intro k _ hk
    rw [ite_eq_right hk,blockSeedHamiltonian_zero_seed]

variable {E H O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}

variable (η : ℕ → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))

omit [IsManifold I ∞ M] in
include hη in
theorem blockSeedFamilyHamiltonian_smooth (d : PolygonDomain n) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ blockSeedFamilyHamiltonian η d p.1 p.2 v)
      (d.surface ×ˢ univ) := by
  simp only [blockSeedFamilyHamiltonian,sum_apply]
  exact contMDiffOn_finsetSum (fun r _ ↦ blockSeedHamiltonian_smooth r (η r) (hη r) d v)

def blockSeedFamilyPolygonData {d : PolygonDomain n} (D : PolygonData d form) : PolygonData d form :=
  D.withHamiltonian (fun z x ↦ D.hamiltonianReal z x + blockSeedFamilyHamiltonian η d z x 1)
    (fun z x ↦ D.hamiltonianImag z x + blockSeedFamilyHamiltonian η d z x Complex.I)
    (D.smoothReal.add (blockSeedFamilyHamiltonian_smooth η hη d 1))
    (D.smoothImag.add (blockSeedFamilyHamiltonian_smooth η hη d Complex.I))

theorem blockSeedFamilyPolygonData_form {d : PolygonDomain n} (D : PolygonData d form) (z : ℂ) (x : M) :
    (blockSeedFamilyPolygonData η hη D).hamiltonianForm z x =
      D.hamiltonianForm z x + blockSeedFamilyHamiltonian η d z x := by
  ext v
  let K := blockSeedFamilyHamiltonian η d z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hK : K v = v.re * K 1 + v.im * K Complex.I := by
    calc
      _ = K (v.re • (1 : ℂ) + v.im • Complex.I) := congrArg K hv.symm
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  simp only [add_apply,PolygonData.hamiltonianForm_apply,blockSeedFamilyPolygonData,PolygonData.withHamiltonian]
  change v.re * (D.hamiltonianReal z x + K 1) + v.im * (D.hamiltonianImag z x + K Complex.I) =
    (v.re * D.hamiltonianReal z x + v.im * D.hamiltonianImag z x) + K v
  rw [hK]
  ring

/-- All arities share the selected pairs and compatible structures. Only the stable one-forms vary. -/
def blockSeedFamilyFloerGeometry (D : FloerGeometry (form := form) L) : FloerGeometry (form := form) L where
  pairData := D.pairData
  polygonData n X d := if 2 ≤ n then blockSeedFamilyPolygonData η hη (D.polygonData n X d) else D.polygonData n X d
  expand n X d := by
    split
    · exact (D.expand n X d).withHamiltonian _ _ _ _
    · exact D.expand n X d
  degree := D.degree

theorem blockSeedFamilyFloerGeometry_pairData (D : FloerGeometry (form := form) L) :
    (blockSeedFamilyFloerGeometry η hη D).pairData = D.pairData := by
  rfl

theorem blockSeedFamilyFloerGeometry_small (D : FloerGeometry (form := form) L) {n : ℕ} (h : n < 2)
    (X : Fin (n+1) → O) (d : PolygonDomain n) :
    (blockSeedFamilyFloerGeometry η hη D).polygonData n X d = D.polygonData n X d := by
  simp only [blockSeedFamilyFloerGeometry,ite_eq_right (not_le.mpr h)]

theorem blockSeedFamilyFloerGeometry_form (D : FloerGeometry (form := form) L) {n : ℕ}
    (X : Fin (n+1) → O) (d : PolygonDomain n) (z : ℂ) (x : M) :
    ((blockSeedFamilyFloerGeometry η hη D).polygonData n X d).hamiltonianForm z x =
      (D.polygonData n X d).hamiltonianForm z x + blockSeedFamilyHamiltonian η d z x := by
  by_cases hn : 2 ≤ n
  · simp only [blockSeedFamilyFloerGeometry,ite_eq_left hn,blockSeedFamilyPolygonData_form]
  · have h := Nat.lt_of_not_ge hn
    rw [blockSeedFamilyFloerGeometry_small η hη D h,blockSeedFamilyHamiltonian,Finset.Icc_eq_empty (by omega),
      Finset.sum_empty,add_zero]

/-- The effective arity sum is an affine combination with a common base covector. -/
theorem blockSeedFamilyFloerGeometry_form_sum_sub (D : FloerGeometry (form := form) L) {n N : ℕ}
    (hn : 2 ≤ n) (hN : n ≤ N) (X : Fin (n+1) → O) (d : PolygonDomain n) (z : ℂ) (x : M) :
    ((blockSeedFamilyFloerGeometry η hη D).polygonData n X d).hamiltonianForm z x =
      (D.polygonData n X d).hamiltonianForm z x + ∑ r ∈ Finset.Icc 2 N,
        (((blockSeedFloerGeometry r (η r) (hη r) D).polygonData n X d).hamiltonianForm z x -
          (D.polygonData n X d).hamiltonianForm z x) := by
  rw [blockSeedFamilyFloerGeometry_form,blockSeedFamilyHamiltonian_eq_sum η d z x hN]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [blockSeedFloerGeometry_stable_form r (η r) (hη r) D hn]
  abel

theorem blockSeedFamilyFloerGeometry_structure (D : FloerGeometry (form := form) L) {n : ℕ}
    (X : Fin (n+1) → O) (d : PolygonDomain n) :
    ((blockSeedFamilyFloerGeometry η hη D).polygonData n X d).complexStructure =
      (D.polygonData n X d).complexStructure := by
  by_cases hn : 2 ≤ n
  · simp only [blockSeedFamilyFloerGeometry,ite_eq_left hn,blockSeedFamilyPolygonData,PolygonData.withHamiltonian]
  · simp only [blockSeedFamilyFloerGeometry,ite_eq_right hn]

theorem blockSeedFamilyFloerGeometry_chart (D : FloerGeometry (form := form) L) {n : ℕ}
    (X : Fin (n+1) → O) (d : PolygonDomain n) (i : Fin (n+1)) :
    ((blockSeedFamilyFloerGeometry η hη D).polygonData n X d).endChart i =
      (D.polygonData n X d).endChart i := by
  by_cases hn : 2 ≤ n
  · simp only [blockSeedFamilyFloerGeometry,ite_eq_left hn,blockSeedFamilyPolygonData,PolygonData.withHamiltonian]
  · simp only [blockSeedFamilyFloerGeometry,ite_eq_right hn]

/-- The whole effective arity sum preserves every prescribed Hamiltonian plateau. -/
theorem blockSeedFamilyFloerGeometry_hamiltonianPlateaus (D : FloerGeometry (form := form) L)
    (hn : 2 ≤ n) (X : Fin (n+1) → O) (d : PolygonDomain n) (pair : Fin (n+1) → StripData form)
    (hD : (harmonicAffineEndRadii d hn).HamiltonianPlateaus (D.polygonData n X d) pair) :
    (harmonicAffineEndRadii d hn).HamiltonianPlateaus ((blockSeedFamilyFloerGeometry η hη D).polygonData n X d) pair where
  input i {z} hz hI x := by
    have hZ (r : ℕ) : blockSeedHamiltonian r (η r) d z x = 0 :=
      blockSeedHamiltonian_zero_of_unit_mask r (η r) d z x _ (blockMask_one_on_harmonicInput d hn i hz hI)
    rw [blockSeedFamilyFloerGeometry_form,blockSeedFamilyHamiltonian]
    simp only [hZ,Finset.sum_const_zero,add_zero]
    exact hD.input i hz hI x
  output {z} hz hO x := by
    have hZ (r : ℕ) : blockSeedHamiltonian r (η r) d z x = 0 :=
      blockSeedHamiltonian_zero_of_unit_mask r (η r) d z x _ (blockMask_one_on_harmonicOutput d hn hz hO)
    rw [blockSeedFamilyFloerGeometry_form,blockSeedFamilyHamiltonian]
    simp only [hZ,Finset.sum_const_zero,add_zero]
    exact hD.output hz hO x

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [IsManifold I ∞ M] in
theorem blockSeedFamilyHamiltonian_moving_smooth
    (η : ℕ → A → ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ η r p.1 p.2.1 p.2.2 v))
    {d : A → PolygonDomain n} {U : Set A} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ blockSeedFamilyHamiltonian (fun r ↦ η r p.1) (d p.1) p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface} := by
  simp only [blockSeedFamilyHamiltonian,sum_apply]
  apply contMDiffOn_finsetSum
  exact fun r hr ↦ blockSeedHamiltonian_moving_smooth r (Finset.mem_Icc.mp hr).1 (η r) (hη r) hU hd v

end JainFirst.NativeInterface.V2
