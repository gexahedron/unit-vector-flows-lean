module

public import JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
public import JainFirst.Floer.ConsecutiveBlockSeedTransportSupport
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.NativeInterface.Data

/-! The literal Fréchet parameter derivative of the finite effective Hamiltonian sum. -/

public noncomputable section

open Complex Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {A M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {n : ℕ}

private def seedParameterCLM (r : ℕ) (κ : ℂ → M → A →L[ℝ] (ℂ →L[ℝ] ℝ))
    (d : PolygonDomain n) (z : ℂ) (x : M) (v : ℂ) : A →L[ℝ] ℝ :=
  let y := finiteCoordinate d
  let w := outputHalfPlaneCoordinate d z
  blockFreeWeight y w • ∑ B : ConsecutiveMarkBlock n,
    let c := blockCoreDomainCoordinate d B
    (blockSeedSelector r y B * blockExteriorWeight y B w * blockCoreBump (c z)) •
      (ContinuousLinearMap.apply ℝ ℝ (fderiv ℝ c z v)).comp (κ (c z) x)

/-- The actual continuous linear map from a parameter direction to one physical covector slot. -/
def blockSeedFamilyParameterCLM (κ : ℕ → ℂ → M → A →L[ℝ] (ℂ →L[ℝ] ℝ))
    (d : PolygonDomain n) (z : ℂ) (x : M) (v : ℂ) : A →L[ℝ] ℝ :=
  ∑ r ∈ Finset.Icc 2 n, seedParameterCLM r (κ r) d z x v

theorem blockSeedFamilyParameterCLM_apply (κ : ℕ → ℂ → M → A →L[ℝ] (ℂ →L[ℝ] ℝ))
    (d : PolygonDomain n) (z : ℂ) (x : M) (v : ℂ) (a : A) :
    blockSeedFamilyParameterCLM κ d z x v a =
      blockSeedFamilyHamiltonian (fun r w y ↦ κ r w y a) d z x v := by
  simp only [blockSeedFamilyParameterCLM,seedParameterCLM,blockSeedFamilyHamiltonian,blockSeedHamiltonian,
    sum_apply,smul_apply,ContinuousLinearMap.comp_apply]
  rfl

/-- The scalar parameter derivative in each physical slot is supported in the same
compact reference region for all arities and moving normalized domains. -/
theorem exists_harmonicBlockSeedFamilyParameterCLM_compact_support (hn : 2 ≤ n) (d₀ : NormalizedDomain n) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ d₀.val.surface ∧
      ∀ (a : Fin (n-2) → ℝ) (z : ℂ), z ∈ d₀.val.surface → z ∉ K →
        ∀ κ : ℕ → ℂ → M → A →L[ℝ] (ℂ →L[ℝ] ℝ), ∀ x : M, ∀ v : ℂ,
          blockSeedFamilyParameterCLM κ ((harmonicNormalizedSource hn d₀).domain a)
            ((harmonicNormalizedSource hn d₀).discTransport a z) x v = 0 := by
  obtain ⟨K,hK,hKs,hOff⟩ := exists_harmonicBlockSeed_compact_support hn d₀
  refine ⟨K,hK,hKs,?_⟩
  intro a z hz hzK κ x v
  have h₀ (r : ℕ) (b : A) :
      blockSeedHamiltonian r (fun w y ↦ κ r w y b) ((harmonicNormalizedSource hn d₀).domain a)
        ((harmonicNormalizedSource hn d₀).discTransport a z) x = 0 :=
    hOff a z hz hzK r (fun w y ↦ κ r w y b) x
  ext b
  simp only [blockSeedFamilyParameterCLM_apply,blockSeedFamilyHamiltonian,h₀,Finset.sum_const_zero,zero_apply]

variable {E H O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (κ : ℕ → ℂ → M → A →L[ℝ] (ℂ →L[ℝ] ℝ))

omit [IsManifold I ∞ M] in
theorem blockSeedParameterCoefficients_smooth_of_CLM
    (h : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ,A →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞
      (fun p : ℂ × M ↦ κ r p.1 p.2)) (r : ℕ) (v : ℂ) :
    ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ κ r p.2.1 p.2.2 p.1 v) := by
  have h₀ : ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ,A →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞
      (fun p : A × ℂ × M ↦ κ r p.2.1 p.2.2) := (h r).comp contMDiff_snd
  exact (h₀.clm_apply contMDiff_fst).clm_apply contMDiff_const

variable (hκ : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
    (fun p : A × ℂ × M ↦ κ r p.2.1 p.2.2 p.1 v))

/-- The parameter differential uses the exact physical slots and the same chosen Floer datum. -/
theorem blockSeedParameterGeometry_form_hasFDerivAt
    (D : FloerGeometry (form := form) L) (X : Fin (n+1) → O) (d : PolygonDomain n)
    (z : ℂ) (x : M) (v : ℂ) (a : A) :
    HasFDerivAt (fun q : A ↦ (((blockSeedParameterGeometry (fun r p w y ↦ κ r w y p)
        hκ D q).polygonData n X d).hamiltonianForm z x) v)
      (blockSeedFamilyParameterCLM κ d z x v) a := by
  let C := blockSeedFamilyParameterCLM κ d z x v
  have hEq : (fun q : A ↦ (((blockSeedParameterGeometry (fun r p w y ↦ κ r w y p)
      hκ D q).polygonData n X d).hamiltonianForm z x) v) =
      fun q ↦ (D.polygonData n X d).hamiltonianForm z x v + C q := by
    funext q
    rw [blockSeedParameterGeometry,blockSeedFamilyFloerGeometry_form,add_apply,
      blockSeedFamilyParameterCLM_apply]
  rw [hEq]
  exact C.hasFDerivAt.const_add _

omit [MetricSpace M] in
/-- A direction confined to arity r applies precisely its one physical isolated covector. -/
theorem blockSeedFamilyParameterCLM_apply_singleton
    (r : ℕ) (hr : 2 ≤ r) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain n) (z : ℂ) (x : M) (v : ℂ) (a : A)
    (h : ∀ j w y, κ j w y a = if j = r then η w y else 0) :
    blockSeedFamilyParameterCLM κ d z x v a = blockSeedHamiltonian r η d z x v := by
  rw [blockSeedFamilyParameterCLM_apply]
  have hEq : (fun j w y ↦ κ j w y a) = (fun j ↦ if j = r then η else fun _ _ ↦ 0) := by
    funext j w y
    by_cases hj : j = r
    · simp only [h,hj,ite_true]
    · simp only [h,hj,ite_false]
  rw [hEq,blockSeedFamilyHamiltonian_singleton r hr]

end JainFirst.NativeInterface.V2
