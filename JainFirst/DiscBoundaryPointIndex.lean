module

public import JainFirst.DiscRiemannRoch
public import JainFirst.PolygonFredholmMatching
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.LinearAlgebra.TotallyReal.Finrank
import all JainFirst.DiscSobolev
import all TauCeti.Analysis.Sobolev.GraphStep.Basic

/-! Point constraints in the ordinary disc Sobolev space after filling punctures. -/

public noncomputable section

open Function MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
  {ι : Type} [Fintype ι]

/-- The continuous Morrey values at the specified boundary points, in their actual
real trace planes. -/
@[expose] def boundaryPointValues (hq : 2 < q) (Λ : Circle → Submodule ℝ E) (a : ι → Circle) :
    boundarySubmodule hq id Λ →L[ℝ] (∀ i, Λ (a i)) :=
  ContinuousLinearMap.pi fun i ↦
    (((ContinuousMap.evalCLM ℝ (circleInclusion (a i))).comp (representativeL hq)).comp
      (boundarySubmodule hq id Λ).subtypeL).codRestrict (Λ (a i))
        (fun v ↦ (mem_boundarySubmodule hq id Λ).1 v.property (a i))

omit [Fintype ι] in
theorem boundaryPointValues_apply_val (hq : 2 < q) (Λ : Circle → Submodule ℝ E) (a : ι → Circle)
    (v : boundarySubmodule hq id Λ) (i : ι) :
    (boundaryPointValues hq Λ a v i : E) = representativeL hq v.val (circleInclusion (a i)) :=
  rfl

omit [Fintype ι] in
/-- The constraint is literal vanishing of the continuous field at every puncture. -/
theorem mem_ker_boundaryPointValues (hq : 2 < q) (Λ : Circle → Submodule ℝ E) (a : ι → Circle)
    (v : boundarySubmodule hq id Λ) :
    v ∈ (boundaryPointValues hq Λ a).ker ↔
      ∀ i, representativeL hq v.val (circleInclusion (a i)) = 0 := by
  change boundaryPointValues hq Λ a v = 0 ↔ _
  constructor
  · intro h i
    exact congrArg (fun y : ∀ i, Λ (a i) ↦ (y i : E)) h
  · intro h
    funext i
    exact Subtype.ext (h i)

private theorem exists_separated_boundary_radius (a : ι → Circle) (ha : Injective a) (i : ι) :
    ∃ R > (0 : ℝ), ∀ j ≠ i, ((a j : Circle) : ℂ) ∉ ball (a i : ℂ) R := by
  classical
  let S : Set ℂ := (fun j ↦ ((a j : Circle) : ℂ)) '' ({i}ᶜ : Set ι)
  have hS : IsClosed S := ((Set.toFinite ({i}ᶜ : Set ι)).image _).isClosed
  have hAi : (a i : ℂ) ∉ S := by
    rintro ⟨j, hj, hji⟩
    exact hj (mem_singleton_iff.mpr (ha (Subtype.ext hji)))
  obtain ⟨R, hR, hBall⟩ := Metric.isOpen_iff.mp hS.isOpen_compl _ hAi
  exact ⟨R, hR, fun j hj h ↦ (hBall h) ⟨j, by simp [hj], rfl⟩⟩

/-- If the capped trace really is constant near each specified point, the corresponding
point conditions are independent. Smooth local test fields fill every target value. -/
theorem boundaryPointValues_surjective_of_locally_constant
    (hq : 2 < q) (Λ : Circle → Submodule ℝ E) (a : ι → Circle) (ha : Injective a)
    (hΛ : ∀ i, ∃ R > (0 : ℝ), ∀ z : Circle, (z : ℂ) ∈ ball (a i : ℂ) R → Λ z = Λ (a i)) :
    Surjective (boundaryPointValues hq Λ a) := by
  classical
  choose R hR hPlane using hΛ
  choose S hS hSep using exists_separated_boundary_radius a ha
  let β (i : ι) : ContDiffBump (a i : ℂ) :=
    { rIn := min (R i) (S i) / 2
      rOut := min (R i) (S i)
      rIn_pos := half_pos (lt_min (hR i) (hS i))
      rIn_lt_rOut := half_lt_self (lt_min (hR i) (hS i)) }
  intro v
  let f (z : ℂ) : E := ∑ i, β i z • (v i : E)
  have hf : ContDiff ℝ 1 f := ContDiff.sum fun i _ ↦ (β i).contDiff.smul contDiff_const
  obtain ⟨u, hu, _⟩ := exists_of_contDiff (p := (q : ℝ≥0∞)) hf
  have hReader (z : Circle) : representativeL hq u (circleInclusion z) = f z :=
    representativeL_eq_of_ae_eq hq u hf.continuous.continuousOn hu _
  have hBoundary : u ∈ boundarySubmodule hq id Λ := by
    apply (mem_boundarySubmodule hq id Λ).2
    intro z
    rw [hReader]
    apply Submodule.sum_mem
    intro i _
    by_cases hβ : β i z = 0
    · simp [hβ]
    · have hBall : (z : ℂ) ∈ ball (a i : ℂ) (min (R i) (S i)) := by
        rw [← (β i).support_eq]
        exact hβ
      rw [hPlane i z (ball_subset_ball (min_le_left _ _) hBall)]
      exact (Λ (a i)).smul_mem _ (v i).property
  refine ⟨⟨u, hBoundary⟩, ?_⟩
  funext j
  apply Subtype.ext
  rw [boundaryPointValues_apply_val, hReader]
  unfold f
  rw [Finset.sum_eq_single j]
  · rw [(β j).one_of_mem_closedBall (mem_closedBall_self (β j).rIn_pos.le), one_smul]
  · intro i _ hi
    have hOff : β i (a j : ℂ) = 0 := by
      apply notMem_support.mp
      rw [(β i).support_eq]
      exact fun h ↦ hSep i j hi.symm (ball_subset_ball (min_le_right _ _) h)
    rw [hOff, zero_smul]
  · simp

end JainFirst.DiscSobolev

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] {r : ℕ} {ι : Type} [Fintype ι]

/-- Filling and imposing zero at the actual marked points subtracts exactly the real
trace dimension at each point. The operator is the ordinary disc operator restricted
to the kernel of the bounded point readout. -/
theorem boundaryDbarAddL_index_restrict_boundaryPoints (hq : 2 < q)
    (Λ : TotallyRealLoop (Fin r → ℂ)) (hΛ : IsC1TotallyRealBoundary (circlePlanes Λ))
    (B : DiscLp ((Fin r → ℂ) →L[ℝ] (Fin r → ℂ)) ∞)
    (a : ι → Circle) (ha : Injective a)
    (hConst : ∀ i, ∃ R > (0 : ℝ), ∀ z : Circle, (z : ℂ) ∈ ball (a i : ℂ) R →
      circlePlanes Λ z = circlePlanes Λ (a i)) :
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ)
      (E := ↥(boundaryPointValues hq (circlePlanes Λ) a).ker) (F := DiscLp (Fin r → ℂ) q)
      ((boundaryDbarAddL hq id (circlePlanes Λ) B).domRestrict
        (boundaryPointValues hq (circlePlanes Λ) a).ker) ∧
    ContinuousLinearMap.index (𝕜 := ℝ)
      (E := ↥(boundaryPointValues hq (circlePlanes Λ) a).ker) (F := DiscLp (Fin r → ℂ) q)
      ((boundaryDbarAddL hq id (circlePlanes Λ) B).domRestrict
        (boundaryPointValues hq (circlePlanes Λ) a).ker) =
        (r : ℤ) + Λ.maslovIndex - (Fintype.card ι * r : ℕ) := by
  obtain ⟨hFred, hIndex⟩ := boundaryDbarAddL_isFredholm_index_maslov hq Λ hΛ B
  obtain ⟨hT, hI⟩ := PolygonFredholm.fredholm_index_matching _
    (boundaryPointValues hq (circlePlanes Λ) a) hFred
    (boundaryPointValues_surjective_of_locally_constant hq (circlePlanes Λ) a ha hConst)
  obtain ⟨P, hP, hMax⟩ := hΛ
  have hWhole : finrank ℝ (Fin r → ℂ) = 2 * r := by
    rw [Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  let J : (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ) :=
    (LinearMap.lsmul ℂ (Fin r → ℂ) Complex.I).restrictScalars ℝ
  have hJ : Injective J := smul_right_injective (M := Fin r → ℂ) Complex.I_ne_zero
  have hRank (i : ι) : finrank ℝ (circlePlanes Λ (a i)) = r := by
    obtain ⟨h, _⟩ := hMax (a i)
    have hd := h.two_mul_finrank_eq (hJ.comp Subtype.val_injective)
    rw [hWhole] at hd
    omega
  have hPoints : finrank ℝ (∀ i, circlePlanes Λ (a i)) = Fintype.card ι * r := by
    rw [Module.finrank_pi_fintype]
    simp [hRank]
  exact ⟨hT, by rw [hI, hIndex, hPoints]⟩

end JainFirst.DiscSobolev
