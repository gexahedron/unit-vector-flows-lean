module

public import JainFirst.DiscGaugedRiemannRoch
import JainFirst.DiscSplitGauge
import all JainFirst.DiscSobolev

/-!
# Disc Riemann–Roch for C¹ totally real boundaries

The continuous gauge to a split model supplies the hypothesis of the disc
Riemann–Roch theorem proved by Sobolev gauge transport.
-/

public noncomputable section

open Matrix Metric Set TauCeti
open scoped ENNReal NNReal unitInterval

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

private theorem expLoop_eq_unitToCircle (t : I) : Circle.expLoop t = unitToCircle t := by
  rw [Circle.expLoop_apply, unitToCircle_apply]

section ContinuousGauge

variable {n : ℕ}

private abbrev euclidean (n : ℕ) : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm

private abbrev euclideanReal (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
  (euclidean n).toLinearEquiv.restrictScalars ℝ

private def euclideanLoop (Λ : TotallyRealLoop (Fin n → ℂ)) :
    TotallyRealLoop (EuclideanSpace ℂ (Fin n)) where
  toFun t := (Λ t).map (euclideanReal n).toLinearMap
  exists_frame := by
    obtain ⟨L, hL, A, hAc, hA⟩ := Λ.exists_frame
    let e := euclidean n
    let eR := euclideanReal n
    let J₁ := (LinearMap.lsmul ℂ (Fin n → ℂ) Complex.I).restrictScalars ℝ
    let J₂ := (LinearMap.lsmul ℂ (EuclideanSpace ℂ (Fin n)) Complex.I).restrictScalars ℝ
    have he : J₂.comp eR.toLinearMap = eR.toLinearMap.comp J₁ := by
      apply LinearMap.ext
      intro v
      exact (e.map_smul Complex.I v).symm
    refine ⟨L.map eR.toLinearMap, (eR.isMaximalTotallyReal_map_iff he).2 hL,
      fun t ↦ (e.symm.trans (A t)).trans e, ?_, fun t ↦ ?_⟩
    · have hc : Continuous fun t ↦ e.toContinuousLinearMap.comp
          ((A t).toContinuousLinearMap.comp e.symm.toContinuousLinearMap) :=
        continuous_const.clm_comp (hAc.clm_comp continuous_const)
      exact hc.congr fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
    · simp only [hA t, ← Submodule.map_comp]
      congr 1
  toFun_zero_eq_toFun_one :=
    congrArg (Submodule.map (euclideanReal n).toLinearMap)
      Λ.toFun_zero_eq_toFun_one

private theorem splitPlanes_map_euclidean (k : Fin n → ℤ) (t : I) :
    (splitRotatingPlanes k (Circle.expLoop t)).map (euclideanReal n).toLinearMap =
      (diagonal fun i : Fin n ↦
        Complex.exp ((Real.pi * k i * t : ℝ) * Complex.I)).realImage := by
  classical
  let a (i : Fin n) := Complex.exp ((Real.pi * k i * t : ℝ) * Complex.I)
  ext x
  rw [Matrix.mem_realImage_iff_exists_mulVec]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h (i : Fin n) : ∃ r : ℝ, a i * (r : ℂ) = v i := by
      have hi := Submodule.mem_pi.1 hv i (mem_univ i)
      rw [rotatingLine_expLoop_eq_map] at hi
      obtain ⟨w, hw, he⟩ := Submodule.mem_map.1 hi
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
      exact ⟨r, by simpa [a, Complex.real_smul] using he⟩
    choose r hr using h
    refine ⟨r, ?_⟩
    apply WithLp.ofLp_injective 2
    funext i
    simpa [a, Matrix.mulVec_diagonal] using hr i
  · rintro ⟨r, rfl⟩
    refine ⟨fun i ↦ a i * r i, Submodule.mem_pi.2 (fun i _ ↦ ?_), ?_⟩
    · rw [rotatingLine_expLoop_eq_map]
      exact ⟨r i • (1 : ℂ), Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), by
        simp [a, Complex.real_smul]⟩
    · apply WithLp.ofLp_injective 2
      funext i
      simp [a, Matrix.mulVec_diagonal]

private def matrixAction (M : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  (euclidean n).symm.toContinuousLinearMap.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) M).comp (euclidean n).toContinuousLinearMap)

private theorem continuous_matrixAction : Continuous (matrixAction (n := n)) :=
  continuous_const.clm_comp (Matrix.continuous_toEuclideanCLM.clm_comp continuous_const)

/-- Every totally real loop in the complex coordinate model is the image of a split loop
under the boundary values of a continuous disc gauge. -/
theorem exists_continuous_split_gauge (Λ : TotallyRealLoop (Fin n → ℂ)) :
    ∃ (k : Fin n → ℤ) (G : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)),
      ContinuousOn G (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, (G z).IsInvertible) ∧
      ∀ z : Circle, circlePlanes Λ z =
        (splitRotatingPlanes k z).map ((G z.val).restrictScalars ℝ).toLinearMap := by
  classical
  cases n with
  | zero =>
      refine ⟨0, fun _ ↦ ContinuousLinearMap.id ℂ _, continuousOn_const,
        fun _ _ ↦ ⟨ContinuousLinearEquiv.refl ℂ _, rfl⟩, fun z ↦ ?_⟩
      exact Subsingleton.elim _ _
  | succ m =>
      obtain ⟨k, G, hG⟩ := exists_matrix_split_gauge (euclideanLoop Λ)
      let a (z : ℂ) := if hz : z ∈ closedBall (0 : ℂ) 1 then
        matrixAction (G ⟨z, hz⟩ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
        else ContinuousLinearMap.id ℂ _
      have ha (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
          a z = matrixAction (G ⟨z, hz⟩ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := by
        exact dite_eq_left hz
      let k' (i : Fin (m + 1)) := if i = 0 then k else 0
      refine ⟨k', a, ?_, ?_, fun z ↦ ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_matrixAction.comp (Units.continuous_val.comp G.continuous)).congr
          fun z ↦ (ha z z.2).symm
      · intro z hz
        rw [ha z hz]
        let e := euclidean (m + 1)
        let u := G ⟨z, hz⟩
        exact ⟨(e.trans ((u : Matrix _ _ ℂ).toEuclideanCLE u.det_ne_zero)).trans e.symm, by
          apply ContinuousLinearMap.ext
          intro v
          simp [matrixAction, e, u]⟩
      · obtain ⟨t, rfl⟩ := unitToCircle_surjective z
        rw [← expLoop_eq_unitToCircle, circlePlanes_expLoop,
          ha _ (sphere_subset_closedBall (Circle.expLoop t).2)]
        let eR := euclideanReal (m + 1)
        apply Submodule.map_injective_of_injective (f := eR.toLinearMap) eR.injective
        change euclideanLoop Λ t = _
        rw [hG t, Matrix.realImage_mul]
        have he : (diagonal fun i : Fin (m + 1) ↦
            if i = 0 then Complex.exp ((Real.pi * k * t : ℝ) * Complex.I) else 1).realImage =
            (splitRotatingPlanes k' (Circle.expLoop t)).map eR.toLinearMap := by
          rw [splitPlanes_map_euclidean]
          apply congrArg Matrix.realImage
          apply congrArg Matrix.diagonal
          funext i
          by_cases hi : i = 0 <;> simp [k', hi]
        rw [he, ← Submodule.map_comp, ← Submodule.map_comp]
        congr 1

end ContinuousGauge

variable {n : ℕ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Disc Riemann–Roch for a C¹ loop of maximal totally real planes and a finite exponent
`p > 2`. The real Fredholm index is the complex rank plus the Maslov index. -/
theorem boundaryDbarL_isFredholm_index_maslov (hp : 2 < p)
    (Λ : TotallyRealLoop (Fin n → ℂ)) (hΛ : IsC1TotallyRealBoundary (circlePlanes Λ)) :
    (boundaryDbarL hp id (circlePlanes Λ)).IsFredholm ∧
      (boundaryDbarL hp id (circlePlanes Λ)).index = (n : ℤ) + Λ.maslovIndex := by
  exact boundaryDbarL_isFredholm_index_maslov_of_split_gauge hp Λ hΛ
    (exists_continuous_split_gauge Λ)

/-- The same disc index formula for the interval-parametrized operator `loopDbarL`. -/
theorem loopDbarL_isFredholm_index_maslov (hp : 2 < p)
    (Λ : TotallyRealLoop (Fin n → ℂ)) (hΛ : IsC1TotallyRealBoundary (circlePlanes Λ)) :
    (loopDbarL hp Λ).IsFredholm ∧ (loopDbarL hp Λ).index = (n : ℤ) + Λ.maslovIndex := by
  have h : boundarySubmodule hp Circle.expLoop Λ = boundarySubmodule hp id (circlePlanes Λ) := by
    ext u
    simp only [mem_boundarySubmodule, id_eq]
    refine ⟨fun hu z ↦ ?_, fun hu t ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := unitToCircle_surjective z
      rw [← expLoop_eq_unitToCircle, circlePlanes_expLoop]
      exact hu t
    · simpa only [circlePlanes_expLoop] using hu (Circle.expLoop t)
  unfold loopDbarL boundaryDbarL
  rw [h]
  exact boundaryDbarL_isFredholm_index_maslov hp Λ hΛ

/-- The disc index persists after adding any bounded real-linear zeroth-order coefficient
to the Cauchy–Riemann operator with a C¹ totally real trace condition. -/
theorem boundaryDbarAddL_isFredholm_index_maslov (hp : 2 < p)
    (Λ : TotallyRealLoop (Fin n → ℂ)) (hΛ : IsC1TotallyRealBoundary (circlePlanes Λ))
    (B : DiscLp ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) ∞) :
    (boundaryDbarAddL hp id (circlePlanes Λ) B).IsFredholm ∧
      (boundaryDbarAddL hp id (circlePlanes Λ) B).index = (n : ℤ) + Λ.maslovIndex := by
  obtain ⟨h, hi⟩ := boundaryDbarL_isFredholm_index_maslov hp Λ hΛ
  obtain ⟨hB, hiB⟩ := isFredholm_index_boundaryDbarAddL hp id (circlePlanes Λ) B h
  exact ⟨hB, hiB.trans hi⟩

end JainFirst.DiscSobolev
