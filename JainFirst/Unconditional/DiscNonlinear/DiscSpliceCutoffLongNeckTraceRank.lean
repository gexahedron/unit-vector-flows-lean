module

public import TauCeti.Analysis.Normed.Operator.Splitting.Family
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring

/-! The frozen covector is small on nearby exact ranges. The parameter
space may consist only of realized W features. We use the same fixed
complementary axes throughout, and do not need constant rank outside
that parameter space. -/

@[expose] public noncomputable section

open Filter Function Module Set ContinuousLinearMap
open scoped Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

variable {X L E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The same continuous fixed-axis readback has a genuine local range
parametrization with a fixed left inverse. On that range the frozen
covector vanishes in the limit, uniformly on its unit ball. -/
theorem eventually_small_on_constantRank_nativeTrace
    (A : X → L →L[ℝ] E) (hA : Continuous A) (x₀ : X)
    (hRank : ∀ x, finrank ℝ (A x).range = finrank ℝ (A x₀).range)
    (ℓ : E →L[ℝ] ℝ) (hKill : ℓ.comp (A x₀) = 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, ∀ w ∈ (A x).range, ‖ℓ w‖ ≤ η * ‖w‖ := by
  obtain ⟨p,_,q,_,U,_,hU,hxU,hInv,hCont⟩ :=
    ContinuousLinearMap.exists_isOpen_continuousOn_inverse_prod_comp
      hA.continuousOn isOpen_univ (mem_univ x₀)
  let σ : X → (A x₀).range →L[ℝ] L := fun x ↦
    ((p ∘L A x).prod q).inverse ∘L inl ℝ (A x₀).range (A x₀).ker
  let ρ : X → (A x₀).range →L[ℝ] E := fun x ↦ A x ∘L σ x
  have hLeft (x : X) (hx : x ∈ U) : LeftInverse p (ρ x) := by
    intro w
    obtain ⟨e,he⟩ := hInv x hx
    have hσ : σ x w = e.symm (w, 0) := by
      change ((p ∘L A x).prod q).inverse (w, 0) = e.symm (w, 0)
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact congrFun (ContinuousLinearEquiv.coe_coe e.symm) (w, 0)
    have h : (p ∘L A x).prod q (σ x w) = (w, 0) := by
      rw [← he,hσ]
      exact e.apply_symm_apply (w, 0)
    exact congrArg Prod.fst h
  have hR (x : X) (hx : x ∈ U) : (ρ x).range = (A x).range := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨w,rfl⟩
      exact LinearMap.mem_range_self _ (σ x w)
    · rw [LinearMap.finrank_range_of_inj (hLeft x hx).injective,hRank x]
  have hρ : ContinuousOn ρ U :=
    hA.continuousOn.clm_comp (hCont.clm_comp continuousOn_const)
  let I := Fin (finrank ℝ (A x₀).range)
  let B : Basis I ℝ (A x₀).range := Module.finBasis ℝ (A x₀).range
  let coord (i : I) : (A x₀).range →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := (A x₀).range) (F' := ℝ) (B.coord i)
  let K : ℝ := ∑ i : I, ‖coord i‖
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ ↦ (coord i).opNorm_nonneg)
  let C : ℝ := 1 + K * ‖p‖
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hK p.opNorm_nonneg)
  have hKC : K * ‖p‖ ≤ C := le_add_of_nonneg_left zero_le_one
  let τ : ℝ := η / C
  have hτ : 0 < τ := div_pos hη hC
  have hEach (i : I) : ∀ᶠ x in 𝓝 x₀, ‖ℓ (ρ x (B i))‖ ≤ τ := by
    have hEval : ContinuousOn (fun x : X ↦ ℓ (ρ x (B i))) U :=
      ℓ.continuous.comp_continuousOn (hρ.clm_apply continuousOn_const)
    have hEvalAt : ContinuousAt (fun x : X ↦ ℓ (ρ x (B i))) x₀ :=
      (hEval x₀ hxU).continuousAt (hU.mem_nhds hxU)
    have hZero : ℓ (ρ x₀ (B i)) = 0 := DFunLike.congr_fun hKill (σ x₀ (B i))
    have hNorm : ContinuousAt (fun x : X ↦ ‖ℓ (ρ x (B i))‖) x₀ := hEvalAt.norm
    exact (hNorm.eventually_lt continuousAt_const
      (by simpa only [hZero,norm_zero] using hτ)).mono (fun _ hx ↦ hx.le)
  have hEvery : ∀ᶠ x in 𝓝 x₀, ∀ i : I, ‖ℓ (ρ x (B i))‖ ≤ τ := Filter.eventually_all.2 hEach
  filter_upwards [hEvery,hU.mem_nhds hxU] with x hNear hx
  intro w hw
  rw [← hR x hx] at hw
  obtain ⟨v,rfl⟩ := hw
  have hCoord (i : I) : coord i v = B.repr v i := rfl
  have hExp : (∑ i : I, coord i v • B i) = v := by
    simp only [hCoord,Basis.sum_repr]
  have hEvalExp : ℓ (ρ x v) = ∑ i : I, coord i v • ℓ (ρ x (B i)) := calc
    _ = ℓ (ρ x (∑ i : I, coord i v • B i)) := congrArg (fun z ↦ ℓ (ρ x z)) hExp.symm
    _ = _ := by simp only [map_sum,map_smul]
  have hV : ‖v‖ ≤ ‖p‖ * ‖ρ x v‖ := calc
    ‖v‖ = ‖p (ρ x v)‖ := congrArg norm (hLeft x hx v).symm
    _ ≤ _ := p.le_opNorm _
  have hScale : (K * ‖p‖) * τ ≤ η := calc
    _ ≤ C * τ := mul_le_mul_of_nonneg_right hKC hτ.le
    _ = _ := by rw [show τ = η/C from rfl,mul_comm C,div_mul_cancel₀ _ hC.ne']
  calc
    ‖ℓ (ρ x v)‖ = ‖∑ i : I, coord i v • ℓ (ρ x (B i))‖ := congrArg norm hEvalExp
    _ ≤ ∑ i : I, ‖coord i v • ℓ (ρ x (B i))‖ := norm_sum_le _ _
    _ ≤ ∑ i : I, (‖coord i‖ * ‖v‖) * τ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul ((coord i).le_opNorm v) (hNear i)
        (norm_nonneg _) (mul_nonneg (coord i).opNorm_nonneg (norm_nonneg v))
    _ = (K * τ) * ‖v‖ := by rw [show (K * τ) * ‖v‖ = (K * ‖v‖) * τ by ring]; simp only [K,Finset.sum_mul]
    _ ≤ (K * τ) * (‖p‖ * ‖ρ x v‖) := mul_le_mul_of_nonneg_left hV (mul_nonneg hK hτ.le)
    _ = ((K * ‖p‖) * τ) * ‖ρ x v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale (norm_nonneg _)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.eventually_small_on_constantRank_nativeTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.eventually_small_on_constantRank_nativeTrace
