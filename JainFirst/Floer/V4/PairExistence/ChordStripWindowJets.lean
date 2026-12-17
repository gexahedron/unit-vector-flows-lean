module

public import JainFirst.Floer.V4.PairExistence.ChordDecayBootstrap
public import JainFirst.StripEndscMeanValue
import all JainFirst.StripEndscMeanValue
import all JainFirst.Floer.V4.PairExistence.ChordDecayBootstrap

/-!
# Exponential jets on translated strip windows

The half-plane estimate applies uniformly to a family indexed by arbitrary
strip heights. A complex affine window preserves the equation and the full
within jets, with explicit operator-norm constants for the linear coordinate change.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology Pointwise

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JainFirst.Floer.V4

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "H" => boundaryHalfPlane

/-- The complex affine map for a lower, interior, or orientation-preserving upper window. -/
def chordStripWindow (reverse : Bool) (p : ℝ × ℝ) (z : ℂ) : ℝ × ℝ :=
  stripParam reverse p z

/-- The explicit real coordinates of the affine window. -/
theorem chordStripWindow_apply (reverse : Bool) (p : ℝ × ℝ) (z : ℂ) :
    chordStripWindow reverse p z = p + (if reverse then (-z.re, -z.im) else (z.re, z.im)) := by
  unfold chordStripWindow stripParam
  rw [stripLinear_apply]

omit [FiniteDimensional ℝ V] in
private theorem norm_stripParam_jet_comparisons (reverse : Bool) (p : ℝ × ℝ)
    {Ω : Opens ℂ} (hshape : (Ω : Set ℂ) ∩ H = (Ω : Set ℂ) ∩ chordStripWindow reverse p ⁻¹' S)
    (f : ℝ × ℝ → V) {z : ℂ} (hz : z ∈ (Ω : Set ℂ) ∩ H) (k : ℕ) :
    let e := stripLinear reverse
    ‖iteratedFDerivWithin ℝ k (f ∘ chordStripWindow reverse p) ((Ω : Set ℂ) ∩ H) z‖ ≤
      ‖iteratedFDerivWithin ℝ k f S (chordStripWindow reverse p z)‖ * ‖e.toContinuousLinearMap‖ ^ k ∧
    ‖iteratedFDerivWithin ℝ k f S (chordStripWindow reverse p z)‖ ≤
      ‖iteratedFDerivWithin ℝ k (f ∘ chordStripWindow reverse p) ((Ω : Set ℂ) ∩ H) z‖ *
        ‖e.symm.toContinuousLinearMap‖ ^ k := by
  let e := stripLinear reverse
  let U := (fun x : ℝ × ℝ ↦ p + x) ⁻¹' S
  have hU : U = Set.prod (univ : Set ℝ) (Icc (-p.2) (1 - p.2)) := by
    ext x
    change ((_ : ℝ) ∈ univ ∧ p.2 + x.2 ∈ T) ↔ (_ ∈ univ ∧ x.2 ∈ Icc (-p.2) (1 - p.2))
    simp only [mem_univ, true_and, mem_Icc]
    exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hu : UniqueDiffOn ℝ U := by
    rw [hU]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by linarith))
  have hUimg : p +ᵥ U = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨x - p, ?_, ?_⟩
      · change p + (x - p) ∈ S
        rwa [add_sub_cancel]
      · change p + (x - p) = x
        abel
  have hset : ((Ω : Set ℂ) ∩ H) =ᶠ[𝓝 z] e ⁻¹' U := by
    filter_upwards [Ω.isOpen.mem_nhds hz.1] with w hw
    rw [hshape]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hw, h⟩⟩
  have hmaps : e z ∈ U := ((show z ∈ (Ω : Set ℂ) ∩ chordStripWindow reverse p ⁻¹' S from hshape ▸ hz).2)
  let D := iteratedFDerivWithin ℝ k f S (chordStripWindow reverse p z)
  let G := iteratedFDerivWithin ℝ k (f ∘ chordStripWindow reverse p) ((Ω : Set ℂ) ∩ H) z
  have hG : G = D.compContinuousLinearMap (fun _ ↦ e.toContinuousLinearMap) := by
    dsimp only [G, D]
    rw [iteratedFDerivWithin_congr_set hset]
    change iteratedFDerivWithin ℝ k ((fun x : ℝ × ℝ ↦ f (p + x)) ∘ e) (e ⁻¹' U) z = _
    rw [e.iteratedFDerivWithin_comp_right _ hu hmaps,
      iteratedFDerivWithin_comp_add_left, hUimg]
    rfl
  have hD : D = G.compContinuousLinearMap (fun _ ↦ e.symm.toContinuousLinearMap) := by
    rw [hG]
    ext x
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  constructor
  · change ‖G‖ ≤ ‖D‖ * ‖e.toContinuousLinearMap‖ ^ k
    rw [hG]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      D.norm_compContinuousLinearMap_le (fun _ ↦ e.toContinuousLinearMap)
  · change ‖D‖ ≤ ‖G‖ * ‖e.symm.toContinuousLinearMap‖ ^ k
    rw [hD]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      G.norm_compContinuousLinearMap_le (fun _ ↦ e.symm.toContinuousLinearMap)

private theorem exists_uniform_scaled_halfPlane_family
    {ι : Type} {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V}
    (hR : Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {J : ℂ × V → V →L[ℝ] V} (hJ : ContDiff ℝ ∞ J) {a : ι → ℝ}
    (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1)
    {u : ι → ℂ → V}
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) ((Ω : Set ℂ) ∩ H))
    (hCR : ∀ n, ∀ z ∈ interior ((Ω : Set ℂ) ∩ H),
      fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ H) z 1 +
        J (z, u n z) (fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ H) z I) = 0)
    (hJ₂ : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ H, J (z, u n z) * J (z, u n z) = -1)
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ w, R (J (s, u n s) w) = -J (s, u n s) (R w))
    {C : ℝ} (hC : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ H,
      ‖u n z‖ ≤ C * a n ∧ ‖fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ H) z‖ ≤ C * a n)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ (Ω : Set ℂ) ∩ H) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (u n) ((Ω : Set ℂ) ∩ H) z‖ ≤ B * a n := by
  by_contra! h
  choose s z hz hb using fun n : ℕ ↦ h n (Nat.cast_nonneg n)
  obtain ⟨B, hB, hest⟩ := exists_halfPlane_jets_bound_of_scaled_value_gradient
    (u := u ∘ s) (a := a ∘ s) hR hΩ (J := fun z v ↦ J (z, v)) hJ
     (fun n ↦ ha (s n)) (fun n ↦ ha₁ (s n)) (fun n ↦ hu (s n))
    (fun n ↦ hCR (s n)) (fun n ↦ hJ₂ (s n)) (fun n ↦ huR (s n))
    (fun n ↦ hJR (s n)) (fun n ↦ hC (s n)) hK hKS k
  obtain ⟨n, hn⟩ := exists_nat_gt B
  exact (not_lt_of_ge ((hest n (z n) (hz n)).trans
    (mul_le_mul_of_nonneg_right hn.le (ha (s n)).le))) (hb n)

/-- A fixed affine window of the ordinary strip upgrades a common scale at
orders zero and one to the same scale at every canonical within derivative. -/
theorem exists_scaled_stripWindow_jets {ι : Type} {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V}
    (hR : Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (reverse : Bool) (p : ι → ℝ × ℝ)
    (hshape : ∀ n, (Ω : Set ℂ) ∩ H = (Ω : Set ℂ) ∩ chordStripWindow reverse (p n) ⁻¹' S)
    {J : ℂ × V → V →L[ℝ] V} (hJ : ContDiff ℝ ∞ J)
    {a : ι → ℝ} (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1)
    {f : ℝ × ℝ → V} {Q : Set (ℝ × ℝ)} (hf : ContDiffOn ℝ ∞ f Q)
    (hq : ∀ n, MapsTo (chordStripWindow reverse (p n)) ((Ω : Set ℂ) ∩ H) Q)
    (hlocal : ∀ n z, z ∈ (Ω : Set ℂ) ∩ H → Q ∈ 𝓝[S] (chordStripWindow reverse (p n) z))
    (hcr : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ H,
      let w := chordStripWindow reverse (p n) z
      fderivWithin ℝ f S w (1, 0) + J (z, f w) (fderivWithin ℝ f S w (0, 1)) = 0)
    (hJ₂ : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ H,
      let A := J (z, f (chordStripWindow reverse (p n) z))
      A * A = -1)
    (hfR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω →
      R (f (chordStripWindow reverse (p n) s)) = f (chordStripWindow reverse (p n) s))
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ w,
      let A := J (s, f (chordStripWindow reverse (p n) s))
      R (A w) = -A (R w))
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ H,
      let w := chordStripWindow reverse (p n) z
      ‖f w‖ ≤ C * a n ∧ ‖fderivWithin ℝ f S w‖ ≤ C * a n)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ (Ω : Set ℂ) ∩ H) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k f S (chordStripWindow reverse (p n) z)‖ ≤ B * a n := by
  let U := (Ω : Set ℂ) ∩ H
  let u (n : ι) := f ∘ chordStripWindow reverse (p n)
  let e := stripLinear reverse
  have hU : UniqueDiffOn ℝ U := by
    rw [show U = H ∩ (Ω : Set ℂ) from inter_comm _ _]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  have hsm (n : ι) : ContDiffOn ℝ ∞ (u n) U := by
    have hA : ContDiff ℝ ∞ (chordStripWindow reverse (p n)) := contDiff_const.add e.contDiff
    exact hf.comp hA.contDiffOn (hq n)
  have hD (n : ι) (z : ℂ) (hz : z ∈ U) : fderivWithin ℝ (u n) U z =
      (fderivWithin ℝ f S (chordStripWindow reverse (p n) z)).comp e.toContinuousLinearMap := by
    let w := chordStripWindow reverse (p n) z
    have hdiff := (hf _ (hq n hz)).differentiableWithinAt (by simp)
    have hF : HasFDerivWithinAt f (fderivWithin ℝ f S w) S w := by
      have h₁ : HasFDerivWithinAt f (fderivWithin ℝ f Q w) S w :=
        hdiff.hasFDerivWithinAt.mono_of_mem_nhdsWithin (hlocal n z hz)
      rw [h₁.fderivWithin ((uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) w
        (show w ∈ S from ((hshape n) ▸ (show z ∈ (Ω : Set ℂ) ∩ H from hz)).2))]
      exact h₁
    exact (hF.comp z (hasFDerivAt_stripParam reverse (p n) z).hasFDerivWithinAt
      (fun y hy ↦ ((hshape n) ▸ (show y ∈ (Ω : Set ℂ) ∩ H from hy)).2)).fderivWithin (hU z hz)
  have hub (n : ι) (z : ℂ) (hz : z ∈ U) :
      ‖u n z‖ ≤ C * (1 + ‖e.toContinuousLinearMap‖) * a n ∧
      ‖fderivWithin ℝ (u n) U z‖ ≤ C * (1 + ‖e.toContinuousLinearMap‖) * a n := by
    have h := hC n z hz
    have he : 0 ≤ ‖e.toContinuousLinearMap‖ := norm_nonneg _
    constructor
    · exact h.1.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC₀ (show 1 ≤ 1 + ‖e.toContinuousLinearMap‖ from
          le_add_of_nonneg_right he)) (ha n).le)
    · rw [hD n z hz]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc
        _ ≤ C * a n * ‖e.toContinuousLinearMap‖ := mul_le_mul_of_nonneg_right h.2 he
        _ ≤ (C * a n) * (1 + ‖e.toContinuousLinearMap‖) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (mul_nonneg hC₀ (ha n).le)
        _ = _ := by ring
  have hcr' (n : ι) (z : ℂ) (hz : z ∈ interior U) :
      fderivWithin ℝ (u n) U z 1 +
        J (z, u n z) (fderivWithin ℝ (u n) U z I) = 0 := by
    rw [hD n z (interior_subset hz)]
    have h := hcr n z (interior_subset hz)
    cases reverse
    · simpa only [e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        stripLinear_apply, Bool.false_eq_true, ite_false, one_re, one_im, I_re, I_im, u, comp_apply] using h
    · have h₁ : stripLinear true (1 : ℂ) = -((1, 0) : ℝ × ℝ) := by
        rw [stripLinear_apply]
        simp
      have h₂ : stripLinear true I = -((0, 1) : ℝ × ℝ) := by
        rw [stripLinear_apply]
        simp
      simpa only [e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        h₁, h₂, u, comp_apply, map_neg, ← neg_add, neg_eq_zero] using h
  obtain ⟨B, hB, hjet⟩ := exists_uniform_scaled_halfPlane_family hR hΩ hJ ha ha₁ hsm hcr'
    hJ₂ hfR hJR hub hK hKS k
  refine ⟨B * ‖e.symm.toContinuousLinearMap‖ ^ k, by positivity, fun n z hz ↦ ?_⟩
  have h := (norm_stripParam_jet_comparisons reverse (p n) (hshape n) f (hKS hz) k).2
  refine h.trans ?_
  rw [mul_right_comm B _ (a n)]
  exact mul_le_mul_of_nonneg_right (hjet n z hz) (by positivity)

end JainFirst.Floer.V4
