module

public import JainFirst.HigherJetLocalData
public import JainFirst.UniformHigherJetEstimates
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Uniform half-plane jets for local coordinate coefficients

The coordinate coefficients need only be smooth on an open target chart domain.
A common cutoff and compact image bounds discharge the global coefficient hypotheses
of the uniform half-plane estimate. The source and evaluation windows remain fixed.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Topology

namespace JainFirst.HigherConvergence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem weak_of_classical {S : Set ℂ} {u : ℂ → V} {A : V → V →L[ℝ] V}
    (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ 1 u S)
    (hCR : ∀ z ∈ S, fderivWithin ℝ u S z I = A (u z) (fderivWithin ℝ u S z 1))
    (hsq : ∀ z ∈ S, ∀ v, A (u z) (A (u z) v) = -v) :
    IsWeakCauchyRiemannOn 3 S (fun _ => A) 0 u := by
  let D := fderivWithin ℝ u S
  have hD : ContinuousOn D S := hu.continuousOn_fderivWithin hS le_rfl
  have hi : ContDiffOn ℝ 1 u (Opens.interior S) := hu.mono interior_subset
  have hw : HasWeakFDerivOn volume (Opens.interior S) u D := by
    apply hi.hasWeakFDerivOn_fderiv.congr_ae_deriv
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    exact (fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hz)).symm
  refine isWeakCauchyRiemannOn_iff.2
    ⟨hu.continuousOn, hu.continuousOn.memLpLoc, D, hw, hD.memLpLoc, ?_⟩
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
  change D z 1 + A (u z) (D z I) = 0
  rw [show D z I = A (u z) (D z 1) from hCR z (interior_subset hz),
    hsq z (interior_subset hz), add_neg_cancel]

/-- Smooth local target coefficients, converging in every order, give uniform higher
jets of classical half-plane solutions from compact image and initial gradient bounds.
The real boundary is included; no global extension or coefficient bound is assumed. -/
theorem exists_uniform_halfPlane_jets_of_local_data
    {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R)
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) {U C : Set V}
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    {A : ℕ → V → V →L[ℝ] V} {A₀ : V → V →L[ℝ] V} {u : ℕ → ℂ → V}
    (hA : ∀ n, ContDiffOn ℝ ∞ (A n) U) (hA₀ : ContDiffOn ℝ ∞ A₀ U)
    (hconv : ∀ k : ℕ, ∀ x ∈ U, TendstoContDiffAt ℝ k A A₀ atTop x)
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hm : ∀ n, MapsTo (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) C)
    (hCR : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im},
      fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z I =
        A n (u n z) (fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z 1))
    (hsq : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ∀ v,
      A n (u n z) (A n (u n z) v) = -v)
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hAR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v,
      R (A n (u n s) v) = -A n (u n s) (R v))
    (hgrad : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ B, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ B)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :
    ∀ k : ℕ, ∃ B, ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ B := by
  obtain ⟨B, B₀, hB, hB₀, heq, -, hc, -⟩ :=
    exists_uniform_smooth_cutoff_family hU hC hCU hA hA₀ hconv
  let S := (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}
  have hS : UniqueDiffOn ℝ S := by
    simpa only [inter_comm] using (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  have hBu (n : ℕ) (z : ℂ) (hz : z ∈ S) : B n (u n z) = A n (u n z) :=
    (heq _ (hm n hz)).self_of_nhds n
  have hBjoint (n : ℕ) : ContDiff ℝ ∞ (fun p : ℂ × V => B n p.2) :=
    (hB n).comp contDiff_snd
  have hcjoint (k : ℕ) (p : ℂ × V) : TendstoContDiffAt ℝ k
      (fun n (q : ℂ × V) => B n q.2) (fun q : ℂ × V => B₀ q.2) atTop p := by
    have hp : ContDiffAt ℝ k (Prod.snd : ℂ × V → V) p := contDiff_snd.contDiffAt
    exact (hc k p.2).comp hp.tendstoContDiffAt_const
      (Eventually.of_forall fun q => (hB q.1).contDiffAt.of_le (by simp))
      (Eventually.of_forall fun q => contDiff_snd.contDiffAt)
      (hB₀.contDiffAt.of_le (by simp)) hp
  have hsqB (n : ℕ) (z : ℂ) (hz : z ∈ S) (v : V) :
      B n (u n z) (B n (u n z) v) = -v := by
    rw [hBu n z hz]
    exact hsq n z hz v
  apply TauCeti.exists_uniform_halfPlane_jets_of_gradient_bounds
    (J := fun n _ => B n) (η := 0) hR hΩ (by norm_num : (2 : ℝ≥0∞) < 3)
    (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) hBjoint (fun _ => contDiff_const)
    (fun k L hL => by
      obtain ⟨D, -, hD⟩ := exists_uniform_jet_bound_of_convergence isOpen_univ hL
        (subset_univ L) (fun n => (hBjoint n).contDiffOn)
        (hB₀.comp contDiff_snd).contDiffOn (fun k p _ => hcjoint k p) k
      exact ⟨D, hD⟩)
    (fun k L hL => ⟨0, fun n i hi x hx => by simp⟩)
    (fun n => ?_) (fun n => weak_of_classical hS (hu n)
      (fun z hz => by rw [hBu n z hz]; exact hCR n z hz) (hsqB n)) huR
    (fun n s hs v => by
      rw [hBu n s ⟨hs, by simp⟩]
      exact hAR n s hs v)
    (fun K hKS _ => ⟨C, hC, fun n => (hm n).mono_left hKS⟩) hgrad hK hKS
  filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.inter
    (isClosed_le continuous_const continuous_im).measurableSet)] with z hz
  exact ContinuousLinearMap.ext fun v => hsqB n z hz v

/-- The localized uniform half-plane estimate in an arbitrary finite-dimensional
Lagrangian model `F × F`. The Euclidean norm and isometric reflection are constructed
in the proof; no inner product on the supplied model is required. -/
theorem exists_uniform_adapted_halfPlane_jets
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Opens ℂ} (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) {U C : Set (F × F)}
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    {A : ℕ → (F × F) → (F × F) →L[ℝ] (F × F)}
    {A₀ : (F × F) → (F × F) →L[ℝ] (F × F)} {u : ℕ → ℂ → F × F}
    (hA : ∀ n, ContDiffOn ℝ ∞ (A n) U) (hA₀ : ContDiffOn ℝ ∞ A₀ U)
    (hconv : ∀ k : ℕ, ∀ x ∈ U, TendstoContDiffAt ℝ k A A₀ atTop x)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hm : ∀ n, MapsTo (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) C)
    (hCR : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im},
      fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z I =
        A n (u n z) (fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z 1))
    (hsq : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ∀ v,
      A n (u n z) (A n (u n z) v) = -v)
    (hreal : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → (u n s).2 = 0)
    (hstd : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, A n (u n s) v = (-v.2, v.1))
    (hgrad : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ B, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ B)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :
    ∀ k : ℕ, ∃ B, ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ B := by
  obtain ⟨g, g₀, hg, hg₀, heq, -, hc, -⟩ :=
    exists_uniform_smooth_cutoff_family hU hC hCU hA hA₀ hconv
  let G := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  let b : F ≃L[ℝ] G := ContinuousLinearEquiv.ofFinrankEq
    (by simp [G, finrank_euclideanSpace])
  let T : (F × F) ≃L[ℝ] WithLp 2 (G × G) :=
    (b.prodCongr b).trans (WithLp.prodContinuousLinearEquiv 2 ℝ G G).symm
  let R : WithLp 2 (G × G) ≃ₗᵢ[ℝ] WithLp 2 (G × G) :=
    LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ G)
      (LinearIsometryEquiv.neg ℝ)
  let L := T.conjContinuousAlgEquiv.toContinuousLinearEquiv
  let B (n : ℕ) := L ∘ g n ∘ T.symm
  let B₀ := L ∘ g₀ ∘ T.symm
  let v (n : ℕ) := T ∘ u n
  let S := (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}
  have hS : UniqueDiffOn ℝ S := by
    simpa only [inter_comm] using (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  have hB (n : ℕ) : ContDiff ℝ ∞ (B n) :=
    L.contDiff.comp ((hg n).comp T.symm.contDiff)
  have hB₀ : ContDiff ℝ ∞ B₀ := L.contDiff.comp (hg₀.comp T.symm.contDiff)
  have hBc (k : ℕ) (y : WithLp 2 (G × G)) :
      TendstoContDiffAt ℝ k B B₀ atTop y := by
    have hpre := (hc k (T.symm y)).comp
      (T.symm.contDiff (n := k)).contDiffAt.tendstoContDiffAt_const
      (Eventually.of_forall fun q => (hg q.1).contDiffAt.of_le (by simp))
      (Eventually.of_forall fun _ => T.symm.contDiff.contDiffAt)
      (hg₀.contDiffAt.of_le (by simp)) T.symm.contDiff.contDiffAt
    exact (L.contDiff (n := k)).contDiffAt.tendstoContDiffAt_const.comp hpre
      (Eventually.of_forall fun _ => L.contDiff.contDiffAt)
      (Eventually.of_forall fun q => ((hg q.1).comp T.symm.contDiff).contDiffAt.of_le
        (by simp)) L.contDiff.contDiffAt ((hg₀.comp T.symm.contDiff).contDiffAt.of_le (by simp))
  have hBu (n : ℕ) (z : ℂ) (hz : z ∈ S) (w : WithLp 2 (G × G)) :
      B n (v n z) w = T (A n (u n z) (T.symm w)) := by
    have he := (heq _ (hm n hz)).self_of_nhds n
    simp [B, v, L, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, he]
  have hv (n : ℕ) : ContDiffOn ℝ ∞ (v n) S := T.contDiff.comp_contDiffOn (hu n)
  have hDv (n : ℕ) (z : ℂ) (hz : z ∈ S) :
      fderivWithin ℝ (v n) S z = T.toContinuousLinearMap.comp (fderivWithin ℝ (u n) S z) :=
    (T.hasFDerivAt.comp_hasFDerivWithinAt z
      ((hu n).differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (hS z hz)
  have hj := exists_uniform_halfPlane_jets_of_local_data (R := R)
    (fun w => (WithLp.ext_iff 2).2 (Prod.ext (by simp [R]) (by simp [R]))) hΩ
    isOpen_univ (hC.image T.continuous) (subset_univ _)
    (fun n => (hB n).contDiffOn) hB₀.contDiffOn (fun k y _ => hBc k y)
    (fun n => (hv n).of_le (by simp))
    (fun n z hz => mem_image_of_mem T (hm n hz))
    (fun n z hz => by
      rw [hDv n z hz, ContinuousLinearMap.comp_apply, hBu n z hz,
        ContinuousLinearMap.comp_apply]
      change T (fderivWithin ℝ (u n) S z I) =
        T (A n (u n z) (T.symm (T (fderivWithin ℝ (u n) S z 1))))
      rw [T.symm_apply_apply, hCR n z hz])
    (fun n z hz w => by
      rw [hBu n z hz, hBu n z hz, T.symm_apply_apply, hsq n z hz,
        map_neg, T.apply_symm_apply])
    (fun n s hs => (WithLp.ext_iff 2).2
      (Prod.ext (by simp [R, v, T]) (by simp [R, v, T, hreal n s hs])))
    (fun n s hs w => by
      have hz : (s : ℂ) ∈ S := ⟨hs, by simp⟩
      rw [hBu n s hz, hBu n s hz, hstd n s hs, hstd n s hs]
      exact (WithLp.ext_iff 2).2 (Prod.ext (by simp [R, T]) (by simp [R, T])))
    (fun Q hQS hQ => by
      obtain ⟨D, hD⟩ := hgrad Q hQS hQ
      refine ⟨‖T.toContinuousLinearMap‖ * D, fun n z hz => ?_⟩
      rw [hDv n z (hQS hz)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hD n z hz) (norm_nonneg _))) hK hKS
  intro k
  obtain ⟨D, hD⟩ := hj k
  refine ⟨‖T.symm.toContinuousLinearMap‖ * D, fun n z hz => ?_⟩
  have hrec : T.symm.toContinuousLinearMap ∘ v n = u n := by
    funext z
    exact T.symm_apply_apply _
  rw [← hrec]
  exact (T.symm.toContinuousLinearMap.norm_iteratedFDerivWithin_comp_left
    (hv n z (hKS hz)) hS (hKS hz) (by simp)).trans
      (mul_le_mul_of_nonneg_left (hD n z hz) (norm_nonneg _))

end JainFirst.HigherConvergence
