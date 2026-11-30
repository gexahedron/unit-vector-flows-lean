module

public import JainFirst.CompactnessG3dBoundaryEstimate
public import JainFirst.HigherConvergenceBasic
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.ReImTopology

/-!
# The boundary derivative estimate in arbitrary adapted coordinates

The straight-edge estimate is invariant under a fixed product change of real coordinates.
This version uses the model space of the Lagrangian directly, so that the converging adapted
charts can be used without choosing a Euclidean norm on that space.
-/

public noncomputable section

open Complex ComplexConjugate ContinuousLinearMap Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.HigherConvergence

/-- Solutions of the adapted boundary equation with locally bounded first jets have
equicontinuous first derivatives, in any finite-dimensional real boundary model. -/
theorem equicontinuousWithinAt_fderivWithin_of_adapted_equation
    {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set ℂ} (hU : IsOpen U) (hUc : ∀ z ∈ U, conj z ∈ U)
    {u : ι → ℂ → F × F} {A : ι → ℂ → (F × F) →L[ℝ] (F × F)}
    (hu : ∀ i, ContDiffOn ℝ 2 (u i) ({z : ℂ | 0 ≤ z.im} ∩ U))
    (hA : ∀ i, ContDiffOn ℝ 1 (A i) ({z : ℂ | 0 ≤ z.im} ∩ U))
    (hCR : ∀ i, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U,
      fderivWithin ℝ (u i) ({z : ℂ | 0 ≤ z.im} ∩ U) z I =
        A i z (fderivWithin ℝ (u i) ({z : ℂ | 0 ≤ z.im} ∩ U) z 1))
    (hsq : ∀ i, ∀ z ∈ {z : ℂ | 0 < z.im} ∩ U, ∀ v, A i z (A i z v) = -v)
    (hL : ∀ i, ∀ z ∈ U, z.im = 0 → (u i z).2 = 0)
    (hstd : ∀ i, ∀ z ∈ U, z.im = 0 → ∀ v, A i z v = (-v.2, v.1))
    (hbd : ∀ K, IsCompact K → K ⊆ {z : ℂ | 0 ≤ z.im} ∩ U →
      ∃ B, ∀ i, ∀ z ∈ K,
        ‖fderivWithin ℝ (u i) ({z : ℂ | 0 ≤ z.im} ∩ U) z‖ ≤ B ∧ ‖A i z‖ ≤ B ∧
        ‖fderivWithin ℝ (A i) ({z : ℂ | 0 ≤ z.im} ∩ U) z‖ ≤ B)
    {x : ℂ} (hx : x ∈ U) (hx₀ : x.im = 0) :
    EquicontinuousWithinAt
      (fun i ↦ fderivWithin ℝ (u i) ({z : ℂ | 0 ≤ z.im} ∩ U))
      ({z : ℂ | 0 ≤ z.im} ∩ U) x := by
  let m := Module.finrank ℝ F
  let b : F ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [m, Module.finrank_fintype_fun_eq_card])
  let e := b.prodCongr b
  let C := e.conjContinuousAlgEquiv.toContinuousLinearEquiv
  let S := {z : ℂ | 0 ≤ z.im} ∩ U
  let v (i : ι) := e ∘ u i
  let B (i : ι) := C ∘ A i
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hU
  have hDv (i : ι) (z : ℂ) (hz : z ∈ S) :
      fderivWithin ℝ (v i) S z = e.toContinuousLinearMap.comp (fderivWithin ℝ (u i) S z) :=
    (e.hasFDerivAt.comp_hasFDerivWithinAt z
      ((hu i).differentiableOn (by norm_num) z hz).hasFDerivWithinAt).fderivWithin (hS z hz)
  have hDB (i : ι) (z : ℂ) (hz : z ∈ S) :
      fderivWithin ℝ (B i) S z = C.toContinuousLinearMap.comp (fderivWithin ℝ (A i) S z) :=
    (C.hasFDerivAt.comp_hasFDerivWithinAt z
      ((hA i).differentiableOn_one z hz).hasFDerivWithinAt).fderivWithin (hS z hz)
  have hB (i : ι) (z : ℂ) (w) : B i z w = e (A i z (e.symm w)) := by
    simp [B, C, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  have hv := equicontinuousWithinAt_fderivWithin_of_adapted_cauchyRiemann
    (m := m) hU hUc (u := v) (A := B)
    (fun i ↦ e.contDiff.comp_contDiffOn (hu i))
    (fun i ↦ C.contDiff.comp_contDiffOn (hA i))
    (fun i z hz ↦ by
      rw [hDv i z hz, ContinuousLinearMap.comp_apply, hB, ContinuousLinearMap.comp_apply]
      change e ((fderivWithin ℝ (u i) S z) I) =
        e (A i z (e.symm (e ((fderivWithin ℝ (u i) S z) 1))))
      rw [e.symm_apply_apply, hCR i z hz])
    (fun i z hz w ↦ by rw [hB, hB, e.symm_apply_apply, hsq i z hz, map_neg,
      e.apply_symm_apply])
    (fun i z hz hz₀ ↦ by simp [v, e, hL i z hz hz₀])
    (fun i z hz hz₀ w ↦ by simp [hB, hstd i z hz hz₀, e])
    (fun K hK hKS ↦ by
      obtain ⟨D, hD⟩ := hbd K hK hKS
      let D' := |D| + 1
      have hDD : D ≤ D' := by dsimp [D']; linarith [le_abs_self D]
      refine ⟨max (‖e.toContinuousLinearMap‖ * D') (‖C.toContinuousLinearMap‖ * D'),
        fun i z hz ↦ ⟨?_, ?_, ?_⟩⟩
      · rw [hDv i z (hKS hz)]
        exact (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left
          ((hD i z hz).1.trans hDD) (norm_nonneg _)).trans (le_max_left _ _))
      · exact (C.toContinuousLinearMap.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
          ((hD i z hz).2.1.trans hDD) (norm_nonneg _)).trans (le_max_right _ _))
      · rw [hDB i z (hKS hz)]
        exact (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left
          ((hD i z hz).2.2.trans hDD) (norm_nonneg _)).trans (le_max_right _ _))) hx hx₀
  let T := (ContinuousLinearEquiv.refl ℝ ℂ).arrowCongr e
  have hT (D : ℂ →L[ℝ] F × F) : T D = e.toContinuousLinearMap.comp D := by
    apply ContinuousLinearMap.ext
    intro z
    change ((ContinuousLinearEquiv.refl ℝ ℂ).arrowCongr e D) z = _
    rw [ContinuousLinearEquiv.arrowCongr_apply]
    rfl
  have hTe : EquicontinuousWithinAt
      (fun i z ↦ T (fderivWithin ℝ (u i) S z)) S x := by
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at hv ⊢
    intro ε hε
    filter_upwards [hv ε hε, self_mem_nhdsWithin] with z hz hzS i
    have hh := hz i
    change dist (fderivWithin ℝ (v i) S x) (fderivWithin ℝ (v i) S z) < ε at hh
    simpa only [hDv i x ⟨hx₀.ge, hx⟩, hDv i z hzS, hT] using hh
  exact (T.isUniformEmbedding.isUniformInducing.equicontinuousWithinAt_iff
    (F := fun i ↦ fderivWithin ℝ (u i) S) (S := S)).2 hTe

/-- Spatial C¹ convergence of the coordinate fields supplies their local uniform bounds
along a continuously converging sequence of solutions. Thus a local first-derivative bound
for the solutions suffices for derivative equicontinuity at the straight edge. -/
theorem equicontinuousWithinAt_fderivWithin_of_converging_adapted_equation
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set ℂ} (hU : IsOpen U)
    {u : ℕ → ℂ → F × F} {A : ℕ → (F × F) → (F × F) →L[ℝ] (F × F)}
    {A₀ : (F × F) → (F × F) →L[ℝ] (F × F)} {p : F × F}
    (hu : ∀ n, ContDiffOn ℝ 2 (u n) ({z : ℂ | 0 ≤ z.im} ∩ U))
    (hA : ∀ n, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U, ContDiffAt ℝ 1 (A n) (u n z))
    (hconv : TendstoContDiffAt ℝ 1 A A₀ atTop p)
    (hCR : ∀ n, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U,
      fderivWithin ℝ (u n) ({z : ℂ | 0 ≤ z.im} ∩ U) z I =
        A n (u n z) (fderivWithin ℝ (u n) ({z : ℂ | 0 ≤ z.im} ∩ U) z 1))
    (hsq : ∀ n, ∀ z ∈ {z : ℂ | 0 < z.im} ∩ U, ∀ v,
      A n (u n z) (A n (u n z) v) = -v)
    (hL : ∀ n, ∀ z ∈ U, z.im = 0 → (u n z).2 = 0)
    (hstd : ∀ n, ∀ z ∈ U, z.im = 0 → ∀ v, A n (u n z) v = (-v.2, v.1))
    {B : ℝ} (hbd : ∀ n, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U,
      ‖fderivWithin ℝ (u n) ({z : ℂ | 0 ≤ z.im} ∩ U) z‖ ≤ B)
    {x : ℂ} (hx : x ∈ U) (hx₀ : x.im = 0)
    (hlim : Tendsto (fun q : ℕ × ℂ ↦ u q.1 q.2)
      (atTop ×ˢ 𝓝[{z : ℂ | 0 ≤ z.im} ∩ U] x) (𝓝 p)) :
    EquicontinuousWithinAt
      (fun n ↦ fderivWithin ℝ (u n) ({z : ℂ | 0 ≤ z.im} ∩ U))
      ({z : ℂ | 0 ≤ z.im} ∩ U) x := by
  let H := {z : ℂ | 0 ≤ z.im}
  let S := H ∩ U
  let C₀ := ‖A₀ p‖ + 1
  let C₁ := ‖fderiv ℝ A₀ p‖ + 1
  have hp : Tendsto (fun q : ℕ × ℂ ↦ (q.1, u q.1 q.2))
      (atTop ×ˢ 𝓝[S] x) (atTop ×ˢ 𝓝 p) := tendsto_fst.prodMk hlim
  have hbounds : ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝[S] x,
      ‖A q.1 (u q.1 q.2)‖ ≤ C₀ ∧ ‖fderiv ℝ (A q.1) (u q.1 q.2)‖ ≤ C₁ := by
    filter_upwards [(hconv.tendsto.comp hp).norm.eventually (gt_mem_nhds (lt_add_one _)),
      ((hconv.tendsto_fderiv le_rfl).comp hp).norm.eventually
        (gt_mem_nhds (lt_add_one _))] with q hq hq'
    exact ⟨hq.le, hq'.le⟩
  obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1 hbounds
  obtain ⟨N, hN⟩ := eventually_atTop.1 hP
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 hU x hx
  let ρ := min r s / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hs)
  let T := H ∩ ball x ρ
  have hTS : T ⊆ S := fun z hz ↦ ⟨hz.1,
    hsU (ball_subset_ball (half_le_self (lt_min hr hs).le |>.trans (min_le_right _ _)) hz.2)⟩
  have hT : UniqueDiffOn ℝ T := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hD (n : ℕ) (z : ℂ) (hz : z ∈ T) :
      fderivWithin ℝ (u n) T z = fderivWithin ℝ (u n) S z := by
    rw [fderivWithin_inter (isOpen_ball.mem_nhds hz.2),
      fderivWithin_inter (hU.mem_nhds (hTS hz).2)]
  have hsmall (n : ℕ) (z : ℂ) (hz : z ∈ T) :
      ‖A (n + N) (u (n + N) z)‖ ≤ C₀ ∧
      ‖fderiv ℝ (A (n + N)) (u (n + N) z)‖ ≤ C₁ := by
    apply hnear (hN _ (Nat.le_add_left _ _))
    exact hrV ⟨ball_subset_ball
      (half_le_self (lt_min hr hs).le |>.trans (min_le_left _ _)) hz.2, hTS hz⟩
  have hcomp (n : ℕ) : ContDiffOn ℝ 1 (A (n + N) ∘ u (n + N)) T :=
    fun z hz ↦ (hA _ z (hTS hz)).comp_contDiffWithinAt z
      (((hu _).mono hTS z hz).of_le (by norm_num))
  have hDA (n : ℕ) (z : ℂ) (hz : z ∈ T) :
      ‖fderivWithin ℝ (A (n + N) ∘ u (n + N)) T z‖ ≤ C₁ * |B| := by
    rw [fderivWithin_comp z (hA _ z (hTS hz)).differentiableAt_one.differentiableWithinAt
      (((hu _).mono hTS).differentiableOn (by norm_num) z hz) (mapsTo_univ _ _) (hT z hz),
      fderivWithin_univ]
    exact (opNorm_comp_le _ _).trans (mul_le_mul (hsmall n z hz).2
      (by rw [hD _ z hz]; exact (hbd _ z (hTS hz)).trans (le_abs_self _))
      (norm_nonneg _) (by dsimp [C₁]; positivity))
  have heq : EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (u (n + N)) T) T x :=
    equicontinuousWithinAt_fderivWithin_of_adapted_equation isOpen_ball
      (fun z hz ↦ by
        have hxconj : conj x = x := Complex.conj_eq_iff_im.2 hx₀
        have hd : dist (conj z) x = dist z x := by
          simpa only [hxconj] using Complex.dist_conj_conj z x
        exact mem_ball.2 (hd.trans_lt (mem_ball.1 hz)))
      (fun n ↦ (hu _).mono hTS) hcomp
      (fun n z hz ↦ by
        change (fderivWithin ℝ (u (n + N)) T z) I =
          A (n + N) (u (n + N) z) ((fderivWithin ℝ (u (n + N)) T z) 1)
        rw [hD _ z hz]
        exact hCR (n + N) z (hTS hz))
      (fun n z hz ↦ by
        have hi : 0 < z.im := hz.1
        exact hsq (n + N) z ⟨hi, (hTS ⟨hi.le, hz.2⟩).2⟩)
      (fun n z hz hz₀ ↦ hL (n + N) z (hTS ⟨hz₀.ge, hz⟩).2 hz₀)
      (fun n z hz hz₀ ↦ hstd (n + N) z (hTS ⟨hz₀.ge, hz⟩).2 hz₀)
      (fun K _ hKT ↦ ⟨max |B| (max C₀ (C₁ * |B|)), fun n z hz ↦
        ⟨by rw [hD _ z (hKT hz)]
            exact ((hbd _ z (hTS (hKT hz))).trans (le_abs_self _)).trans (le_max_left _ _),
          (hsmall n z (hKT hz)).1.trans ((le_max_left _ _).trans (le_max_right _ _)),
          (hDA n z (hKT hz)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩)
      (mem_ball_self hρ) hx₀
  have htail : EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (u (n + N)) S) S x := by
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at heq ⊢
    intro ε hε
    have hn : 𝓝[T] x = 𝓝[S] x := by
      rw [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (ball_mem_nhds x hρ)),
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hU.mem_nhds hx))]
    filter_upwards [hn ▸ heq ε hε,
      nhdsWithin_le_nhds (ball_mem_nhds x hρ), self_mem_nhdsWithin] with z hz hzT hzS n
    simpa only [hD _ x ⟨hx₀.ge, mem_ball_self hρ⟩, hD _ z ⟨hzS.1, hzT⟩] using hz n
  exact equicontinuousWithinAt_of_tail htail fun n ↦
    (hu n).continuousOn_fderivWithin
      ((uniqueDiffOn_setOfPred_le_im 0).inter hU) (by norm_num) x ⟨hx₀.ge, hx⟩

end JainFirst.HigherConvergence
