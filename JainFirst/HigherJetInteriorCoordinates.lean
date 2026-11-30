module

public import JainFirst.HigherJetLocalData
public import JainFirst.UniformHigherJetNonlinear
public import JainFirst.UniformHigherJetMorrey

/-!
# Uniform interior jets with local target coefficients

The quantitative interior bootstrap and Morrey estimate apply after one common
target cutoff. Smoothly converging local coefficients and initial compact gradient
bounds suffice for all orders on each fixed compact source window.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.HigherConvergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On every fixed compact interior source window, smooth local coefficients converging
in every order and compact first-derivative bounds imply uniform jets in all orders.
The coefficients and the target image window need not be globally defined smoothly. -/
theorem exists_uniform_interior_jets_of_local_data
    {Ω : Opens ℂ} {U C : Set V} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    {A : ℕ → V → V →L[ℝ] V} {A₀ : V → V →L[ℝ] V} {u : ℕ → ℂ → V}
    (hA : ∀ n, ContDiffOn ℝ ∞ (A n) U) (hA₀ : ContDiffOn ℝ ∞ A₀ U)
    (hconv : ∀ k : ℕ, ∀ x ∈ U, TendstoContDiffAt ℝ k A A₀ atTop x)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) Ω) (hm : ∀ n, MapsTo (u n) Ω C)
    (hCR : ∀ n, ∀ z ∈ Ω, fderiv ℝ (u n) z I = A n (u n z) (fderiv ℝ (u n) z 1))
    (hsq : ∀ n, ∀ z ∈ Ω, ∀ v, A n (u n z) (A n (u n z) v) = -v)
    (hgrad : ∀ K ⊆ (Ω : Set ℂ), IsCompact K →
      ∃ B, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (u n) z‖ ≤ B)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∀ k : ℕ, ∃ B, ∀ n, ∀ z ∈ K, ‖iteratedFDeriv ℝ k (u n) z‖ ≤ B := by
  obtain ⟨B, B₀, hB, hB₀, heq, -, hc, -⟩ :=
    exists_uniform_smooth_cutoff_family hU hC hCU hA hA₀ hconv
  have hBu (n : ℕ) (z : ℂ) (hz : z ∈ Ω) : B n (u n z) = A n (u n z) :=
    (heq _ (hm n hz)).self_of_nhds n
  have hBjoint (n : ℕ) : ContDiff ℝ ∞ (fun p : ℂ × V => B n p.2) :=
    (hB n).comp contDiff_snd
  have hcjoint (k : ℕ) (p : ℂ × V) : TendstoContDiffAt ℝ k
      (fun n (q : ℂ × V) => B n q.2) (fun q : ℂ × V => B₀ q.2) atTop p := by
    have hp : ContDiffAt ℝ k (Prod.snd : ℂ × V → V) p := contDiff_snd.contDiffAt
    exact (hc k p.2).comp hp.tendstoContDiffAt_const
      (Eventually.of_forall fun q => (hB q.1).contDiffAt.of_le (by simp))
      (Eventually.of_forall fun _ => contDiff_snd.contDiffAt)
      (hB₀.contDiffAt.of_le (by simp)) hp
  have hsqB (n : ℕ) (z : ℂ) (hz : z ∈ Ω) (v : V) :
      B n (u n z) (B n (u n z) v) = -v := by
    rw [hBu n z hz]
    exact hsq n z hz v
  have hw (n : ℕ) : IsWeakCauchyRiemannOn 3 Ω (fun _ => B n) 0 (u n) :=
    isWeakCauchyRiemannOn_of_contDiffOn ((hu n).of_le (by simp)) (fun z hz => by
      rw [hCR n z hz, ← hBu n z hz, hsqB n z hz]
      exact add_neg_cancel _)
  have hJ2 (n : ℕ) : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      B n (u n z) * B n (u n z) = -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact ContinuousLinearMap.ext fun v => hsqB n z hz v
  obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  intro k
  rcases k with _ | k
  · obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn continuousOn_id
    exact ⟨D, fun n z hz => by
      rw [norm_iteratedFDeriv_zero]
      exact hD _ (hm n (hKΩ hz))⟩
  obtain ⟨D, hD⟩ := TauCeti.exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_of_norm_fderiv_le
    (Ω := Ω) (p := 3) (ℓ := k + 1) (by norm_num) (by norm_num) (by omega)
    (fun n => (hBjoint n).of_le (by simp)) (fun _ => contDiff_const)
    (fun L hL => by
      obtain ⟨D, -, hD⟩ := exists_uniform_jet_bound_of_convergence isOpen_univ hL
        (subset_univ L) (fun n => (hBjoint n).contDiffOn)
        (hB₀.comp contDiff_snd).contDiffOn (fun k p _ => hcjoint k p) (k + 1)
      exact ⟨D, hD⟩)
    (fun L hL => ⟨0, fun n i hi x hx => by simp⟩) hJ2 hw
    (fun Q hQΩ _ => ⟨C, hC, fun n => (hm n).mono_left hQΩ⟩) hgrad hWc hWΩ
  obtain ⟨M, hM⟩ := TauCeti.exists_eNorm_iteratedFDeriv_le_mul_eLpNormWkp
    (F := V) (Ω := W) (p := 3) (by norm_num) (k + 1) hK hKW
  refine ⟨(M * D : ℝ≥0), fun n z hz => ?_⟩
  have hb := (hM (u n) (((hu n).mono (subset_closure.trans hWΩ)).of_le (by simp)) z hz).trans
    (mul_le_mul_right (hD n) _)
  rw [← ofReal_norm, ← ENNReal.coe_mul] at hb
  exact ENNReal.ofReal_le_coe.1 hb

end JainFirst.HigherConvergence
