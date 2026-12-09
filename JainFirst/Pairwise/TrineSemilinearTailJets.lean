module

public import JainFirst.UniformHigherJetEstimates
public import JainFirst.Floer.V4.PairExistence.ChordDecayTransport
public import JainFirst.Floer.V4.PairExistence.ChordStripWindowJets
public import JainFirst.Floer.V4.PairExistence.ChordWindowEnergy
public import JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
import all JainFirst.UniformHigherJetBoundary
import all JainFirst.UniformHigherJetNonlinear
import all JainFirst.Floer.V4.PairExistence.ChordDecayTransport
import all JainFirst.Floer.V4.PairExistence.ChordStripWindowJets
import all JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
import all JainFirst.StripEndscMeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fixed-principal estimates for nonlinear strip tails

These are local estimates for the actual semilinear equation. In particular,
the initial estimate uses the value norm and the equation, and does not assume
a gradient bound or membership of an exponentially weighted completion.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.Pairwise.TrineTail

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "H" => boundaryHalfPlane

/-- For a fixed principal symbol, the equation supplies the initial weak
gradient bound needed by the nonlinear higher-order estimates. The compact
image condition is a value condition on the solutions; no C¹ estimate is
assumed. This applies in particular to normalized semilinear tail windows. -/
theorem exists_fixedPrincipal_halfPlane_jets_of_compact_image
    {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R)
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {p : ℝ≥0} (hp : 2 < p)
    (A : V →L[ℝ] V) (hA₂ : A * A = -1)
    (hAR : ∀ v, R (A v) = -A (R v))
    {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hη : ∀ n, ContDiff ℝ ∞ (fun x : ℂ × V ↦ η n x.1 x.2))
    (hBη : ∀ k : ℕ, ∀ L : Set (ℂ × V), IsCompact L →
      ∃ B : ℝ, ∀ n, ∀ i ≤ k, ∀ x ∈ L,
        ‖iteratedFDeriv ℝ i (fun x : ℂ × V ↦ η n x.1 x.2) x‖ ≤ B)
    (hu : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ H)
      (fun _ _ ↦ A) (η n) (u n))
    (htrace : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hK : ∀ K ⊆ (Ω : Set ℂ) ∩ H, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    {K : Set ℂ} (hKc : IsCompact K) (hKΩ : K ⊆ (Ω : Set ℂ) ∩ H) :
    ∀ k : ℕ, ∃ B : ℝ, ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (u n) ((Ω : Set ℂ) ∩ H) z‖ ≤ B := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hp' : (2 : ℝ≥0∞) < p := by exact_mod_cast hp
  apply exists_bound_iteratedFDerivWithin_of_isWeakCauchyRiemannOn_halfPlane
    hR hΩ hp' ENNReal.coe_ne_top
    (fun _ ↦ contDiff_const) hη ?_ hBη
    (fun _ ↦ ae_of_all _ fun _ ↦ hA₂) hu htrace
    (fun _ _ _ v ↦ hAR v) hK ?_ hKc hKΩ
  · intro k L hL
    refine ⟨‖A‖, fun n i hi x hx ↦ ?_⟩
    cases i with
    | zero => simp only [norm_iteratedFDeriv_zero]; exact le_rfl
    | succ i =>
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  · intro W hWc hWΩ
    obtain ⟨W₁, hW₁, hWW₁, hW₁Ω, hW₁c⟩ :=
      exists_mapsTo_conj_between_and_isCompact_closure hWc hΩ hWΩ
    let S₁ := (W₁ : Set ℂ) ∩ H
    have hS₁ : MeasurableSet S₁ := W₁.isOpen.measurableSet.inter
      (measurableSet_le measurable_const measurable_im)
    have hS₁c : IsCompact (closure S₁) :=
      hW₁c.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
    have hAfinite : eLpNormWkp p S₁ 1 (fun _ : ℂ ↦ A) ≠ ⊤ :=
      (memWkpLoc_const (p := (p : ℝ≥0∞)) (U := (univ : Set ℂ)) (k := 1) A).eLpNormWkp_ne_top_of_closure_subset
        hS₁c (subset_univ _)
    let M : ℝ≥0 := (eLpNormWkp p S₁ 1 (fun _ : ℂ ↦ A)).toNNReal
    have hAM : eLpNormWkp p S₁ 1 (fun _ : ℂ ↦ A) ≤ M := by
      rw [ENNReal.coe_toNNReal hAfinite]
    obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn_halfPlane
      hR hW₁ hp 0 hWc hWW₁ M
    obtain ⟨K', hK', hK'u⟩ := hK _ (inter_subset_inter_left _ hW₁Ω)
      (hW₁c.inter_right (isClosed_le continuous_const continuous_im))
    obtain ⟨r, hr⟩ := hK'.isBounded.exists_norm_le
    obtain ⟨Bη, hBη₀⟩ := hBη 0 (closure (W₁ : Set ℂ) ×ˢ K') (hW₁c.prod hK')
    have hvolume : volume S₁ ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt
        ((measure_mono subset_closure).trans_lt hW₁c.measure_lt_top)).ne
    obtain ⟨Bu, hBu⟩ := exists_eLpNorm_le_of_ae_norm_le (E := V) (p := (p : ℝ≥0∞)) hvolume r
    obtain ⟨Bf, hBf⟩ := exists_eLpNorm_le_of_ae_norm_le (E := V) (p := (p : ℝ≥0∞)) hvolume Bη
    refine ⟨C * (Bf + Bu), fun n ↦ ?_⟩
    have hsub : S₁ ⊆ (Ω : Set ℂ) ∩ H :=
      inter_subset_inter_left _ (subset_closure.trans hW₁Ω)
    have huc : ContinuousOn (u n) S₁ := (hu n).continuousOn.mono hsub
    have hfc : ContinuousOn (fun z ↦ η n z (u n z)) S₁ :=
      (hη n).continuous.comp_continuousOn (continuousOn_id.prodMk huc)
    have hLpU : eLpNorm (u n) p (volume.restrict S₁) ≤ Bu := hBu _
      (huc.aestronglyMeasurable hS₁) ((ae_restrict_mem hS₁).mono fun z hz ↦
        hr _ (hK'u n ⟨subset_closure hz.1, hz.2⟩))
    have hLpF : eLpNorm (fun z ↦ η n z (u n z)) p (volume.restrict S₁) ≤ Bf :=
      hBf _ (hfc.aestronglyMeasurable hS₁) ((ae_restrict_mem hS₁).mono fun z hz ↦ by
        simpa only [norm_iteratedFDeriv_zero] using hBη₀ n 0 le_rfl
          (z, u n z) ⟨subset_closure hz.1, hK'u n ⟨subset_closure hz.1, hz.2⟩⟩)
    have hsol : IsWeakCauchyRiemannOn p S₁ (fun _ _ ↦ A)
        (fun z _ ↦ η n z (u n z)) (u n) :=
      (isWeakCauchyRiemannOn_congr_ae (J' := fun _ _ ↦ A)
        (η' := fun z _ ↦ η n z (u n z)) (.of_forall fun _ ↦ rfl)
        (.of_forall fun _ ↦ rfl)).1 ((hu n).mono hsub)
    have hWnorm : eLpNormWkp p ((W : Set ℂ) ∩ H) 1 (u n) ≤ C * (Bf + Bu) := by
      have h := hC (fun _ ↦ A) (fun z ↦ η n z (u n z)) (u n) hsol
        continuousOn_const (fun s hs ↦ htrace n s ((subset_closure.trans hW₁Ω) hs))
        (fun _ _ v ↦ hAR v) (ae_of_all _ fun _ ↦ hA₂) hAM
        (memWkpLoc_zero_iff.mpr hfc.memLpLoc)
      simp only [zero_add, eLpNormWkp_zero] at h
      exact h.trans (mul_le_mul_right (add_le_add hLpF hLpU) _)
    obtain ⟨D, hD, hDp, heq⟩ :=
      exists_hasWeakFDerivOn_interior_eLpNormWkp_succ_eq_of_ne_top
        (inter_setOf_im_nonneg_ae_eq_interior W)
        (ne_top_of_le_ne_top ENNReal.coe_ne_top hWnorm)
    refine ⟨D, hD, ?_⟩
    rw [eLpNormWkp_zero] at heq
    exact (le_add_self.trans_eq heq.symm).trans hWnorm

/-- The forcing in a tail window after division by its positive amplitude. -/
def normalizedForce (F : V → V) (a : ℝ) : ℂ → V → V :=
  fun _ v ↦ a⁻¹ • F (a • v)

omit [FiniteDimensional ℝ V] in
private theorem exists_scaled_force_jet_bound (F : V → V)
    (hF : ContDiff ℝ ∞ F) (hF₀ : F 0 = 0)
    {K : Set (ℂ × V)} (hK : IsCompact K) (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ k (fun x : ℂ × V ↦ F (a • x.2)) y‖ ≤ B * a := by
  let G (a : ℝ) (y : ℂ × V) := F (a • y.2)
  have hG : ContDiff ℝ ∞ (uncurry G) :=
    hF.comp (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))
  let D (p : ℝ × (ℂ × V)) := iteratedFDeriv ℝ k (G p.1) p.2
  have hD : ContDiff ℝ 1 D :=
    (Floer.V4.contDiff_iteratedFDeriv_parameter hG k).of_le (by simp)
  obtain ⟨B, hB⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
      (hD.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun a ha y hy ↦ ?_⟩
  have hG₀ : G 0 = 0 := by funext z; simp [G, hF₀]
  have hD₀ : D (0, y) = 0 := by
    change iteratedFDeriv ℝ k (G 0) y = 0
    rw [hG₀, iteratedFDeriv_zero]
    rfl
  let Q := Icc (0 : ℝ) 1 ×ˢ ({y} : Set (ℂ × V))
  have hb : ∀ p ∈ Q, ‖fderiv ℝ D p‖ ≤ max 0 B := by
    rintro ⟨b, z⟩ ⟨hb, hz⟩
    rw [mem_singleton_iff] at hz
    change z = y at hz
    subst z
    exact (hB (b, y) ⟨hb, hy⟩).trans (le_max_right _ _)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ ↦ hD.differentiable (by simp) p) hb
    ((convex_Icc (0 : ℝ) 1).prod (convex_singleton y))
    (show (0, y) ∈ Q from ⟨left_mem_Icc.mpr zero_le_one, mem_singleton _⟩)
    (show (a, y) ∈ Q from ⟨ha, mem_singleton _⟩)
  have hp : ‖(a, y) - (0, y)‖ = a := by
    rw [Prod.mk_sub_mk, Prod.norm_def, sub_self, sub_zero, norm_zero,
      Real.norm_eq_abs, abs_of_nonneg ha.1, max_eq_left ha.1]
  rw [hD₀, sub_zero, hp] at h
  exact h

omit [FiniteDimensional ℝ V] in
/-- Normalizing the actual smooth forcing by any positive amplitudes at most
one gives uniformly smooth coefficient families on compact sets. The proof
keeps the amplitude factor in every derivative before dividing; no extension
of the quotient at amplitude zero is assumed. -/
theorem normalizedForce_smooth_and_uniform (F : V → V)
    (hF : ContDiff ℝ ∞ F) (hF₀ : F 0 = 0)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1) :
    (∀ n, ContDiff ℝ ∞ (fun x : ℂ × V ↦ normalizedForce F (a n) x.1 x.2)) ∧
      ∀ k : ℕ, ∀ L : Set (ℂ × V), IsCompact L →
        ∃ B : ℝ, ∀ n, ∀ i ≤ k, ∀ x ∈ L,
          ‖iteratedFDeriv ℝ i
            (fun x : ℂ × V ↦ normalizedForce F (a n) x.1 x.2) x‖ ≤ B := by
  constructor
  · intro n
    exact (hF.comp (contDiff_snd.const_smul (a n))).const_smul _
  · intro k L hL
    choose B hB₀ hB using fun j ↦ exists_scaled_force_jet_bound F hF hF₀ hL j
    let b := ∑ j : Fin (k + 1), B j
    refine ⟨b, fun n i hi x hx ↦ ?_⟩
    let j : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hBi : B i ≤ b := show B (j : ℕ) ≤ b from
      Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ B (j : ℕ))
        (fun j _ ↦ hB₀ j) (Finset.mem_univ j)
    have hsm : ContDiffAt ℝ i (fun x : ℂ × V ↦ F (a n • x.2)) x :=
      (hF.comp (contDiff_snd.const_smul (a n))).contDiffAt.of_le (by simp)
    change ‖iteratedFDeriv ℝ i
      ((a n)⁻¹ • (fun x : ℂ × V ↦ F (a n • x.2))) x‖ ≤ b
    rw [iteratedFDeriv_const_smul_apply hsm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (ha n))]
    calc
      _ ≤ (a n)⁻¹ * (B i * a n) :=
        mul_le_mul_of_nonneg_left (hB i (a n) ⟨(ha n).le, ha₁ n⟩ x hx)
          (inv_nonneg.mpr (ha n).le)
      _ = B i := by field_simp [(ha n).ne']
      _ ≤ b := hBi

omit [FiniteDimensional ℝ V] in
/-- Positive normalization transports the actual weak semilinear equation.
It introduces no assumption on derivatives or on weighted norms. -/
theorem weak_equation_normalizedForce
    {p : ℝ≥0∞} {S : Set ℂ} {A : V →L[ℝ] V} {F : V → V} {u : ℂ → V}
    (hu : IsWeakCauchyRiemannOn p S (fun _ _ ↦ A) (fun _ v ↦ F v) u)
    {a : ℝ} (ha : a ≠ 0) :
    IsWeakCauchyRiemannOn p S (fun _ _ ↦ A) (normalizedForce F a) (a⁻¹ • u) := by
  obtain ⟨hc, hp, D, hD, hDp, heq⟩ := isWeakCauchyRiemannOn_iff.1 hu
  refine isWeakCauchyRiemannOn_iff.2 ⟨hc.const_smul _, hp.const_smul _, a⁻¹ • D,
    hD.const_smul _, hDp.const_smul _, ?_⟩
  filter_upwards [heq] with z hz
  have hscale : a • (a⁻¹ • u z) = u z := by simp [smul_smul, ha]
  simp only [Pi.smul_apply, FunLike.coe_smul, map_smul]
  rw [← smul_add, hz]
  exact (congrArg (a⁻¹ • ·) (congrArg F hscale)).symm

/-- With a fixed principal symbol, a common value scale alone propagates to
all derivatives. This strengthens the ordinary homogeneous window bootstrap
by deriving its initial derivative bound from the semilinear equation. The
index set may be arbitrary, so translated windows can be indexed by their
actual real strip heights. -/
theorem exists_halfPlane_jets_bound_of_scaled_values
    {ι : Type*} {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R)
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {p : ℝ≥0} (hp : 2 < p)
    (A : V →L[ℝ] V) (hA₂ : A * A = -1)
    (hAR : ∀ v, R (A v) = -A (R v))
    (F : V → V) (hF : ContDiff ℝ ∞ F) (hF₀ : F 0 = 0)
    (a : ι → ℝ) (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1)
    {u : ι → ℂ → V}
    (hu : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ H)
      (fun _ _ ↦ A) (fun _ v ↦ F v) (u n))
    (hsmooth : ∀ n, ContDiffOn ℝ ∞ (u n) ((Ω : Set ℂ) ∩ H))
    (htrace : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    {C : ℝ} (hC : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ H, ‖u n z‖ ≤ C * a n)
    {K : Set ℂ} (hKc : IsCompact K) (hKΩ : K ⊆ (Ω : Set ℂ) ∩ H) (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (u n) ((Ω : Set ℂ) ∩ H) z‖ ≤ B * a n := by
  by_contra! h
  choose s z hz hbad using fun n : ℕ ↦ h n (Nat.cast_nonneg n)
  let v : ℕ → ℂ → V := fun n ↦ (a (s n))⁻¹ • u (s n)
  have hscale (n : ℕ) (z : ℂ) : a (s n) • v n z = u (s n) z := by
    simp [v, smul_smul, (ha (s n)).ne']
  obtain ⟨hη, hBη⟩ := normalizedForce_smooth_and_uniform F hF hF₀
    (a ∘ s) (fun n ↦ ha (s n)) (fun n ↦ ha₁ (s n))
  have hv : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ H)
      (fun _ _ ↦ A) (normalizedForce F (a (s n))) (v n) :=
    fun n ↦ weak_equation_normalizedForce (hu (s n)) (ha (s n)).ne'
  have hvtrace : ∀ n, ∀ r : ℝ, (r : ℂ) ∈ Ω → R (v n r) = v n r := by
    intro n r hr
    change R ((a (s n))⁻¹ • u (s n) r) = (a (s n))⁻¹ • u (s n) r
    rw [map_smul, htrace (s n) r hr]
  have hvnorm : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ H, ‖v n z‖ ≤ C := by
    intro n z hz
    change ‖(a (s n))⁻¹ • u (s n) z‖ ≤ C
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha (s n)))]
    calc
      _ ≤ (a (s n))⁻¹ * (C * a (s n)) :=
        mul_le_mul_of_nonneg_left (hC (s n) z hz) (inv_nonneg.mpr (ha (s n)).le)
      _ = C := by field_simp [(ha (s n)).ne']
  have hvK : ∀ K ⊆ (Ω : Set ℂ) ∩ H, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (v n) K K' := by
    intro K hK hKc
    refine ⟨closedBall (0 : V) (max 0 C), isCompact_closedBall _ _, fun n z hz ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact (hvnorm n z (hK hz)).trans (le_max_right _ _)
  obtain ⟨B, hB⟩ := exists_fixedPrincipal_halfPlane_jets_of_compact_image
    hR hΩ hp A hA₂ hAR hη hBη hv hvtrace hvK hKc hKΩ k
  have huniq : UniqueDiffOn ℝ ((Ω : Set ℂ) ∩ H) := by
    change UniqueDiffOn ℝ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})
    rw [inter_comm]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 B)
  have he : u (s n) = a (s n) • v n := funext fun z ↦ (hscale n z).symm
  have hsm : ContDiffOn ℝ ∞ (v n) ((Ω : Set ℂ) ∩ H) :=
    (hsmooth (s n)).const_smul _
  have hbound : ‖iteratedFDerivWithin ℝ k (u (s n)) ((Ω : Set ℂ) ∩ H) (z n)‖ ≤
      (n : ℝ) * a (s n) := by
    rw [he, iteratedFDerivWithin_const_smul_apply
      ((hsm (z n) (hKΩ (hz n))).of_le (by simp)) huniq (hKΩ (hz n)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (ha (s n)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hB n (z n) (hz n)).trans ((le_max_right 0 B).trans hn.le)) (ha (s n)).le
  exact (not_lt_of_ge hbound) (hbad n)

private theorem classical_semilinear_to_weak {p : ℝ≥0∞} {S : Set ℂ}
    (hS : UniqueDiffOn ℝ S) {A : V →L[ℝ] V} {F : V → V} {u : ℂ → V}
    (hu : ContDiffOn ℝ 1 u S)
    (hcr : ∀ z ∈ interior S, fderivWithin ℝ u S z 1 +
      A (fderivWithin ℝ u S z I) = F (u z)) :
    IsWeakCauchyRiemannOn p S (fun _ _ ↦ A) (fun _ v ↦ F v) u := by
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
  exact hcr z hz

/-- Actual affine windows of a semilinear strip inherit all jet estimates
from their value scale. This preserves the original real-strip derivative
and includes either physical boundary by an orientation-preserving half-turn. -/
theorem exists_semilinear_stripWindow_jets_of_scaled_values
    {ι : Type*} {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V}
    (hR : Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (reverse : Bool) (p : ι → ℝ × ℝ)
    (hshape : ∀ n, (Ω : Set ℂ) ∩ H = (Ω : Set ℂ) ∩
      Floer.V4.chordStripWindow reverse (p n) ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1))
    (A : V →L[ℝ] V) (hA₂ : A * A = -1)
    (hAR : ∀ v, R (A v) = -A (R v))
    (F : V → V) (hF : ContDiff ℝ ∞ F) (hF₀ : F 0 = 0)
    {a : ι → ℝ} (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1)
    {f : ℝ × ℝ → V} {Q : Set (ℝ × ℝ)} (hf : ContDiffOn ℝ ∞ f Q)
    (hq : ∀ n, MapsTo (Floer.V4.chordStripWindow reverse (p n)) ((Ω : Set ℂ) ∩ H) Q)
    (hlocal : ∀ n z, z ∈ (Ω : Set ℂ) ∩ H →
      Q ∈ 𝓝[univ ×ˢ Icc (0 : ℝ) 1] (Floer.V4.chordStripWindow reverse (p n) z))
    (hcr : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ H,
      let w := Floer.V4.chordStripWindow reverse (p n) z
      fderivWithin ℝ f (univ ×ˢ Icc (0 : ℝ) 1) w (1, 0) +
        A (fderivWithin ℝ f (univ ×ˢ Icc (0 : ℝ) 1) w (0, 1)) = F (f w))
    (hfR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω →
      R (f (Floer.V4.chordStripWindow reverse (p n) s)) =
        f (Floer.V4.chordStripWindow reverse (p n) s))
    {C : ℝ} (hC : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ H,
      ‖f (Floer.V4.chordStripWindow reverse (p n) z)‖ ≤ C * a n)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ (Ω : Set ℂ) ∩ H) (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc (0 : ℝ) 1)
        (Floer.V4.chordStripWindow reverse (p n) z)‖ ≤ B * a n := by
  let S := (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1
  let U := (Ω : Set ℂ) ∩ H
  let u (n : ι) := f ∘ Floer.V4.chordStripWindow reverse (p n)
  let e := stripLinear reverse
  let G (v : V) := if reverse then -F v else F v
  have hG : ContDiff ℝ ∞ G := by
    cases reverse
    · simpa [G] using hF
    · simpa [G] using hF.neg
  have hG₀ : G 0 = 0 := by cases reverse <;> simp [G, hF₀]
  have hU : UniqueDiffOn ℝ U := by
    change UniqueDiffOn ℝ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})
    rw [inter_comm]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  have hsm (n : ι) : ContDiffOn ℝ ∞ (u n) U := by
    have hmap : ContDiff ℝ ∞ (Floer.V4.chordStripWindow reverse (p n)) :=
      contDiff_const.add e.contDiff
    exact hf.comp hmap.contDiffOn (hq n)
  have hD (n : ι) (z : ℂ) (hz : z ∈ U) : fderivWithin ℝ (u n) U z =
      (fderivWithin ℝ f S (Floer.V4.chordStripWindow reverse (p n) z)).comp
        e.toContinuousLinearMap := by
    let w := Floer.V4.chordStripWindow reverse (p n) z
    have hdiff := (hf _ (hq n hz)).differentiableWithinAt (by simp)
    have hF : HasFDerivWithinAt f (fderivWithin ℝ f S w) S w := by
      have h₁ : HasFDerivWithinAt f (fderivWithin ℝ f Q w) S w :=
        hdiff.hasFDerivWithinAt.mono_of_mem_nhdsWithin (hlocal n z hz)
      rw [h₁.fderivWithin ((uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) w
        (show w ∈ S from ((hshape n) ▸ (show z ∈ (Ω : Set ℂ) ∩ H from hz)).2))]
      exact h₁
    exact (hF.comp z (hasFDerivAt_stripParam reverse (p n) z).hasFDerivWithinAt
      (fun y hy ↦ ((hshape n) ▸ (show y ∈ (Ω : Set ℂ) ∩ H from hy)).2)).fderivWithin (hU z hz)
  have hcr' (n : ι) (z : ℂ) (hz : z ∈ interior U) :
      fderivWithin ℝ (u n) U z 1 + A (fderivWithin ℝ (u n) U z I) = G (u n z) := by
    rw [hD n z (interior_subset hz)]
    have h := hcr n z (interior_subset hz)
    cases reverse
    · simpa only [e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        stripLinear_apply, Bool.false_eq_true, ite_false, one_re, one_im, I_re, I_im,
        u, comp_apply, G] using h
    · have h₁ : stripLinear true (1 : ℂ) = -((1, 0) : ℝ × ℝ) := by
        rw [stripLinear_apply]; simp
      have h₂ : stripLinear true I = -((0, 1) : ℝ × ℝ) := by
        rw [stripLinear_apply]; simp
      simpa only [e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        h₁, h₂, u, comp_apply, map_neg, ← neg_add, G, ite_true] using congrArg Neg.neg h
  have hweak (n : ι) : IsWeakCauchyRiemannOn 4 U
      (fun _ _ ↦ A) (fun _ v ↦ G v) (u n) :=
    classical_semilinear_to_weak hU ((hsm n).of_le (by simp)) (hcr' n)
  obtain ⟨B, hB, hjet⟩ := exists_halfPlane_jets_bound_of_scaled_values
    hR hΩ (p := (4 : ℝ≥0)) (by norm_num) A hA₂ hAR G hG hG₀ a ha ha₁
    hweak hsm hfR hC hK hKS k
  refine ⟨B * ‖e.symm.toContinuousLinearMap‖ ^ k, by positivity, fun n z hz ↦ ?_⟩
  have h := (Floer.V4.norm_stripParam_jet_comparisons reverse (p n) (hshape n) f (hKS hz) k).2
  refine h.trans ?_
  rw [mul_right_comm B _ (a n)]
  exact mul_le_mul_of_nonneg_right (hjet n z hz) (by positivity)

private theorem exists_two_halfStripWindow_geometry (upper : Bool) :
    ∃ (Ω : Opens ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ (Ω : Set ℂ) ∩ H ∧
      MapsTo (starRingEnd ℂ) Ω Ω ∧ (∀ z ∈ Ω, |z.re| ≤ 1) ∧
      (∀ s : ℝ, (Ω : Set ℂ) ∩ H = (Ω : Set ℂ) ∩
        Floer.V4.chordStripWindow upper (s, if upper then 1 else 0) ⁻¹'
          (univ ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ (if upper then Icc (1 / 2 : ℝ) 1 else Icc 0 (1 / 2)),
        ∃ z ∈ K, Floer.V4.chordStripWindow upper (0, if upper then 1 else 0) z = (0, t)) := by
  let Ω : Opens ℂ := ⟨{z | |z.re| < 1 ∧ |z.im| < (3 / 4 : ℝ)},
    (isOpen_lt continuous_re.abs continuous_const).inter
      (isOpen_lt continuous_im.abs continuous_const)⟩
  let g (t : ℝ) : ℂ := (t : ℂ) * I
  let K := g '' Icc (0 : ℝ) (1 / 2)
  have hg (t : ℝ) : (g t).re = 0 ∧ (g t).im = t := by simp [g]
  have hK : IsCompact K := isCompact_Icc.image
    (Complex.continuous_ofReal.mul continuous_const)
  refine ⟨Ω, K, hK, ?_, ?_, fun z hz ↦ hz.1.le, ?_, ?_⟩
  · rintro z ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · change |(g t).re| < 1 ∧ |(g t).im| < (3 / 4 : ℝ)
      rw [(hg t).1, (hg t).2, abs_of_nonneg ht.1]
      exact ⟨by norm_num, ht.2.trans_lt (by norm_num)⟩
    · change 0 ≤ (g t).im
      simpa only [(hg t).2] using ht.1
  · intro z hz
    change |z.re| < 1 ∧ |z.im| < (3 / 4 : ℝ) at hz
    change |(starRingEnd ℂ z).re| < 1 ∧ |(starRingEnd ℂ z).im| < (3 / 4 : ℝ)
    simpa only [conj_re, conj_im, abs_neg] using hz
  · intro s
    ext z
    refine and_congr_right fun hz ↦ ?_
    have him : z.im < (3 / 4 : ℝ) := (le_abs_self z.im).trans_lt hz.2
    change 0 ≤ z.im ↔ Floer.V4.chordStripWindow upper (s, if upper then 1 else 0) z ∈
      (univ ×ˢ Icc (0 : ℝ) 1)
    rw [Floer.V4.chordStripWindow_apply]
    cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk_add_mk,
      zero_add, mem_prod, mem_univ, true_and, mem_Icc] <;> constructor
    · intro h; exact ⟨h, by linarith⟩
    · intro h; exact h.1
    · intro h; constructor <;> linarith
    · intro h; linarith [h.2]
  · intro t ht
    cases upper
    · refine ⟨g t, ⟨t, ht, rfl⟩, ?_⟩
      simp [Floer.V4.chordStripWindow_apply, g]
    · refine ⟨g (1 - t), ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, ?_⟩
      simp [Floer.V4.chordStripWindow_apply, g]

/-- Exponential values at a genuine semilinear end imply exponential decay
of every original within jet. The zero-rate case gives the uniform local
regularity needed before applying the square-integral decay estimate. -/
theorem exists_semilinear_tail_jets_of_value_scale
    (A : V →L[ℝ] V) (hA₂ : A * A = -1)
    (R₀ R₁ : V ≃ₗᵢ[ℝ] V) (hR₀ : Involutive R₀) (hR₁ : Involutive R₁)
    (hAR₀ : ∀ v, R₀ (A v) = -A (R₀ v)) (hAR₁ : ∀ v, R₁ (A v) = -A (R₁ v))
    (F : V → V) (hF : ContDiff ℝ ∞ F) (hF₀ : F 0 = 0)
    {f : ℝ × ℝ → V} {r : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici r ×ˢ Icc (0 : ℝ) 1))
    (hcr : ∀ s ≥ r, ∀ t ∈ Icc (0 : ℝ) 1,
      fderivWithin ℝ f (univ ×ˢ Icc (0 : ℝ) 1) (s, t) (1, 0) +
        A (fderivWithin ℝ f (univ ×ˢ Icc (0 : ℝ) 1) (s, t) (0, 1)) = F (f (s, t)))
    (htrace₀ : ∀ s ≥ r, R₀ (f (s, 0)) = f (s, 0))
    (htrace₁ : ∀ s ≥ r, R₁ (f (s, 1)) = f (s, 1))
    {rate C : ℝ} (hrate : 0 ≤ rate) (hC : 0 ≤ C)
    (hvalue : ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f (s, t)‖ ≤ C * Real.exp (-rate * s)) (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ≤
        B * Real.exp (-rate * s) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 hvalue
  let b := max 0 (max r a) + 2
  let ι := Ici b
  let scale (s : ι) := Real.exp (-rate * (s : ℝ))
  have hscale₀ (s : ι) : 0 < scale s := Real.exp_pos _
  have hscale₁ (s : ι) : scale s ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hrate)
      ((by dsimp [b]; positivity : (0 : ℝ) ≤ b).trans s.property))
  have hside (upper : Bool) (R : V ≃ₗᵢ[ℝ] V) (hR : Involutive R)
      (hAR : ∀ v, R (A v) = -A (R v))
      (htrace : ∀ s ≥ r, R (f (s, if upper then 1 else 0)) = f (s, if upper then 1 else 0)) :
      ∃ B ≥ (0 : ℝ), ∀ᶠ s : ℝ in atTop,
        ∀ t ∈ (if upper then Icc (1 / 2 : ℝ) 1 else Icc 0 (1 / 2)),
          ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ≤
            B * Real.exp (-rate * s) := by
    obtain ⟨Ω, K, hK, hKU, hΩ, hwidth, hshape, hcover⟩ :=
      exists_two_halfStripWindow_geometry upper
    let c : ℝ := if upper then 1 else 0
    let p (s : ι) : ℝ × ℝ := (s, c)
    let q (s : ι) := Floer.V4.chordStripWindow upper (p s)
    let Q := Ici r ×ˢ Icc (0 : ℝ) 1
    have htail (s : ι) {z : ℂ} (hz : z ∈ (Ω : Set ℂ) ∩ H) :
        r < (q s z).1 ∧ a ≤ (q s z).1 ∧ q s z ∈ (univ ×ˢ Icc (0 : ℝ) 1) := by
      have hd := abs_le.1 (Floer.V4.chordStripWindow_fst_dist_le upper (s : ℝ) c (hwidth z hz.1))
      have hs := s.property
      change b ≤ (s : ℝ) at hs
      change -1 ≤ (q s z).1 - (s : ℝ) ∧ (q s z).1 - (s : ℝ) ≤ 1 at hd
      have hr : r + 1 < b := by dsimp [b]; linarith [le_max_left r a, le_max_right 0 (max r a)]
      have ha' : a + 1 < b := by dsimp [b]; linarith [le_max_right r a, le_max_right 0 (max r a)]
      refine ⟨by linarith [hd.1], by linarith [hd.1], ?_⟩
      exact ((hshape s) ▸ hz).2
    have hmap (s : ι) : MapsTo (q s) ((Ω : Set ℂ) ∩ H) Q :=
      fun z hz ↦ ⟨(htail s hz).1.le, (htail s hz).2.2.2⟩
    have hlocal (s : ι) (z : ℂ) (hz : z ∈ (Ω : Set ℂ) ∩ H) :
        Q ∈ 𝓝[univ ×ˢ Icc (0 : ℝ) 1] (q s z) := by
      have he : Q = (univ ×ˢ Icc (0 : ℝ) 1) ∩ Prod.fst ⁻¹' Ici r := by
        ext w
        exact ⟨fun hw ↦ ⟨⟨mem_univ _, hw.2⟩, hw.1⟩, fun hw ↦ ⟨hw.2, hw.1.2⟩⟩
      rw [he]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.preimage_mem_nhds (Ici_mem_nhds (htail s hz).1)))
    have hvalues (s : ι) (z : ℂ) (hz : z ∈ (Ω : Set ℂ) ∩ H) :
        ‖f (q s z)‖ ≤ (C * Real.exp rate) * scale s := by
      have hd := abs_le.1 (Floer.V4.chordStripWindow_fst_dist_le upper (s : ℝ) c (hwidth z hz.1))
      have h := ha (q s z).1 (htail s hz).2.1 (q s z).2 (htail s hz).2.2.2
      have hExp : Real.exp (-rate * (q s z).1) ≤ Real.exp rate * scale s := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_left hd.1 hrate]
      exact (h.trans (mul_le_mul_of_nonneg_left hExp hC)).trans_eq (by ring)
    obtain ⟨B, hB, hjet⟩ := exists_semilinear_stripWindow_jets_of_scaled_values
      hR hΩ upper p (fun s ↦ hshape s) A hA₂ hAR F hF hF₀ hscale₀ hscale₁ hf hmap hlocal
      (fun s z hz ↦ hcr _ (htail s hz).1.le _ (htail s hz).2.2.2)
      (fun s y hy ↦ by
        have hz : (y : ℂ) ∈ (Ω : Set ℂ) ∩ H := ⟨hy, by simp [boundaryHalfPlane]⟩
        have hc : (q s y).2 = c := by cases upper <;> simp [q, p, c, Floer.V4.chordStripWindow_apply]
        have h := htrace (q s y).1 (htail s hz).1.le
        change R (f ((q s y).1, c)) = f ((q s y).1, c) at h
        rw [← hc] at h
        simpa only [Prod.mk.eta] using h)
      hvalues hK hKU k
    refine ⟨B, hB, (eventually_ge_atTop b).mono fun s hs t ht ↦ ?_⟩
    obtain ⟨z, hz, he⟩ := hcover t ht
    have hpoint : q (⟨s, hs⟩ : ι) z = (s, t) := by
      rw [Floer.V4.chordStripWindow_apply] at he
      cases upper <;> simp [q, p, c, Floer.V4.chordStripWindow_apply] at he ⊢ <;> tauto
    simpa only [q, hpoint, scale] using hjet (⟨s, hs⟩ : ι) z hz
  obtain ⟨B₀, hB₀, hlow⟩ := hside false R₀ hR₀ hAR₀ htrace₀
  obtain ⟨B₁, hB₁, hupp⟩ := hside true R₁ hR₁ hAR₁ htrace₁
  refine ⟨B₀ + B₁, add_nonneg hB₀ hB₁, ?_⟩
  filter_upwards [hlow, hupp] with s h₀ h₁ t ht
  by_cases h : t ≤ 1 / 2
  · exact (h₀ t ⟨ht.1, h⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB₁) (Real.exp_pos _).le)
  · exact (h₁ t ⟨(lt_of_not_ge h).le, ht.2⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₀) (Real.exp_pos _).le)

/-- Exponential square-integral decay at an actual smooth semilinear strip end
implies all-order pointwise exponential decay, including both trace edges.
Uniform local regularity is proved from the bounded values and the equation
before it is used in the pointwise square-integral estimate. -/
theorem exists_semilinear_tail_allOrders_of_L2_tail
    (A : V →L[ℝ] V) (hA₂ : A * A = -1)
    (R₀ R₁ : V ≃ₗᵢ[ℝ] V) (hR₀ : Involutive R₀) (hR₁ : Involutive R₁)
    (hAR₀ : ∀ v, R₀ (A v) = -A (R₀ v)) (hAR₁ : ∀ v, R₁ (A v) = -A (R₁ v))
    (F : V → V) (hF : ContDiff ℝ ∞ F) (hF₀ : F 0 = 0)
    {f : ℝ × ℝ → V} {r : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici r ×ˢ Icc (0 : ℝ) 1))
    (hcr : ∀ s ≥ r, ∀ t ∈ Icc (0 : ℝ) 1,
      fderivWithin ℝ f (univ ×ˢ Icc (0 : ℝ) 1) (s, t) (1, 0) +
        A (fderivWithin ℝ f (univ ×ˢ Icc (0 : ℝ) 1) (s, t) (0, 1)) = F (f (s, t)))
    (htrace₀ : ∀ s ≥ r, R₀ (f (s, 0)) = f (s, 0))
    (htrace₁ : ∀ s ≥ r, R₁ (f (s, 1)) = f (s, 1))
    {M E α : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) (hα : 0 < α)
    (hbound : ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖f (s, t)‖ ≤ M)
    (hI : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (Ici r ×ˢ Icc (0 : ℝ) 1))
    (hL2 : ∀ s ≥ r, (∫ z in Ici s ×ˢ Icc (0 : ℝ) 1, ‖f z‖ ^ 2) ≤
      E * Real.exp (-α * s)) :
    ∀ k : ℕ, ∃ B ≥ (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ≤
        B * Real.exp (-(α / 4) * s) := by
  let T := Icc (0 : ℝ) 1
  let S := (univ : Set ℝ) ×ˢ T
  let Q := Ici r ×ˢ T
  have hzero : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      ‖f (s, t)‖ ≤ M * Real.exp (-(0 : ℝ) * s) := by
    simpa only [T, neg_zero, zero_mul, Real.exp_zero, mul_one] using hbound
  obtain ⟨D, hD₀, hD⟩ := exists_semilinear_tail_jets_of_value_scale
    A hA₂ R₀ R₁ hR₀ hR₁ hAR₀ hAR₁ F hF hF₀ hf hcr htrace₀ htrace₁
    (rate := 0) le_rfl hM hzero 1
  have hD' : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, ‖fderivWithin ℝ f S (s, t)‖ ≤ D := by
    filter_upwards [hD] with s hs t ht
    have h := hs t ht
    rw [norm_iteratedFDerivWithin_one f
      ((uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) (s, t) ⟨mem_univ _, ht⟩)] at h
    simpa using h
  obtain ⟨d, hd⟩ := eventually_atTop.1 hD'
  obtain ⟨m, hm⟩ := eventually_atTop.1 hbound
  let a := max r (max d m) + 1
  let L : ℝ≥0 := ⟨D, hD₀⟩
  have haR : r < a := by dsimp [a]; linarith [le_max_left r (max d m)]
  have haD : d ≤ a := by dsimp [a]; linarith [le_max_right r (max d m), le_max_left d m]
  have haM : m ≤ a := by dsimp [a]; linarith [le_max_right r (max d m), le_max_right d m]
  have hlocal : ∀ z ∈ Ici a ×ˢ T, Q ∈ 𝓝[S] z := by
    intro z hz
    have hset : Q = S ∩ Prod.fst ⁻¹' Ici r := by
      ext w
      exact ⟨fun hw ↦ ⟨⟨mem_univ _, hw.2⟩, hw.1⟩, fun hw ↦ ⟨hw.2, hw.1.2⟩⟩
    rw [hset]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (Ici_mem_nhds (haR.trans_le hz.1))))
  have hwin : ∀ᶠ s : ℝ in atTop,
      (∀ t ∈ T, ‖f (s, t)‖ ≤ M) ∧
      LipschitzOnWith L f (Icc s (s + 1) ×ˢ T) ∧
      IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (Icc s (s + 1) ×ˢ T) ∧
      (∫ z in Icc s (s + 1) ×ˢ T, ‖f z‖ ^ 2) ≤ E * Real.exp (-α * s) := by
    filter_upwards [eventually_ge_atTop a] with s hs
    let W := Icc s (s + 1) ×ˢ T
    have hWQ : W ⊆ Q := fun z hz ↦ ⟨haR.le.trans (hs.trans hz.1.1), hz.2⟩
    have hWS : W ⊆ S := fun z hz ↦ ⟨mem_univ _, hz.2⟩
    have hWa : W ⊆ Ici a ×ˢ T := fun z hz ↦ ⟨hs.trans hz.1.1, hz.2⟩
    have hWc : IsCompact W := isCompact_Icc.prod isCompact_Icc
    have hi : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) W := hI.mono_set hWQ
    refine ⟨hm s (haM.trans hs), ?_, hi, ?_⟩
    · apply Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (f' := fderivWithin ℝ f S) _ _ ((convex_Icc _ _).prod (convex_Icc _ _))
      · intro z hz
        have hF : HasFDerivWithinAt f (fderivWithin ℝ f Q z) S z :=
          (((hf z (hWQ hz)).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono_of_mem_nhdsWithin
            (hlocal z (hWa hz))
        have hEq := hF.fderivWithin
          ((uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) z (hWS hz))
        rw [hEq]
        exact hF.mono hWS
      · intro z hz
        have hb := hd z.1 (haD.trans (hWa hz).1) z.2 hz.2
        exact_mod_cast hb
    · have htail : Ici s ×ˢ T ⊆ Q := fun z hz ↦ ⟨haR.le.trans (hs.trans hz.1), hz.2⟩
      have hmono : (∫ z in W, ‖f z‖ ^ 2) ≤ ∫ z in Ici s ×ˢ T, ‖f z‖ ^ 2 :=
        setIntegral_mono_set (hI.mono_set htail)
          (ae_of_all _ fun z ↦ sq_nonneg ‖f z‖)
          (ae_of_all _ fun z hz ↦ ⟨hz.1.1, hz.2⟩)
      exact hmono.trans (hL2 s (haR.le.trans hs))
  obtain ⟨C, hC, hvalue⟩ := Floer.V4.stripWindow_eventually_norm_le_exp_of_integral_sq hE hwin
  exact exists_semilinear_tail_jets_of_value_scale A hA₂ R₀ R₁ hR₀ hR₁ hAR₀ hAR₁
    F hF hF₀ hf hcr htrace₀ htrace₁ (div_pos hα (by norm_num)).le hC.le hvalue

end JainFirst.Pairwise.TrineTail
