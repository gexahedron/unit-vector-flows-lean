module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Uniform bounds for strip Hamiltonians, seed fields and their Poisson brackets

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8g: on a compact target the curvature
of a perturbation datum is bounded by the `C¹` sizes of its Hamiltonians and their Poisson
brackets. This file gives the compactness bounds used for the selected block data, with the
parameters of the family (time `t ∈ [0,1]`, core coordinate `ζ` in the closed disc
`|ζ − i| ≤ 1/4`, direction `u`) ranging over compact sets:

* `exists_hamiltonian_bound`: `|H(t, x)| ≤ C`;
* `exists_seed_bounds`: `‖η(ζ, x)‖ ≤ C` and `‖∂_ζ η(ζ, x)‖ ≤ C`;
* `exists_poisson_neck_seed_bound`: `|{H(t, ·), η(ζ, ·)(u)}| ≤ P ‖u‖`;
* `exists_poisson_seed_seed_bound`: `|{η(ζ, ·)(u), η'(ζ', ·)(u')}| ≤ P ‖u‖ ‖u'‖`.

The Poisson bracket of a jointly smooth family is jointly continuous
(`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_poissonBracket_uncurry`), and the scaling in
`u` needs no differentiability (`poissonBracket_const_smul_right`).
-/

public noncomputable section

open Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {form : SmoothTwoForm I M}

/-- The compact parameter disc of the core bumps. -/
abbrev coreDisc : Set ℂ := closedBall Complex.I (1 / 4)

theorem exists_hamiltonian_bound {Hf : ℝ × M → ℝ} (hH : Continuous Hf) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |Hf (t, x)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set M))).exists_bound_of_continuousOn
    hH.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC (t, x) ⟨ht, mem_univ _⟩).trans (le_max_left _ _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] in
theorem hamiltonian_mdifferentiableAt {Hf : ℝ × M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ Hf) (t : ℝ) (x : M) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ Hf (t, y)) x :=
  ((hH.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)) x

variable {η η' : ℂ → M → ℂ →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] in
theorem seed_differentiableAt
    (hη : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ (fun q : ℂ × M ↦ η q.1 q.2))
    (x : M) (ζ : ℂ) : DifferentiableAt ℝ (fun ζ ↦ η ζ x) ζ := by
  have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ (fun ζ ↦ η ζ x) :=
    hη.comp (contMDiff_id.prodMk contMDiff_const)
  exact (h.mdifferentiable (by simp) ζ).differentiableAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] in
theorem seed_mdifferentiableAt
    (hη : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ (fun q : ℂ × M ↦ η q.1 q.2))
    (ζ u : ℂ) (x : M) : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ η ζ y u) x := by
  have h : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ η ζ y u) :=
    (hη.comp (contMDiff_const.prodMk contMDiff_id)).clm_apply contMDiff_const
  exact h.mdifferentiable (by simp) x

omit [FiniteDimensional ℝ E] in
theorem exists_seed_bounds
    (hη : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ (fun q : ℂ × M ↦ η q.1 q.2)) :
    ∃ C, 0 ≤ C ∧ ∀ ζ ∈ coreDisc, ∀ x, ‖η ζ x‖ ≤ C ∧ ‖fderiv ℝ (fun ζ ↦ η ζ x) ζ‖ ≤ C := by
  have hK : IsCompact ((univ : Set M) ×ˢ coreDisc) := isCompact_univ.prod (isCompact_closedBall _ _)
  -- the value
  have hv : Continuous (fun q : M × ℂ ↦ η q.2 q.1) :=
    (hη.comp (contMDiff_snd.prodMk contMDiff_fst)).continuous
  -- the derivative in the core coordinate
  have hd : Continuous (fun q : M × ℂ ↦ fderiv ℝ (fun ζ ↦ η ζ q.1) q.2) := by
    have hg : ContMDiff (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ (uncurry fun (x : M) (ζ : ℂ) ↦ η ζ x) :=
      hη.comp (contMDiff_snd.prodMk contMDiff_fst)
    have hd' : ContMDiff (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) 0
        (fun q : M × ℂ ↦ fderiv ℝ (fun ζ ↦ η ζ q.1) q.2) := fun q ↦ (hg q).fderiv_right (by simp)
    exact hd'.continuous
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    (f := fun q : M × ℂ ↦ fderiv ℝ (fun ζ ↦ η ζ q.1) q.2) (by exact hd.continuousOn)
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun ζ hζ x ↦ ⟨?_, ?_⟩⟩
  · have := hC₁ (x, ζ) ⟨mem_univ _, hζ⟩
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have := hC₂ (x, ζ) ⟨mem_univ _, hζ⟩
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- Scaling of the second argument of a Poisson bracket by a seed direction. -/
theorem poissonBracket_seed_scale (f : M → ℝ) (ζ u : ℂ) (x : M) :
    form.poissonBracket f (fun y ↦ η ζ y u) x =
      ‖u‖ * form.poissonBracket f (fun y ↦ η ζ y (‖u‖⁻¹ • u)) x := by
  by_cases hu : u = 0
  · subst hu
    simp only [map_zero, norm_zero, zero_mul]
    exact SmoothTwoForm.poissonBracket_const_right form f 0 x
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have he : (fun y ↦ η ζ y u) = ‖u‖ • fun y ↦ η ζ y (‖u‖⁻¹ • u) := by
      funext y
      rw [Pi.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [he, SmoothTwoForm.poissonBracket_const_smul_right, smul_eq_mul]

theorem norm_inv_smul_le_one (u : ℂ) : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem exists_poisson_neck_seed_bound (hω : form.IsNondegenerate) {Hf : ℝ × M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ Hf)
    (hη : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ (fun q : ℂ × M ↦ η q.1 q.2)) :
    ∃ P, 0 ≤ P ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ coreDisc, ∀ (u : ℂ) (x : M),
      |form.poissonBracket (fun y ↦ Hf (t, y)) (fun y ↦ η ζ y u) x| ≤ P * ‖u‖ := by
  let f : ℝ × ℂ × ℂ → M → ℝ := fun q y ↦ Hf (q.1, y)
  let g : ℝ × ℂ × ℂ → M → ℝ := fun q y ↦ η q.2.1 y q.2.2
  have hf : ContMDiff (𝓘(ℝ, ℝ × ℂ × ℂ).prod I) 𝓘(ℝ) ∞ (uncurry f) :=
    hH.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hg : ContMDiff (𝓘(ℝ, ℝ × ℂ × ℂ).prod I) 𝓘(ℝ) ∞ (uncurry g) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ × ℂ × ℂ).prod I) (𝓘(ℝ, ℂ).prod I) ∞
        (fun q : (ℝ × ℂ × ℂ) × M ↦ (q.1.2.1, q.2)) :=
      ((contDiff_fst.comp contDiff_snd).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℂ × ℂ).prod I) 𝓘(ℝ, ℂ) ∞
        (fun q : (ℝ × ℂ × ℂ) × M ↦ q.1.2.2) :=
      (contDiff_snd.comp contDiff_snd).contMDiff.comp contMDiff_fst
    exact (hη.comp h1).clm_apply h2
  have hc := (hω.contMDiff_poissonBracket_uncurry (n := 0) (by simp)
    (hf.of_le (by simp)) (hg.of_le (by simp))).continuous
  have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ coreDisc ×ˢ closedBall (0 : ℂ) 1) ×ˢ (univ : Set M)) :=
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod
      isCompact_univ
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max P 0, le_max_right _ _, fun t ht ζ hζ u x ↦ ?_⟩
  rw [poissonBracket_seed_scale, abs_mul, abs_norm, mul_comm]
  gcongr
  have hm : ((t, ζ, ‖u‖⁻¹ • u), x) ∈ (Icc (0 : ℝ) 1 ×ˢ coreDisc ×ˢ closedBall (0 : ℂ) 1) ×ˢ
      (univ : Set M) :=
    ⟨⟨ht, hζ, mem_closedBall_zero_iff.mpr (norm_inv_smul_le_one u)⟩, mem_univ _⟩
  have := hP _ hm
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem exists_poisson_seed_seed_bound (hω : form.IsNondegenerate)
    (hη : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ (fun q : ℂ × M ↦ η q.1 q.2))
    (hη' : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ (fun q : ℂ × M ↦ η' q.1 q.2)) :
    ∃ P, 0 ≤ P ∧ ∀ ζ ∈ coreDisc, ∀ ζ' ∈ coreDisc, ∀ (u u' : ℂ) (x : M),
      |form.poissonBracket (fun y ↦ η ζ y u) (fun y ↦ η' ζ' y u') x| ≤ P * ‖u‖ * ‖u'‖ := by
  let f : (ℂ × ℂ) × (ℂ × ℂ) → M → ℝ := fun q y ↦ η q.1.1 y q.1.2
  let g : (ℂ × ℂ) × (ℂ × ℂ) → M → ℝ := fun q y ↦ η' q.2.1 y q.2.2
  have hf : ContMDiff (𝓘(ℝ, (ℂ × ℂ) × (ℂ × ℂ)).prod I) 𝓘(ℝ) ∞ (uncurry f) := by
    have h1 : ContMDiff (𝓘(ℝ, (ℂ × ℂ) × (ℂ × ℂ)).prod I) (𝓘(ℝ, ℂ).prod I) ∞
        (fun q : ((ℂ × ℂ) × (ℂ × ℂ)) × M ↦ (q.1.1.1, q.2)) :=
      ((contDiff_fst.comp contDiff_fst).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, (ℂ × ℂ) × (ℂ × ℂ)).prod I) 𝓘(ℝ, ℂ) ∞
        (fun q : ((ℂ × ℂ) × (ℂ × ℂ)) × M ↦ q.1.1.2) :=
      (contDiff_snd.comp contDiff_fst).contMDiff.comp contMDiff_fst
    exact (hη.comp h1).clm_apply h2
  have hg : ContMDiff (𝓘(ℝ, (ℂ × ℂ) × (ℂ × ℂ)).prod I) 𝓘(ℝ) ∞ (uncurry g) := by
    have h1 : ContMDiff (𝓘(ℝ, (ℂ × ℂ) × (ℂ × ℂ)).prod I) (𝓘(ℝ, ℂ).prod I) ∞
        (fun q : ((ℂ × ℂ) × (ℂ × ℂ)) × M ↦ (q.1.2.1, q.2)) :=
      ((contDiff_fst.comp contDiff_snd).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, (ℂ × ℂ) × (ℂ × ℂ)).prod I) 𝓘(ℝ, ℂ) ∞
        (fun q : ((ℂ × ℂ) × (ℂ × ℂ)) × M ↦ q.1.2.2) :=
      (contDiff_snd.comp contDiff_snd).contMDiff.comp contMDiff_fst
    exact (hη'.comp h1).clm_apply h2
  have hc := (hω.contMDiff_poissonBracket_uncurry (n := 0) (by simp)
    (hf.of_le (by simp)) (hg.of_le (by simp))).continuous
  have hK : IsCompact (((coreDisc ×ˢ closedBall (0 : ℂ) 1) ×ˢ (coreDisc ×ˢ closedBall (0 : ℂ) 1)) ×ˢ
      (univ : Set M)) :=
    ((((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod isCompact_univ
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max P 0, le_max_right _ _, fun ζ hζ ζ' hζ' u u' x ↦ ?_⟩
  have e1 := poissonBracket_seed_scale (form := form) (η := η') (fun y ↦ η ζ y u) ζ' u' x
  have e2 := poissonBracket_seed_scale (form := form) (η := η)
    (fun y ↦ η' ζ' y (‖u'‖⁻¹ • u')) ζ u x
  have s1 := SmoothTwoForm.neg_poissonBracket form (fun y ↦ η ζ y u)
    (fun y ↦ η' ζ' y (‖u'‖⁻¹ • u')) x
  have s2 := SmoothTwoForm.neg_poissonBracket form (fun y ↦ η' ζ' y (‖u'‖⁻¹ • u'))
    (fun y ↦ η ζ y (‖u‖⁻¹ • u)) x
  rw [e1, ← s1, e2, ← s2]
  simp only [abs_mul, abs_neg, abs_norm]
  have hm : (((ζ, ‖u‖⁻¹ • u), (ζ', ‖u'‖⁻¹ • u')), x) ∈
      ((coreDisc ×ˢ closedBall (0 : ℂ) 1) ×ˢ (coreDisc ×ˢ closedBall (0 : ℂ) 1)) ×ˢ (univ : Set M) :=
    ⟨⟨⟨hζ, mem_closedBall_zero_iff.mpr (norm_inv_smul_le_one u)⟩,
      ⟨hζ', mem_closedBall_zero_iff.mpr (norm_inv_smul_le_one u')⟩⟩, mem_univ _⟩
  have := hP _ hm
  rw [Real.norm_eq_abs] at this
  have hb : |form.poissonBracket (fun y ↦ η ζ y (‖u‖⁻¹ • u)) (fun y ↦ η' ζ' y (‖u'‖⁻¹ • u')) x|
      ≤ max P 0 := this.trans (le_max_left _ _)
  calc ‖u'‖ * (‖u‖ * |form.poissonBracket (fun y ↦ η ζ y (‖u‖⁻¹ • u))
        (fun y ↦ η' ζ' y (‖u'‖⁻¹ • u')) x|) ≤ ‖u'‖ * (‖u‖ * max P 0) := by gcongr
    _ = max P 0 * ‖u‖ * ‖u'‖ := by ring

end JainFirst.Unconditional.Extraction.EnergyArea
