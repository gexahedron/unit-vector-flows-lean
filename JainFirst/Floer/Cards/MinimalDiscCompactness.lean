module

public import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
public import JainFirst.Floer.Cards.MinimalDiscCompactnessEnergy
import JainFirst.StableDiscThreshold
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

/-!
# Compactness at the first positive disc area

The stable-component area identity, the lower bound for nonconstant discs, and the strict
sphere bound select a disc of full area at any positive threshold. Uniform convergence
across its nodes preserves the relative class without a class-sum input.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {j : N → M} {form : SmoothTwoForm I M} {hform : form.IsNondegenerate}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem discArea_smul {L : Set M} (c : ℝ) (u : Disc I L) :
    u.area (c • form) = c * u.area form := by
  simp only [Disc.area, boundaryAreaDensity, SmoothForm.eval₂_smul, smul_eq_mul,
    integral_const_mul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem sphereArea_eq_zero_of_constant {J₀ : SmoothAlmostComplexStructure I M}
    (u : HolomorphicSphere J₀) (h : ∀ x y, u.val x = u.val y) : u.area form = 0 := by
  have hconst : (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) = fun _ ↦ u.val OnePoint.infty :=
    funext fun w ↦ h _ _
  unfold HolomorphicSphere.area
  rw [hconst]
  calc
    _ = ∫ _ : ℂ, (0 : ℝ) := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [boundaryAreaDensity, mfderivWithin_const]
      exact SmoothBundleForm.eval₂_zero_left form (u.val OnePoint.infty) 0
    _ = 0 := by simp

/-- A sequence with stable component data at the first positive disc area has a full-area
disc component. Local uniform convergence and vanishing image oscillation at that component's
nodes give uniform convergence on the closed disc. The relative class is eventually the class
of that component. -/
theorem exists_minimalDisc_limit_of_stable_data
    (hj : Manifold.IsSmoothEmbedding I' I ∞ j) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : form.Tames J₀) {A : ℝ} (hA : 0 < A)
    (hdisc : ∀ v : HolomorphicDisc I (range j) J₀, v.val.Nonconstant → A ≤ v.val.area form)
    (hsphere : ∀ v : HolomorphicSphere J₀, (∃ x y, v.val x ≠ v.val y) → A < v.area form)
    {ι κ : Type} [Fintype ι] [Fintype κ] {u : ℕ → Disc I (range j)}
    (d : ι → HolomorphicDisc I (range j) J₀) (s : κ → HolomorphicSphere J₀)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (ρ : ι → ℕ → DiscAutomorphism) (Z : ι → Finset ℂ)
    (hZ : ∀ i, ↑(Z i) ⊆ closedDisc) (hu : ∀ m, (u m).area form = A)
    (harea : (∑ i, (d i).val.area form) + ∑ k, (s k).area form = A)
    (hconv : ∀ i, TendstoLocallyUniformlyOn (fun m ↦ u (σ m) ∘ (ρ i m).toFun)
      (d i).val atTop (closedDisc \ ↑(Z i)))
    (hosc : ∀ i, (d i).val.area form = A → ∀ z ∈ Z i, ∀ ε > 0, ∃ r > 0, ∀ᶠ m in atTop,
      ∀ x ∈ closedDisc ∩ ball z r, ∀ y ∈ closedDisc ∩ ball z r,
        dist (u (σ m) ((ρ i m).toFun x)) (u (σ m) ((ρ i m).toFun y)) < ε) :
    ∃ i, (d i).val.area form = A ∧
      TendstoUniformlyOn (fun m ↦ u (σ m) ∘ (ρ i m).toFun) (d i).val atTop closedDisc ∧
      ∀ᶠ m in atTop, (u (σ m)).relClass = (d i).val.relClass := by
  classical
  have hS (k : κ) : 0 ≤ (s k).area form := by
    by_cases h : ∃ x y, (s k).val x ≠ (s k).val y
    · exact (hA.trans (hsphere _ h)).le
    · push Not at h
      rw [sphereArea_eq_zero_of_constant (s k) h]
  have hSphereZero (k : κ) : (s k).area form = 0 := by
    by_cases h : ∃ x y, (s k).val x ≠ (s k).val y
    · have hle := Finset.single_le_sum (f := fun k ↦ (s k).area form)
        (fun l _ ↦ hS l) (Finset.mem_univ k)
      have hD : 0 ≤ ∑ i, (d i).val.area form :=
        Finset.sum_nonneg (fun i _ ↦ (d i).area_nonneg hJ₀)
      linarith [hsphere (s k) h]
    · push Not at h
      exact sphereArea_eq_zero_of_constant (s k) h
  have hsum : ∑ i, (d i).val.area form = A := by simpa only [hSphereZero, Finset.sum_const_zero,
    add_zero] using harea
  let c := 2 * Real.pi / A
  have hc : 0 < c := div_pos (by positivity) hA
  have hcA : c * A = 2 * Real.pi := div_mul_cancel₀ _ hA.ne'
  have hu' (m : ℕ) : (u m).area (c • form) = 2 * Real.pi := by
    rw [discArea_smul, hu, hcA]
  have hd (i : ι) (hi : ¬ ∃ x, EqOn (d i).val (fun _ ↦ x) closedDisc) :
      2 * Real.pi ≤ (d i).val.area (c • form) := by
    have hnc : (d i).val.Nonconstant := by
      by_contra h
      simp only [Disc.Nonconstant, not_exists, not_not] at h
      exact hi ⟨(d i).val 0, fun z hz ↦ h ⟨z, hz⟩ ⟨0, mem_closedBall_self zero_le_one⟩⟩
    rw [discArea_smul, ← hcA]
    exact mul_le_mul_of_nonneg_left (hdisc _ hnc) hc.le
  have hE (m : ℕ) : (u (σ m)).area (c • form) =
      (∑ i, (d i).val.area (c • form)) + ∑ _ : κ, (0 : ℝ) := by
    rw [hu', Finset.sum_const_zero, add_zero]
    simp_rw [discArea_smul]
    rw [← Finset.mul_sum, hsum, hcA]
  have hh (i : ι) : (d i).val.area (c • form) = 2 * Real.pi ↔ (d i).val.area form = A := by
    rw [discArea_smul, ← hcA, mul_right_inj' hc.ne']
  obtain ⟨i, -, -, hi, -, -, -, -, hlim, -⟩ :=
    exists_single_disc_limit_at_two_pi_of_stable_data (c • form) J₀
      (L := range j) (u := fun m ↦ (u m : ℂ → M)) (d := fun i ↦ ((d i).val : ℂ → M))
      hσ (B := ℤ) (fun _ ↦ 0) (fun _ : κ ↦ 0) (fun _ ↦ 0) (fun i m ↦ (ρ i m).toFun) Z
      (fun i m ↦
        let f := ρ i m
        ⟨⟨f.mapsTo_closed, f.inverse.1.injOn,
            fun z hz ↦ ⟨f.invFun z, f.mapsTo_closed_inv hz, f.inverse.2 hz⟩⟩,
          f.continuous, f.boundary, f.holomorphic⟩)
      hZ hu' (fun i ↦ ⟨(d i).val.smooth.of_le (by norm_num), (d i).val.boundary,
        (d i).cr_on_closedDisc⟩)
      (fun i ↦ by
        change 0 ≤ (d i).val.area (c • form)
        rw [discArea_smul]
        exact mul_nonneg hc.le ((d i).area_nonneg hJ₀))
      (fun _ ↦ le_rfl) hd (fun _ h ↦ (lt_irrefl _ h).elim) (Eventually.of_forall hE)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (Eventually.of_forall fun _ ↦ by simp)
      hconv (fun i h ↦ hosc i ((hh i).1 h))
  exact ⟨i, (hh i).1 hi, hlim, Disc.eventually_relClass_eq_of_uniform_reparametrizations hj hlim⟩

/-- Stable extraction and smooth convergence of uniformly converging reparametrizations
suffice for the frozen minimal-disc compactness statement. The extraction premise only needs
area conservation, local uniform convergence, and small oscillation on the full-area disc. -/
theorem MinimalDiscCompactness_of_stable_data (hL : hform.IsLagrangianEmbedding I' j)
    (hextract : ∀ (J : ℕ → SmoothAlmostComplexStructure I M)
      (J₀ : SmoothAlmostComplexStructure I M) (A : ℝ),
      (∀ m, form.Compatible (J m)) → form.Compatible J₀ → StructuresConverge J J₀ → 0 < A →
      (∀ v : HolomorphicDisc I (range j) J₀, v.val.Nonconstant → A ≤ v.val.area form) →
      (∀ v : HolomorphicSphere J₀, (∃ x y, v.val x ≠ v.val y) → A < v.area form) →
      ∀ u : (m : ℕ) → HolomorphicDisc I (range j) (J m), (∀ m, (u m).val.area form = A) →
      ∃ (n k : ℕ) (σ : ℕ → ℕ) (d : Fin n → HolomorphicDisc I (range j) J₀)
        (s : Fin k → HolomorphicSphere J₀) (ρ : Fin n → ℕ → DiscAutomorphism)
        (Z : Fin n → Finset ℂ),
        StrictMono σ ∧ (∀ i, ↑(Z i) ⊆ closedDisc) ∧
        ((∑ i, (d i).val.area form) + ∑ l, (s l).area form = A) ∧
        (∀ i, TendstoLocallyUniformlyOn (fun m ↦ (u (σ m)).val ∘ (ρ i m).toFun)
          (d i).val atTop (closedDisc \ ↑(Z i))) ∧
        (∀ i, (d i).val.area form = A → ∀ z ∈ Z i, ∀ ε > 0, ∃ r > 0, ∀ᶠ m in atTop,
          ∀ x ∈ closedDisc ∩ ball z r, ∀ y ∈ closedDisc ∩ ball z r,
            dist ((u (σ m)).val ((ρ i m).toFun x)) ((u (σ m)).val ((ρ i m).toFun y)) < ε))
    (hsmooth : ∀ (J : ℕ → SmoothAlmostComplexStructure I M)
      (J₀ : SmoothAlmostComplexStructure I M),
      (∀ m, form.Compatible (J m)) → form.Compatible J₀ → StructuresConverge J J₀ →
      ∀ (u : (m : ℕ) → HolomorphicDisc I (range j) (J m))
        (v : HolomorphicDisc I (range j) J₀) (f : ℕ → DiscAutomorphism),
        TendstoUniformlyOn (fun m ↦ (u m).val ∘ (f m).toFun) v.val atTop closedDisc →
        ∀ (x : M) (S : Set ℂ), IsCompact S → S ⊆ closedDisc ∩ v.val ⁻¹' (extChartAt I x).source →
          ∀ k : ℕ, TendstoUniformlyOn
            (fun m ↦ iteratedFDerivWithin ℝ k
              (extChartAt I x ∘ (u m).val ∘ (f m).toFun) closedDisc)
            (iteratedFDerivWithin ℝ k (extChartAt I x ∘ v.val) closedDisc) atTop S) :
    MinimalDiscCompactness hL := by
  intro J J₀ A hJ hJ₀ hJlim hA hdisc hsphere u hu
  obtain ⟨n, k, σ, d, s, ρ, Z, hσ, hZ, harea, hconv, hosc⟩ :=
    hextract J J₀ A hJ hJ₀ hJlim hA hdisc hsphere u hu
  obtain ⟨i, hi, hlim, hclass⟩ := exists_minimalDisc_limit_of_stable_data
    hL.isSmoothEmbedding hJ₀.tames hA hdisc hsphere d s hσ ρ Z hZ hu harea hconv hosc
  have hJlim' : StructuresConverge (J ∘ σ) J₀ := by
    intro x S hS hS' l U hU
    exact hσ.tendsto_atTop.eventually (hJlim x S hS hS' l U hU)
  have hder := hsmooth (J ∘ σ) J₀ (fun m ↦ hJ (σ m)) hJ₀ hJlim'
    (fun m ↦ u (σ m)) (d i) (ρ i) hlim
  exact ⟨σ, d i, hσ, hi, ⟨ρ i, hlim, hder⟩, hclass⟩

end JainFirst.Floer
