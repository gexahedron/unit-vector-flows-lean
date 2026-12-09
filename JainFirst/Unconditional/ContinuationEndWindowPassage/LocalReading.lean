module

public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy
import all JainFirst.StripBubble2Native
import all JainFirst.Floer.Strip

/-! The two signed readings of an endpoint strip equation on a relative ball.
There are no asymptotic chord or global endpoint equation assumptions on the map. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {form : SmoothTwoForm I M}

theorem strip_density_eq_intrinsic (D : Floer.StripData form)
    (m : C(Floer.ChordInterval × Floer.ChordInterval, M)) (z : ℝ × ℝ) :
    Floer.stripDensity D m z = form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w x ↦ D.hamiltonian (w.2, x)) (Floer.stripMap m) z := by
  rw [SmoothTwoForm.floerEnergyDensity_def,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag]
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq, Floer.stripDensity, Floer.stripTimeDerivative]

/-- Apply the endpoint half-chart estimate to a smooth translated continuation
map, using only the ordinary equation, brane trace, and energy on this window. -/
theorem local_strip_reading {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    {D : Floer.StripData form} (m : C(Floer.ChordInterval × Floer.ChordInterval, M))
    (hSmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (Floer.stripMap m) Floer.closedStrip) {c : ℝ × ℝ} {ε : ℝ} (hcε : (ε = 1 ∧ c.2 = 0) ∨ (ε = -1 ∧ c.2 = 1))
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Kt' : ℝ × ℝ → M → ℝ} (hJ' : ∀ q, J' q = D.domainStructure (c + ε • q))
    (hKt' : Kt' = fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x))
    {L K : Set M} 
    {Dset : Set (ℝ × ℝ)} (hDset : closedBall (0 : ℝ × ℝ) (3 / 4) ∩ upperHalf ⊆ Dset)
    {δ C : ℝ}
    (hSE : ∀ ⦃w : ℝ × ℝ → M⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 < r → z₀ ∈ upperHalf →
      ball z₀ r ∩ upperHalf ⊆ Dset →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 w (ball z₀ r ∩ upperHalf) →
      (∀ y ∈ ball z₀ r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' y (w y)) (form.perturbedMFDeriv (fun _ _ ↦ 0) Kt' w y).toLinearMap) →
      (∀ y ∈ ball z₀ r, y.2 = 0 → w y ∈ L) →
      MapsTo w (ball z₀ r ∩ upperHalf) K →
      IntegrableOn (form.floerEnergyDensity (fun _ _ ↦ 0) Kt' w) (ball z₀ r ∩ upperHalf) →
      r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, form.floerEnergyDensity (fun _ _ ↦ 0) Kt' w y < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ w) upperHalf z₀‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf,
            form.floerEnergyDensity (fun _ _ ↦ 0) Kt' w y))
    {z' : ℝ × ℝ} (hz'1 : z'.1 = 0) (hz'0 : 0 ≤ z'.2) (hz'2 : z'.2 ≤ 1 / 2) {r : ℝ} (hr : 0 < r)
    (hr4 : r ≤ 1 / 4)
    (hL : ∀ q ∈ ball z' r, q.2 = 0 → Floer.stripMap m (c + ε • q) ∈ L)
    (hEq : ∀ z ∈ ball (c + ε • z') r ∩ Floer.openStrip,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (D.domainStructure z (Floer.stripMap m z))
        (form.perturbedMFDeriv (fun _ _ ↦ 0)
          (fun w x ↦ D.hamiltonian (w.2, x)) (Floer.stripMap m) z).toLinearMap)
    (hK : MapsTo (Floer.stripMap m) (ball (c + ε • z') r ∩ Floer.closedStrip) K)
    (hintS : IntegrableOn (Floer.stripDensity D m) (ball (c + ε • z') r ∩ Floer.closedStrip))
    (hE : r ^ 2 + ∫ y in ball (c + ε • z') r ∩ Floer.closedStrip, Floer.stripDensity D m y < δ) :
    r ^ 2 * ‖fderivWithin ℝ (ι ∘ Floer.stripMap m) Floer.closedStrip (c + ε • z')‖ ^ 2 ≤
        C * (r ^ 2 + ∫ y in ball (c + ε • z') r ∩ Floer.closedStrip,
          Floer.stripDensity D m y) := by
  subst hKt'
  set A : ℝ × ℝ → ℝ × ℝ := fun q ↦ c + ε • q with hA_def
  have hε1 : |ε| = 1 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hε0 : ε ≠ 0 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hε2 : ε ^ 2 = 1 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hεpm : ε = 1 ∨ ε = -1 := by rcases hcε with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hpre : A ⁻¹' Floer.closedStrip = Floer.closedStrip := preimage_affine_closedStrip hcε
  have hS : A ⁻¹' (ball (c + ε • z') r ∩ Floer.closedStrip) = ball z' r ∩ upperHalf := by
    rw [preimage_inter, preimage_affine_ball c hε1, hpre, ball_inter_closedStrip hz'2 hr4]
  set w : ℝ × ℝ → M := fun q ↦ Floer.stripMap m (c + ε • q) with hw_def
  -- The window.
  have hwin : ball z' r ∩ upperHalf ⊆ Dset := by
    intro q hq
    refine hDset ⟨?_, hq.2⟩
    have hd := mem_ball.1 hq.1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := (le_max_left _ _).trans_lt hd
    have h2 := (le_max_right _ _).trans_lt hd
    rw [hz'1, sub_zero] at h1
    refine max_le (by linarith) (abs_le.2 ⟨by linarith [mem_upperHalf.1 hq.2], ?_⟩)
    linarith [(abs_lt.1 h2).2]
  have hlt1 : ∀ q ∈ ball z' r, q.2 < 1 := by
    intro q hq
    have hd := mem_ball.1 hq
    rw [Prod.dist_eq, Real.dist_eq] at hd
    have h2 := (le_max_right _ _).trans_lt hd
    linarith [(abs_lt.1 h2).2]
  -- Regularity of the reading.
  have hAc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) A := by
    refine ContDiff.contMDiff ?_
    show ContDiff ℝ _ (fun q : ℝ × ℝ ↦ c + ε • q)
    fun_prop
  have hmaps : MapsTo A (ball z' r ∩ upperHalf) Floer.closedStrip := by
    intro q hq
    have : q ∈ A ⁻¹' (ball (c + ε • z') r ∩ Floer.closedStrip) := hS ▸ hq
    exact this.2
  have hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 w (ball z' r ∩ upperHalf) :=
    (hSmooth.of_le (by simp)).comp (hAc.of_le (by simp)).contMDiffOn hmaps
  -- The equation.
  have heq : ∀ q ∈ ball z' r, 0 < q.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J' q (w q)) (form.perturbedMFDeriv (fun _ _ ↦ 0)
        (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x)) w q).toLinearMap := by
    intro q hq hq2
    rw [hJ' q]
    have hqA : A q ∈ ball (c + ε • z') r := by
      change q ∈ A ⁻¹' ball (c + ε • z') r
      rwa [preimage_affine_ball c hε1]
    simpa only [mul_zero] using
      (form.isComplexLinearMap_perturbedMFDeriv_rescale_iff
        (Ks := fun _ _ ↦ 0) (Kt := fun z x ↦ D.hamiltonian (z.2, x)) hε0).2
        (hEq (A q) ⟨hqA, affine_mem_openStrip hcε hq2 (hlt1 q hq)⟩)
  -- Densities and energies.
  have hdens : ∀ q, form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x)) w q =
      Floer.stripDensity D m (A q) := by
    intro q
    simpa only [mul_zero, ← strip_density_eq_intrinsic D m, hε2, one_mul] using
      form.floerEnergyDensity_rescale (Ks := fun _ _ ↦ 0)
        (Kt := fun z x ↦ D.hamiltonian (z.2, x)) (u := Floer.stripMap m) (c := c) (ε := ε)
        (w := q)
  have hmp := measurePreserving_affine c hεpm
  have hme := measurableEmbedding_affine c hε0
  have hfun : form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x)) w =
      Floer.stripDensity D m ∘ A := funext hdens
  have hint : IntegrableOn (form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x)) w) (ball z' r ∩ upperHalf) := by
    rw [hfun, ← hS]
    exact (hmp.integrableOn_comp_preimage hme).2 hintS
  have hEeq : ∫ q in ball z' r ∩ upperHalf, form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x)) w q =
      ∫ y in ball (c + ε • z') r ∩ Floer.closedStrip, Floer.stripDensity D m y := by
    rw [hfun, ← hS]
    exact hmp.setIntegral_preimage_emb hme _ _
  have hwK : MapsTo w (ball z' r ∩ upperHalf) K := fun q hq ↦
    hK (show q ∈ A ⁻¹' (ball (c + ε • z') r ∩ Floer.closedStrip) from hS ▸ hq)
  have h1 := hSE hr (mem_upperHalf.2 hz'0) hwin hw heq hL hwK hint (by rw [hEeq]; exact hE)
  rw [hEeq] at h1
  -- Back to the strip.
  have hT : {q : ℝ × ℝ | q.2 < 1} ∈ 𝓝 z' :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds (show z'.2 < 1 by linarith)
  have hsets : upperHalf ∩ {q : ℝ × ℝ | q.2 < 1} = A ⁻¹' Floer.closedStrip ∩ {q | q.2 < 1} := by
    rw [hpre]
    ext q
    simp only [mem_inter_iff, mem_upperHalf, mem_ofPred_eq, Floer.closedStrip, mem_Icc]
    constructor
    · exact fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩
    · exact fun h ↦ ⟨h.1.1, h.2⟩
  have hz'S : z' ∈ Floer.closedStrip := by
    refine ⟨hz'0, by linarith⟩
  have huniq : UniqueDiffWithinAt ℝ (A ⁻¹' Floer.closedStrip) z' := by
    rw [hpre]; exact uniqueDiffOn_closedStrip z' hz'S
  have hzS : c + ε • z' ∈ Floer.closedStrip := hmaps ⟨mem_ball_self hr, mem_upperHalf.2 hz'0⟩
  have hdiff : DifferentiableWithinAt ℝ (ι ∘ Floer.stripMap m) Floer.closedStrip
      (c + ε • z') :=
    ((contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (hSmooth.of_le (by simp)))).differentiableOn
      one_ne_zero) _ hzS
  have hfd : fderivWithin ℝ (ι ∘ w) upperHalf z' =
      ε • fderivWithin ℝ (ι ∘ Floer.stripMap m) Floer.closedStrip (c + ε • z') := by
    rw [fderivWithin_congr_set_nhds hT hsets]
    exact fderivWithin_comp_affine (g := ι ∘ Floer.stripMap m) hdiff huniq
  rwa [hfd, norm_smul, Real.norm_eq_abs, hε1, one_mul] at h1

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.strip_density_eq_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.strip_density_eq_intrinsic

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.local_strip_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.local_strip_reading
