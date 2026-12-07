module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.ConfinedGradient
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy
public import JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.Strip
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Actual density and the two signed readings of the nonautonomous
continuation equation on compact source windows. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {form : SmoothTwoForm I M}

theorem continuation_density_eq_intrinsic (D : Floer.ContinuationData form)
    (m : C(Floer.ChordInterval × Floer.ChordInterval, M)) (z : ℝ × ℝ) :
    Floer.continuationDensity D m z = form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w x ↦ D.hamiltonian (w, x)) (Floer.stripMap m) z := by
  rw [SmoothTwoForm.floerEnergyDensity_def,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag]
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq, Floer.continuationDensity, Floer.continuationTimeDerivative]

/-- The actual native s-dependent equation in intrinsic Hamiltonian form. -/
theorem continuation_intrinsic_equation {D : Floer.ContinuationData form}
    {lower upper : Floer.ChordInterval → Set M} {input output : C(Floer.ChordInterval, M)}
    (u : Floer.ContinuationStrip D lower upper input output) {z : ℝ × ℝ}
    (hz : z ∈ Floer.openStrip) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (D.complexStructure.freezeSmooth z |>.almostComplexStructureAt (Floer.stripMap u.map z))
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w, x))
        (Floer.stripMap u.map) z).toLinearMap := by
  rw [isComplexLinearMap_stdComplexLine_iff]
  simpa only [ContinuousLinearMap.coe_coe, SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag, SmoothTwoForm.perturbedMFDeriv_apply,
    Pi.zero_apply, zero_smul, one_smul, SmoothTwoForm.hamiltonianVectorField_const, sub_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism, Floer.continuationTimeDerivative]
    using u.timeDerivative_eq_complexStructure hz

/-- Read one edge of an actual selected continuation strip in a fixed
affine source chart. The whole s-dependent Hamiltonian, its density and
the two-sided source geometry are kept unchanged. -/
theorem continuation_strip_reading {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    {D : Floer.ContinuationData form}
    {lower upper : Floer.ChordInterval → Set M} {input output : C(Floer.ChordInterval, M)}
    (u : Floer.ContinuationStrip D lower upper input output) {c : ℝ × ℝ} {ε : ℝ} (hcε : (ε = 1 ∧ c.2 = 0) ∨ (ε = -1 ∧ c.2 = 1))
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Kt' : ℝ × ℝ → M → ℝ} (hJ' : ∀ q, J' q = (D.complexStructure.freezeSmooth (c + ε • q)).almostComplexStructureAt)
    (hKt' : Kt' = fun q x ↦ ε * D.hamiltonian (c + ε • q, x))
    {L K : Set M} 
    {Dset : Set (ℝ × ℝ)}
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
    {z' : ℝ × ℝ} (hz'0 : 0 ≤ z'.2) (hz'2 : z'.2 ≤ 1 / 2) {r : ℝ} (hr : 0 < r)
    (hr4 : r ≤ 1 / 4)
    (hwin : ball z' r ∩ upperHalf ⊆ Dset)
    (hL : ∀ q ∈ ball z' r, q.2 = 0 → Floer.stripMap u.map (c + ε • q) ∈ L)
    (hK : MapsTo (Floer.stripMap u.map) (ball (c + ε • z') r ∩ Floer.closedStrip) K)
    (hE : r ^ 2 + ∫ y in ball (c + ε • z') r ∩ Floer.closedStrip, Floer.continuationDensity D u.map y < δ) :
    r ^ 2 * ‖fderivWithin ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip (c + ε • z')‖ ^ 2 ≤
        C * (r ^ 2 + ∫ y in ball (c + ε • z') r ∩ Floer.closedStrip,
          Floer.continuationDensity D u.map y) := by
  subst hKt'
  set A : ℝ × ℝ → ℝ × ℝ := fun q ↦ c + ε • q with hA_def
  have hε1 : |ε| = 1 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hε0 : ε ≠ 0 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hε2 : ε ^ 2 = 1 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hεpm : ε = 1 ∨ ε = -1 := by rcases hcε with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hpre : A ⁻¹' Floer.closedStrip = Floer.closedStrip := preimage_affine_closedStrip hcε
  have hS : A ⁻¹' (ball (c + ε • z') r ∩ Floer.closedStrip) = ball z' r ∩ upperHalf := by
    rw [preimage_inter, preimage_affine_ball c hε1, hpre, ball_inter_closedStrip hz'2 hr4]
  set w : ℝ × ℝ → M := fun q ↦ Floer.stripMap u.map (c + ε • q) with hw_def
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
    (u.smooth.of_le (by simp)).comp (hAc.of_le (by simp)).contMDiffOn hmaps
  -- The equation.
  have heq : ∀ q ∈ ball z' r, 0 < q.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J' q (w q)) (form.perturbedMFDeriv (fun _ _ ↦ 0)
        (fun q x ↦ ε * D.hamiltonian (c + ε • q, x)) w q).toLinearMap := by
    intro q hq hq2
    rw [hJ' q]
    simpa only [mul_zero] using
      (form.isComplexLinearMap_perturbedMFDeriv_rescale_iff
        (Ks := fun _ _ ↦ 0) (Kt := fun z x ↦ D.hamiltonian (z, x)) hε0).2
        (continuation_intrinsic_equation u (affine_mem_openStrip hcε hq2 (hlt1 q hq)))
  -- Densities and energies.
  have hdens : ∀ q, form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian (c + ε • q, x)) w q =
      Floer.continuationDensity D u.map (A q) := by
    intro q
    simpa only [mul_zero, ← continuation_density_eq_intrinsic D u.map, hε2, one_mul] using
      form.floerEnergyDensity_rescale (Ks := fun _ _ ↦ 0)
        (Kt := fun z x ↦ D.hamiltonian (z, x)) (u := Floer.stripMap u.map) (c := c) (ε := ε)
        (w := q)
  have hmp := measurePreserving_affine c hεpm
  have hme := measurableEmbedding_affine c hε0
  have hintS : IntegrableOn (Floer.continuationDensity D u.map) (ball (c + ε • z') r ∩ Floer.closedStrip) :=
    u.finiteEnergy.mono_set_ae (closedStrip_ae_le_openStrip inter_subset_right)
  have hfun : form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian (c + ε • q, x)) w =
      Floer.continuationDensity D u.map ∘ A := funext hdens
  have hint : IntegrableOn (form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian (c + ε • q, x)) w) (ball z' r ∩ upperHalf) := by
    rw [hfun, ← hS]
    exact (hmp.integrableOn_comp_preimage hme).2 hintS
  have hEeq : ∫ q in ball z' r ∩ upperHalf, form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian (c + ε • q, x)) w q =
      ∫ y in ball (c + ε • z') r ∩ Floer.closedStrip, Floer.continuationDensity D u.map y := by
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
  have hdiff : DifferentiableWithinAt ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip
      (c + ε • z') :=
    ((contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (u.smooth.of_le (by simp)))).differentiableOn
      one_ne_zero) _ hzS
  have hfd : fderivWithin ℝ (ι ∘ w) upperHalf z' =
      ε • fderivWithin ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip (c + ε • z') := by
    rw [fderivWithin_congr_set_nhds hT hsets]
    exact fderivWithin_comp_affine (g := ι ∘ Floer.stripMap u.map) hdiff huniq
  rwa [hfd, norm_smul, Real.norm_eq_abs, hε1, one_mul] at h1

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.continuation_density_eq_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.continuation_density_eq_intrinsic

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.continuation_intrinsic_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.continuation_intrinsic_equation

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.continuation_strip_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.continuation_strip_reading
