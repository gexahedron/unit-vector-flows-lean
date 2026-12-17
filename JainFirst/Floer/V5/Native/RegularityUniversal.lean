module

public import JainFirst.StripLpCokernel
public import JainFirst.StripUniversalRegularity
public import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.AlongMap

/-!
# Universal surjectivity from interior Hamiltonian variations

This is the completed-operator step of the interior-K argument. The state realization
contains the actual compactly supported CR tests. The supported Hamiltonian parameter
directions approximate their actual negative Hamiltonian vector fields in the target.
Lp duality, adjoint regularity, Hamiltonian detection and adjoint unique continuation
then imply universal surjectivity. No injectivity, simplicity or nonconstancy premise
is imposed on the map. A nonempty free interior region suffices, so collars and ends
may stay fixed. The parameter operator can include both K and compatible J directions.

This conditional analytic theorem contributes to NREG / `native_regularity`. Constructing
the native weighted state chart, its exact test formula, and the coherent parameter
operator with the stated approximation property remain geometric obligations. In
particular, it does not assert V5.1's `Regularity` for an arbitrary analytic datum.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

namespace JainFirst.Floer.V5.Native

variable {S P B : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {Ω : Opens ℂ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- Interior Hamiltonian directions make the completed universal polygon operator onto.
The hypotheses specify the actual state test operator and the actual parameter action;
neither universal surjectivity nor annihilator vanishing is assumed. -/
theorem surjective_polygonUniversal_of_interiorHamiltonians
    (A : S →L[ℝ] Lp B p ((volume : Measure ℂ).restrict (Ω : Set ℂ)))
    (C : P →L[ℝ] Lp B p ((volume : Measure ℂ).restrict (Ω : Set ℂ)))
    (hA : A.IsFredholm) {J T : ℂ → B →L[ℝ] B}
    (hΩc : IsPreconnected (Ω : Set ℂ))
    (hJ : ContDiffOn ℝ 3 J Ω) (hT : ContDiffOn ℝ 2 T Ω)
    (hJ2 : ∀ z ∈ Ω, J z * J z = -1)
    (hp : 1 < p) (hpt : p ≠ (∞ : ℝ≥0∞)) (hq : 1 < q) (hqt : q ≠ (∞ : ℝ≥0∞))
    (htest : ∀ ψ : 𝓓(Ω, B), ∃ x : S,
      A x =ᵐ[volume.restrict Ω] fun z ↦ fderiv ℝ (ψ : ℂ → B) z 1 +
        J z (fderiv ℝ (ψ : ℂ → B) z I) + T z (ψ z))
    (σ : SymplecticForm B) {u : ℂ → B} (hu : ContinuousOn u Ω)
    {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    {W : Set (ℂ × B)} (hW : ∀ z ∈ U, W ∈ 𝓝 (z, u z))
    (hWΩ : W ⊆ (Ω : Set ℂ) ×ˢ univ)
    (happrox : ∀ δK : ℂ → B → ℝ, ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) →
      HasCompactSupport (uncurry δK) → tsupport (uncurry δK) ⊆ W →
      ∃ y : Lp B p ((volume : Measure ℂ).restrict (Ω : Set ℂ)),
        y =ᵐ[volume.restrict Ω] (fun z ↦ -σ.hamiltonianVectorField (δK z) (u z)) ∧
        y ∈ closure (range C)) :
    Surjective (A.coprod C) := by
  apply JainFirst.UREG.surjective_coprod_of_annihilator hA
  intro ℓ hℓA hℓC
  obtain ⟨η, hη, hηq, hrep⟩ := JainFirst.UREG.exists_continuousOn_Lp_cokernel A
    (hJ.of_le (by norm_num)) (hT.of_le (by norm_num)) hJ2 hp hpt hq hqt htest ℓ hℓA
  have hclosed : closure (range C) ⊆ {y | ℓ y = 0} :=
    closure_minimal (by rintro _ ⟨a, rfl⟩; exact hℓC a)
      (isClosed_eq ℓ.continuous continuous_const)
  have hηU : ∀ᵐ z ∂volume, z ∈ U → η z = 0 := by
    apply σ.ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_eq_zero
      hU (hu.mono hUΩ) hW
      ((hη.mono hUΩ).locallyIntegrableOn hU.measurableSet)
    intro δK hδK hc hs
    obtain ⟨y, hy, hyC⟩ := happrox δK hδK hc hs
    have hpair : (∫ z in Ω, η z (-σ.hamiltonianVectorField (δK z) (u z))) = 0 := by
      calc
        (∫ z in Ω, η z (-σ.hamiltonianVectorField (δK z) (u z))) =
            ∫ z in Ω, η z (y z) :=
          integral_congr_ae (hy.mono fun z hz ↦ congrArg (η z) hz.symm)
        _ = ℓ y := (hrep y).symm
        _ = 0 := hclosed hyC
    have hout : ∀ z ∉ Ω, σ.hamiltonianVectorField (δK z) (u z) = 0 := by
      intro z hz
      have hzero : δK z = fun _ ↦ 0 := by
        funext b
        have hb : uncurry δK (z, b) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hb ↦ hz (hWΩ (hs hb)).1
        exact hb
      rw [hzero, σ.hamiltonianVectorField_const]
      rfl
    have hfull : (∫ z, η z (-σ.hamiltonianVectorField (δK z) (u z))) = 0 := by
      rw [← hpair]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp only [hout z hz, neg_zero, map_zero]).symm
    simpa only [map_neg, integral_neg, neg_eq_zero] using hfull
  have hweak := JainFirst.UREG.integral_apply_CR_eq_zero_of_Lp_cokernel
    A htest ℓ hℓA hrep
  have hzero := JainFirst.UREG.ae_zero_of_covector_annihilator_on_open
    hΩc hJ hT hJ2 hq hqt hηq.memLpLoc hweak hU hUne hUΩ
      ((ae_restrict_iff' hU.measurableSet).2 hηU)
  ext y
  rw [hrep]
  have hpairzero : (fun z ↦ η z (y z)) =ᵐ[volume.restrict Ω] 0 :=
    hzero.mono fun z hz ↦ by simp only [hz, zero_apply, Pi.zero_apply]
  rw [integral_congr_ae hpairzero]
  simp

section Generic

variable [CompleteSpace P] [SecondCountableTopology P] {ι : Type*} [Countable ι]
  {S₁ : ι → Type*}
  [∀ j, NormedAddCommGroup (S₁ j)] [∀ j, NormedSpace ℝ (S₁ j)]
  [∀ j, CompleteSpace (S₁ j)] [∀ j, SecondCountableTopology (S₁ j)]

/-- A common dense residual set regularizes countably many completed polygon equations
by varying interior K. Smoothness must exceed the actual state index; the index before
quotienting by automorphisms is not assumed to be at most two. Slice models may use
the finite smoothness bounds of `StripCountableRegularity`. -/
theorem dense_residual_polygonRegularity
    (f : ∀ j, S₁ j × P → Lp B p ((volume : Measure ℂ).restrict (Ω : Set ℂ)))
    (Q : ∀ j, Set (S₁ j × P)) (J T : ∀ j, S₁ j × P → ℂ → B →L[ℝ] B)
    (u : ∀ j, S₁ j × P → ℂ → B) (σ : SymplecticForm B) (k : ι → ℕ∞ω)
    (hΩc : IsPreconnected (Ω : Set ℂ))
    (hp : 1 < p) (hpt : p ≠ (∞ : ℝ≥0∞)) (hq : 1 < q) (hqt : q ≠ (∞ : ℝ≥0∞))
    {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    (hcont : ∀ j z, z ∈ Q j → f j z = 0 → ContDiffAt ℝ (k j) (f j) z)
    (hFred : ∀ j z, z ∈ Q j → f j z = 0 →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (S₁ j) P)).IsFredholm)
    (hk : ∀ j z, z ∈ Q j → f j z = 0 →
      ((((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (S₁ j) P)).index.toNat + 1 :
        ℕ) : ℕ∞ω) ≤ k j)
    (hJ : ∀ j z, z ∈ Q j → f j z = 0 → ContDiffOn ℝ 3 (J j z) Ω)
    (hT : ∀ j z, z ∈ Q j → f j z = 0 → ContDiffOn ℝ 2 (T j z) Ω)
    (hJ2 : ∀ j z, z ∈ Q j → f j z = 0 → ∀ w ∈ Ω, J j z w * J j z w = -1)
    (hu : ∀ j z, z ∈ Q j → f j z = 0 → ContinuousOn (u j z) Ω)
    (htest : ∀ j z, z ∈ Q j → f j z = 0 → ∀ ψ : 𝓓(Ω, B), ∃ x : S₁ j,
      (fderiv ℝ (f j) z) (x, 0) =ᵐ[volume.restrict Ω] fun w ↦
        fderiv ℝ (ψ : ℂ → B) w 1 + J j z w (fderiv ℝ (ψ : ℂ → B) w I) +
          T j z w (ψ w))
    (happrox : ∀ j z, z ∈ Q j → f j z = 0 → ∀ δK : ℂ → B → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) → HasCompactSupport (uncurry δK) →
      tsupport (uncurry δK) ⊆ U ×ˢ univ →
      ∃ y : Lp B p ((volume : Measure ℂ).restrict (Ω : Set ℂ)),
        y =ᵐ[volume.restrict Ω] (fun w ↦ -σ.hamiltonianVectorField (δK w) (u j z w)) ∧
        y ∈ closure
          (range ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ (S₁ j) P)))) :
    (∀ᶠ a in residual P, ∀ j, IsRegularParameterOn (f j) (Q j) 0 a) ∧
      Dense {a | ∀ j, IsRegularParameterOn (f j) (Q j) 0 a} := by
  apply JainFirst.dense_residual_forall
  intro j
  apply JainFirst.residual_isRegularParameterOn_of_fredholm (hcont j) (hFred j)
  · intro z hz hzero
    have hs := surjective_polygonUniversal_of_interiorHamiltonians
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (S₁ j) P))
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ (S₁ j) P))
      (hFred j z hz hzero) hΩc (hJ j z hz hzero) (hT j z hz hzero)
      (hJ2 j z hz hzero) hp hpt hq hqt (htest j z hz hzero) σ (hu j z hz hzero)
      hU hUne hUΩ
      (fun w hw ↦ (hU.prod isOpen_univ).mem_nhds ⟨hw, mem_univ _⟩)
      (prod_mono hUΩ Subset.rfl) (happrox j z hz hzero)
    rwa [ContinuousLinearMap.coprod_comp_inl_inr] at hs
  · intro z hz hzero
    exact hk j z hz hzero

end Generic

end JainFirst.Floer.V5.Native
