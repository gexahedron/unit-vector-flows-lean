module

public import JainFirst.Unconditional.ProductModel.Parity.SectionDerivative
public import JainFirst.Unconditional.ProductModel.Parity.GramSign
public import JainFirst.Native.StripAnalysis.StripSymplecticBoundaryDeterminant
public import JainFirst.Native.StripAnalysis.StripBoundarySignParity
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# The Hessian bridge in a Weinstein chart: the reverse flow near a constant chord

Manuscript §4.3 `lem:edge`; Kragh arXiv:1505.07359 §2. For a constant chord at `emb q`, `q` a
nondegenerate critical point of `f`, and a strip datum with Hamiltonian `ε H₁` (`H₁` a collar
profile of `f`, `ε > 0`):
* `eventually_chordFlow_emb_eq` (proved here): near `q`,
  `chordFlow A 1 0 (emb q') = W.map ⟨q', ε df q'⟩`;
Still to be added (plan, not proved here):
* `pairing_eq`: `ω(dι u, d(Φ₁₀ ∘ ι) w) = ε Hess_q f (w, u)` (sign `+`: `Φ₁₀` is the backward flow,
  `W⟨q',0⟩ ↦ W⟨q', +ε df q'⟩`, and `W` pulls `ω` back to `cotangentPairing (a,α) (b,β) = β a - α b`);
* `orientedIntersectionDegree_constChord`: degree `= manifoldMorseIndex Im f q mod 2`. The pairing
  matrix is `ε • Gram(Hess)` in ONE basis (lower = upper parameter), `det = εⁿ det Gram`, `εⁿ > 0`:
  NO dimension-parity hypothesis is needed.
-/

@[expose] public noncomputable section

open Set Filter TauCeti Bundle Matrix Module
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ProductModel.Parity

open JainFirst.Floer JainFirst JainFirst.Unconditional.ProductModel JainFirst.Native.StripAnalysis

set_option autoImplicit false

variable {E : Type} [Fintype E]
  {F Hm P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Hm] {Im : ModelWithCorners ℝ F Hm} [Im.Boundaryless]
  [TopologicalSpace P] [ChartedSpace Hm P] [IsManifold Im ∞ P] {emb : P → Dart E → UnitSphere}
  {W : WeinsteinChart Im emb} {C : WeinsteinCollar W} {f : P → ℝ}
  {H₁ : (Dart E → UnitSphere) → ℝ}

/-- Copy of the private `V4.chordVectorField_smooth`. -/
theorem chordVectorField_contMDiff (A : StripData (sphereProductForm (Dart E))) :
    ContMDiff (𝓘(ℝ).prod (sphereProductModel (Dart E))) (sphereProductModel (Dart E)).tangent ∞
      (fun p : ℝ × (Dart E → UnitSphere) ↦
        (⟨p.2, V4.chordVectorField A p.1 p.2⟩ :
          TangentBundle (sphereProductModel (Dart E)) (Dart E → UnitSphere))) := by
  unfold V4.chordVectorField
  have hH : ContMDiff (𝓘(ℝ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) (∞ + 1)
      (Function.uncurry (fun t x ↦ A.hamiltonian (t, x))) := by
    have he : Function.uncurry (fun t x ↦ A.hamiltonian (t, x)) = A.hamiltonian := rfl
    rw [he]
    exact A.hamiltonian.contMDiff
  exact (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.contMDiff_hamiltonianVectorField_uncurry
    (J := 𝓘(ℝ)) (n := ∞) (by simp) hH

theorem eventually_chordFlow_emb_eq (hf : ContMDiff Im 𝓘(ℝ) ∞ f) (hH : IsCollarProfile C f H₁)
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (A : StripData (sphereProductForm (Dart E)))
    (hA : ∀ t x, A.hamiltonian (t, x) = ε * H₁ x) {q : P}
    (hq : modelDifferential (Im := Im) f q = 0) :
    ∀ᶠ q' in 𝓝 q, V4.chordFlow A 1 0 (emb q') = W.map (scaledDifferential (Im := Im) f ε q') := by
  set Θ : P × ℝ → CotangentBundle Im P := fun p ↦ fibreShift (Im := Im) f (p.2 * ε) ⟨p.1, 0⟩
    with hΘdef
  have hΘ : Continuous Θ :=
    (continuous_fibreShift (Im := Im) hf).comp ((continuous_snd.mul continuous_const).prodMk
      ((Bundle.contMDiff_zeroSection ℝ (fun x : P ↦ TangentSpace Im x →L[ℝ] ℝ) (IB := Im)
        (n := ∞)).continuous.comp continuous_fst))
  have hK : ∀ u ∈ Icc (-1 : ℝ) 2, ∀ᶠ p : P × ℝ in 𝓝 (q, u), Θ (p.1, p.2) ∈ C.inner := by
    intro u _
    refine hΘ.continuousAt.preimage_mem_nhds (C.isOpen_inner.mem_nhds ?_)
    have h0 : Θ (q, u) = ⟨q, 0⟩ := by
      simp only [hΘdef, fibreShift, hq, smul_zero]
      exact congrArg (TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x : P ↦ TangentSpace Im x →L[ℝ] ℝ) q)
        (add_zero _)
    rw [h0]
    exact C.zero_mem q
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun q' u ↦ Θ (q', u) ∈ C.inner) hK] with q' hq'
  set γ : ℝ → Dart E → UnitSphere := fun t ↦
    W.map ⟨q', (0 : F →L[ℝ] ℝ) + (-(t - 1) * ε) • modelDifferential (Im := Im) f q'⟩ with hγ
  have hin (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
      (⟨q', (0 : F →L[ℝ] ℝ) + (-(t - 1) * ε) • modelDifferential (Im := Im) f q'⟩ : CotangentBundle Im P) ∈
        C.inner :=
    hq' (-(t - 1)) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hγd : ∀ t ∈ Ioo (-1 : ℝ) 2, HasMFDerivAt 𝓘(ℝ, ℝ) (sphereProductModel (Dart E)) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V4.chordVectorField A t (γ t))) := by
    intro t ht
    have h := hasMFDerivAt_weinsteinCurve (W := W) hf hH hdim ε 1 q' 0 t (hin t ht)
    have hv : V4.chordVectorField A t (γ t) =
        (sphereProductForm (Dart E)).hamiltonianVectorField (fun y ↦ ε * H₁ y) (γ t) := by
      unfold V4.chordVectorField
      rw [show (fun y ↦ A.hamiltonian (t, y)) = fun y ↦ ε * H₁ y from funext (hA t)]
    rw [hv]
    exact h
  have hflow := timeDependentFlowOf_eq_of_hasMFDerivAt
    ((chordVectorField_contMDiff A).of_le (by simp)) hγd
    (show (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 by norm_num) (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 by norm_num)
  have h1 : γ 1 = emb q' := by
    simp only [hγ, sub_self, neg_zero, zero_mul, zero_smul, add_zero]
    exact W.zero_section q'
  have h0 : γ 0 = W.map (scaledDifferential (Im := Im) f ε q') := by
    simp only [hγ, scaledDifferential, zero_sub, neg_neg, one_mul, zero_add]
  rw [← h1, ← h0]
  exact hflow

-- NEXT (not written): hasMFDerivAt of `W.map ∘ scaledDifferential f c` at `q` (chain rule with
-- `hasMFDerivAt_scaledDifferential`; `W.map` is smooth on the open domain, which contains
-- `scaledDifferential f c q = ⟨q, 0⟩`); `emb = W.map ∘ scaledDifferential f 0` pointwise;
-- `chordFlow A 1 0 ∘ emb =ᶠ W.map ∘ scaledDifferential f ε` (above); `pairing_eq` via
-- `W.symplectic ⟨q,0⟩` and `cotangentPairing (u,0) (w, ε H w) = ε * H w u`; matrix
-- `= ε • LinearMap.toMatrix₂ β β (criticalHessian Im f q).toBilinForm` (symmetry
-- `criticalHessian_apply_swap`), `Matrix.det_smul`, `det_toMatrix₂_pos_iff_even_sigNeg`,
-- `manifoldMorseIndex_eq_sigNeg_criticalHessian`, `ZMod.natCast_eq_zero_iff_even` /
-- `ZMod.natCast_eq_one_iff_odd`.

end JainFirst.Unconditional.ProductModel.Parity
