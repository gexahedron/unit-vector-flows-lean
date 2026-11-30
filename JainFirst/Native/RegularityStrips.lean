module

public import JainFirst.Native.RegularityAllIndices

/-!
# All-index strip regularity using time-dependent J and zero Hamiltonian

The exact conditional statement is `strips_allIndices`: for a countable collection of
zero-Hamiltonian strip equations, the regular parameters form one dense comeagre set and
every negative-index fibre is empty. Compatible time-dependent J variations suffice on
nonstationary strips. Their support lies in `0 < t < 1`, so J stays fixed on both boundary
lines. No Hamiltonian variation appears in any hypothesis of this file.

These are statements about coordinate realizations of the completed operators. They are
independent of Morse and pearl data and apply in charts of any compact symplectic target,
including products of two-spheres. The geometric application still requires a common
Banach perturbation chart, its smooth nonlinear strip charts, state Fredholm/index
identification, the displayed integral representation and realization of compatible
J directions. At stationary solutions the state operator must be shown onto separately;
this existing transverse-constant-strip obligation is explicitly `hstationary` below.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff

namespace JainFirst.Native.Regularity

section Boundary

variable {V W : Type*} [Zero W]

/-- A time-dependent variation supported strictly between the boundary times vanishes
on both boundary lines. It therefore preserves a prescribed boundary value of J. -/
theorem timeVariation_boundary_zero (Y : ℝ × V → W)
    [TopologicalSpace V] [TopologicalSpace W]
    (hY : tsupport Y ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) (x : V) :
    Y (0, x) = 0 ∧ Y (1, x) = 0 := by
  constructor <;> apply image_eq_zero_of_notMem_tsupport <;>
    intro h <;> simpa using (hY h).1

end Boundary

section Universal

variable {E P F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The universal derivative of a nonstationary zero-Hamiltonian strip is onto using
only compatible time-dependent J variations. The integral-representation and parameter
realization hypotheses refer to the actual completed state and parameter operators. -/
theorem stripUniversal_of_timeDependentJ
    {A : E →L[ℝ] F} {B : P →L[ℝ] F} (hA : A.IsFredholm)
    (eval : F → (ℝ × ℝ) → V) {σ : SymplecticForm V}
    {J : ℝ × V → AlmostComplexStructure V} {u : ℝ × ℝ → V}
    {xm xp : ℝ → V}
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun p ↦
      LinearMap.toContinuousLinearMap (J p).toLinearMap)
    (hJσ : ∀ p, σ.Invariant (J p))
    (hJt : ∀ w ∈ univ ×ˢ Ioo (0 : ℝ) 1, σ.Tames (J (w.2, u w)))
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ioo (0 : ℝ) 1))
    (heq : ∀ w ∈ univ ×ˢ Ioo (0 : ℝ) 1, σ.floerOperator
      (fun w x ↦ LinearMap.toContinuousLinearMap (J (w.2, x)).toLinearMap)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) u w = 0)
    (hne : ∃ w ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      fderiv ℝ u w stdComplexLineReal ≠ 0)
    (hxm : ContinuousOn xm (Ioo 0 1)) (hxp : ContinuousOn xp (Ioo 0 1))
    (hm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Ioo 0 1))
    (hp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Ioo 0 1))
    (hrep : ∀ ℓ : F →L[ℝ] ℝ, (∀ x, ℓ (A x) = 0) →
      ∃ η : ℝ × ℝ → V →L[ℝ] ℝ,
        ContinuousOn η (univ ×ˢ Ioo (0 : ℝ) 1) ∧
        ∀ y, ℓ y = ∫ w in univ ×ˢ Ioo (0 : ℝ) 1, η w (eval y w))
    (happrox : ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ (⊤ : ℕ∞) Y →
      HasCompactSupport Y → tsupport Y ⊆ Ioo (0 : ℝ) 1 ×ˢ univ →
      (∀ p, (Y p : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J p)) →
      ∃ y : F, eval y =ᵐ[volume.restrict (univ ×ˢ Ioo (0 : ℝ) 1)]
        (fun w ↦ Y (w.2, u w) (fderiv ℝ u w stdComplexLineImag)) ∧
        y ∈ closure (range B)) : Surjective (A.coprod B) := by
  apply JainFirst.UREG.surjective_floer_stripUniversal (H := fun _ _ ↦ (0 : ℝ))
    hA eval isOpen_Ioo
    (convex_Ioo (0 : ℝ) 1).isPreconnected hJ (by simp) hJσ hJt
    (contDiff_const : ContDiff ℝ 2 (uncurry fun _ : ℝ ↦ fun _ : V ↦ (0 : ℝ)))
    hu heq hne hxm hxp hm hp hrep
  intro Y hY hc hs hcompat
  simpa only [SymplecticForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using
    happrox Y hY hc hs hcompat

end Universal

section Countable

variable {ι : Type*} [Countable ι] {E F : ι → Type*} {P V : Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, CompleteSpace (E j)] [∀ j, SecondCountableTopology (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, CompleteSpace (F j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [SecondCountableTopology P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A countable collection of actual zero-Hamiltonian strip chart equations is regular
in every integer index for a dense comeagre set of parameters; all its negative fibres
are empty. Every nonstationary universal derivative is proved onto using time-dependent
J. Onto stationary operators, nonlinear charts and the displayed analytic realizations
remain explicit premises, rather than consequences of Sard--Smale. -/
theorem strips_allIndices
    (f : ∀ j, E j × P → F j) (U : ∀ j, Set (E j × P))
    (dimension : ι → ℤ) (order : ι → ℕ∞ω)
    (eval : ∀ j, F j → (ℝ × ℝ) → V) (σ : SymplecticForm V)
    (J : ∀ j, E j × P → ℝ × V → AlmostComplexStructure V)
    (u : ∀ j, E j × P → ℝ × ℝ → V)
    (xm xp : ∀ j, E j × P → ℝ → V)
    (hcont : ∀ j z, z ∈ U j → f j z = 0 → ContDiffAt ℝ (order j) (f j) z)
    (hFred : ∀ j z, z ∈ U j → f j z = 0 →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P)).IsFredholm)
    (hindex : ∀ j z, z ∈ U j → f j z = 0 →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P)).index = dimension j)
    (horder : ∀ j, ((dimension j).toNat + 1 : ℕ) ≤ order j)
    (hJ : ∀ j z, z ∈ U j → f j z = 0 → ContDiff ℝ (⊤ : ℕ∞) fun p ↦
      LinearMap.toContinuousLinearMap (J j z p).toLinearMap)
    (hJσ : ∀ j z, z ∈ U j → f j z = 0 → ∀ p, σ.Invariant (J j z p))
    (hJt : ∀ j z, z ∈ U j → f j z = 0 →
      ∀ w ∈ univ ×ˢ Ioo (0 : ℝ) 1, σ.Tames (J j z (w.2, u j z w)))
    (hu : ∀ j z, z ∈ U j → f j z = 0 →
      ContDiffOn ℝ 2 (u j z) (univ ×ˢ Ioo (0 : ℝ) 1))
    (heq : ∀ j z, z ∈ U j → f j z = 0 → ∀ w ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      σ.floerOperator
        (fun w x ↦ LinearMap.toContinuousLinearMap (J j z (w.2, x)).toLinearMap)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u j z) w = 0)
    (hstationary : ∀ j z, z ∈ U j → f j z = 0 →
      (∀ w ∈ univ ×ˢ Ioo (0 : ℝ) 1, fderiv ℝ (u j z) w stdComplexLineReal = 0) →
      Surjective ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P)))
    (hxm : ∀ j z, z ∈ U j → f j z = 0 → ContinuousOn (xm j z) (Ioo 0 1))
    (hxp : ∀ j z, z ∈ U j → f j z = 0 → ContinuousOn (xp j z) (Ioo 0 1))
    (hm : ∀ j z, z ∈ U j → f j z = 0 →
      TendstoUniformlyOn (fun s t ↦ u j z (s, t)) (xm j z) atBot (Ioo 0 1))
    (hp : ∀ j z, z ∈ U j → f j z = 0 →
      TendstoUniformlyOn (fun s t ↦ u j z (s, t)) (xp j z) atTop (Ioo 0 1))
    (hrep : ∀ j z, z ∈ U j → f j z = 0 → ∀ ℓ : F j →L[ℝ] ℝ,
      (∀ x, ℓ ((fderiv ℝ (f j) z) (x, 0)) = 0) →
      ∃ η : ℝ × ℝ → V →L[ℝ] ℝ,
        ContinuousOn η (univ ×ˢ Ioo (0 : ℝ) 1) ∧
        ∀ y, ℓ y = ∫ w in univ ×ˢ Ioo (0 : ℝ) 1, η w (eval j y w))
    (happrox : ∀ j z, z ∈ U j → f j z = 0 → ∀ Y : ℝ × V → V →L[ℝ] V,
      ContDiff ℝ (⊤ : ℕ∞) Y → HasCompactSupport Y →
      tsupport Y ⊆ Ioo (0 : ℝ) 1 ×ˢ univ →
      (∀ p, (Y p : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J j z p)) →
      ∃ y : F j, eval j y =ᵐ[volume.restrict (univ ×ˢ Ioo (0 : ℝ) 1)]
        (fun w ↦ Y (w.2, u j z w) (fderiv ℝ (u j z) w stdComplexLineImag)) ∧
        y ∈ closure
          (range ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ (E j) P)))) :
    (∀ᶠ a in residual P, (∀ j, IsRegularParameterOn (f j) (U j) 0 a) ∧
      ∀ j, dimension j < 0 →
        IsEmpty {x : E j // (x, a) ∈ U j ∧ f j (x, a) = 0}) ∧
    Dense {a : P | (∀ j, IsRegularParameterOn (f j) (U j) 0 a) ∧
      ∀ j, dimension j < 0 →
        IsEmpty {x : E j // (x, a) ∈ U j ∧ f j (x, a) = 0}} := by
  apply allIndices_of_universal f U (fun _ ↦ 0) dimension order hcont hFred hindex _ horder
  intro j z hz hc
  classical
  by_cases hnon : ∃ w ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      fderiv ℝ (u j z) w stdComplexLineReal ≠ 0
  · have hs := stripUniversal_of_timeDependentJ (hFred j z hz hc) (eval j)
      (hJ j z hz hc) (hJσ j z hz hc) (hJt j z hz hc) (hu j z hz hc)
      (heq j z hz hc) hnon (hxm j z hz hc) (hxp j z hz hc)
      (hm j z hz hc) (hp j z hz hc) (hrep j z hz hc) (happrox j z hz hc)
    rwa [ContinuousLinearMap.coprod_comp_inl_inr] at hs
  · have hs := hstationary j z hz hc (fun w hw ↦ by
      by_contra hne
      exact hnon ⟨w, hw, hne⟩)
    intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨(x, 0), hx⟩

end Countable

end JainFirst.Native.Regularity
