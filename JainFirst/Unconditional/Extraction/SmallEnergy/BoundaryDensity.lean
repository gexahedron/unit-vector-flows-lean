module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartFree
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Small energy, boundary: the energy density within the half-plane

At a point of the edge the derivative of a map defined up to the edge is its derivative within the
half-plane `H`. The Floer energy density there is `floerEnergyDensityWithin`, built from
`mfderivWithin` (`perturbedMFDerivWithin`); at interior points it is TauCeti's
`SmoothTwoForm.floerEnergyDensity` (`floerEnergyDensityWithin_of_mem_nhds`).

In a chart (McDuff–Salamon, *J-holomorphic curves*, 2nd ed., §4.3 and §8.1), the perturbed
derivative within `H` has tangent coordinates `∂v - X_K` for `v = extChartAt ∘ u`
(`continuousLinearMapAt_perturbedMFDerivWithin_apply`), so under the coordinate Floer equation
within `H` the density is `ω(a, J a)` read in the chart (`floerEnergyDensityWithin_eq_inChartAt`)
and is bounded by `A ‖∂ₛv‖² + B` uniformly along a family
(`exists_uniform_floerEnergyDensityWithin_le_chart`).
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Real Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- The perturbed derivative `du - X_K` with the derivative of `u` taken within `s`. -/
def perturbedMFDerivWithin (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M)
    (s : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] TangentSpace I (u z) :=
  let du : ℝ × ℝ →L[ℝ] TangentSpace I (u z) := mfderivWithin 𝓘(ℝ, ℝ × ℝ) I u s z
  du - (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Ks z) (u z)) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Kt z) (u z))

omit [FiniteDimensional ℝ E] in
theorem perturbedMFDerivWithin_apply (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) (s : Set (ℝ × ℝ)) (z v : ℝ × ℝ) :
    perturbedMFDerivWithin ω Ks Kt u s z v = mfderivWithin 𝓘(ℝ, ℝ × ℝ) I u s z v -
      v.1 • ω.hamiltonianVectorField (Ks z) (u z) -
      v.2 • ω.hamiltonianVectorField (Kt z) (u z) := rfl

/-- The Floer energy density with the derivative of `u` taken within `s`. -/
def floerEnergyDensityWithin (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M)
    (s : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ℝ :=
  SmoothBundleForm.eval₂ ω (u z) (perturbedMFDerivWithin ω Ks Kt u s z stdComplexLineReal)
    (perturbedMFDerivWithin ω Ks Kt u s z stdComplexLineImag)

omit [FiniteDimensional ℝ E] in
/-- At a point of which `s` is a neighbourhood the density within `s` is the Floer energy
density. -/
theorem floerEnergyDensityWithin_of_mem_nhds (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) {s : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hs : s ∈ 𝓝 z) :
    floerEnergyDensityWithin ω Ks Kt u s z = ω.floerEnergyDensity Ks Kt u z := by
  have h (v : ℝ × ℝ) : perturbedMFDerivWithin ω Ks Kt u s z v =
      ω.perturbedMFDeriv Ks Kt u z v := by
    rw [perturbedMFDerivWithin_apply, SmoothTwoForm.perturbedMFDeriv_apply,
      mfderivWithin_of_mem_nhds hs]
  rw [floerEnergyDensityWithin, SmoothTwoForm.floerEnergyDensity_def, h, h]

omit [FiniteDimensional ℝ E] in
/-- **The perturbed derivative within a set, in a chart.** -/
theorem continuousLinearMapAt_perturbedMFDerivWithin_apply (ω : SmoothTwoForm I M)
    {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M} {s : Set (ℝ × ℝ)} {z : ℝ × ℝ} {α : M}
    (hu : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I u s z) (hs : UniqueDiffWithinAt ℝ s z)
    (hz : u z ∈ (extChartAt I α).source) (v : ℝ × ℝ) :
    (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (u z)
        (perturbedMFDerivWithin ω Ks Kt u s z v) =
      fderivWithin ℝ (extChartAt I α ∘ u) s z v -
        v.1 • ω.hamiltonianVectorFieldInChartAt α Ks (z, extChartAt I α (u z)) -
        v.2 • ω.hamiltonianVectorFieldInChartAt α Kt (z, extChartAt I α (u z)) := by
  have hz' : u z ∈ (chartAt H α).source := by rwa [← extChartAt_source I]
  have hχ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I α) (u z) :=
    mdifferentiableAt_extChartAt hz'
  have hD : fderivWithin ℝ (extChartAt I α ∘ u) s z v =
      mfderiv I 𝓘(ℝ, E) (extChartAt I α) (u z) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I u s z v) := by
    have h := congr($(mfderiv_comp_mfderivWithin z hχ hu hs.uniqueMDiffWithinAt) v)
    rw [mfderivWithin_eq_fderivWithin] at h
    exact h
  rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply,
    SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply, (extChartAt I α).left_inv hz,
    perturbedMFDerivWithin_apply, map_sub, map_sub, map_smul, map_smul,
    TangentBundle.continuousLinearMapAt_trivializationAt hz', hD]
  -- The two sides differ only in the identification of `TangentSpace 𝓘(ℝ, E)` with `E`.
  rfl


/-- **The density within a set, in a chart.** Under the coordinate Floer equation within `s` at
`z`, the density within `s` is `ω(a, J a)` read in the chart, `a = ∂ₛv(z) - X_{K_s}`. -/
theorem floerEnergyDensityWithin_eq_inChartAt (ω : SmoothTwoForm I M)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M} {s : Set (ℝ × ℝ)} {z : ℝ × ℝ} {α : M}
    (hu : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I u s z) (hs : UniqueDiffWithinAt ℝ s z)
    (hus : u z ∈ (extChartAt I α).source)
    (h : fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineImag -
        ω.hamiltonianVectorFieldInChartAt α Kt (z, extChartAt I α (u z)) =
      Floer.almostComplexInChartAt I α J (z, extChartAt I α (u z))
        (fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineReal -
          ω.hamiltonianVectorFieldInChartAt α Ks (z, extChartAt I α (u z)))) :
    floerEnergyDensityWithin ω Ks Kt u s z =
      RoughForm.inChartAt (ω : RoughForm I M ℝ 2) α (extChartAt I α (u z))
        ![fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineReal -
            ω.hamiltonianVectorFieldInChartAt α Ks (z, extChartAt I α (u z)),
          Floer.almostComplexInChartAt I α J (z, extChartAt I α (u z))
            (fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineReal -
              ω.hamiltonianVectorFieldInChartAt α Ks (z, extChartAt I α (u z)))] := by
  set T := trivializationAt E (TangentSpace I) α with hT
  have hub : u z ∈ T.baseSet := by
    simpa only [hT, TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using hus
  have hre := continuousLinearMapAt_perturbedMFDerivWithin_apply ω (Ks := Ks) (Kt := Kt) hu hs
    hus stdComplexLineReal
  have him := continuousLinearMapAt_perturbedMFDerivWithin_apply ω (Ks := Ks) (Kt := Kt) hu hs
    hus stdComplexLineImag
  simp only [stdComplexLineReal_fst, stdComplexLineReal_snd, stdComplexLineImag_fst,
    stdComplexLineImag_snd, zero_smul, one_smul, sub_zero] at hre him
  have hPs : T.symmL ℝ (u z) (fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineReal -
      ω.hamiltonianVectorFieldInChartAt α Ks (z, extChartAt I α (u z))) =
      perturbedMFDerivWithin ω Ks Kt u s z stdComplexLineReal := by
    rw [← hre, Bundle.Trivialization.symmL_continuousLinearMapAt _ hub]
  have hPt : perturbedMFDerivWithin ω Ks Kt u s z stdComplexLineImag =
      J z (u z) (perturbedMFDerivWithin ω Ks Kt u s z stdComplexLineReal) := by
    have h1 : T.continuousLinearMapAt ℝ (u z) (perturbedMFDerivWithin ω Ks Kt u s z
        stdComplexLineImag) = T.continuousLinearMapAt ℝ (u z)
          (J z (u z) (perturbedMFDerivWithin ω Ks Kt u s z stdComplexLineReal)) := by
      rw [him, h, Floer.almostComplexInChartAt_apply, (extChartAt I α).left_inv hus, hPs]
    have h2 := congrArg (T.symmL ℝ (u z)) h1
    rwa [Bundle.Trivialization.symmL_continuousLinearMapAt _ hub,
      Bundle.Trivialization.symmL_continuousLinearMapAt _ hub] at h2
  rw [ω.inChartAt_apply_almostComplexInChartAt ((extChartAt I α).map_source hus),
    (extChartAt I α).left_inv hus, hPs, floerEnergyDensityWithin, hPt]

/-- Family bound for the density within a set by the chart derivative (within version of
`exists_uniform_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq`). -/
theorem exists_uniform_floerEnergyDensityWithin_le_chart {ω : SmoothTwoForm I M}
    (α : M) {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)} {K : Set E}
    (hD : IsCompact D) (hK : IsCompact K) (hKα : K ⊆ (extChartAt I α).target)
    (hJ : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2) (univ ×ˢ (D ×ˢ K)))
    (hX : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      ω.hamiltonianVectorFieldInChartAt α (Ks q.1) q.2) (univ ×ˢ (D ×ˢ K))) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℝ × ℝ → M⦄ ⦃s : Set (ℝ × ℝ)⦄ ⦃z : ℝ × ℝ⦄,
      z ∈ D → u z ∈ (extChartAt I α).source → extChartAt I α (u z) ∈ K →
      MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I u s z → UniqueDiffWithinAt ℝ s z →
      fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineImag -
          ω.hamiltonianVectorFieldInChartAt α (Kt p) (z, extChartAt I α (u z)) =
        Floer.almostComplexInChartAt I α (J p) (z, extChartAt I α (u z))
          (fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineReal -
            ω.hamiltonianVectorFieldInChartAt α (Ks p) (z, extChartAt I α (u z))) →
      floerEnergyDensityWithin ω (Ks p) (Kt p) u s z ≤
        A * ‖fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineReal‖ ^ 2 + B := by
  have hDK : IsCompact (univ ×ˢ (D ×ˢ K) : Set (OnePoint ℕ × ((ℝ × ℝ) × E))) :=
    isCompact_univ.prod (hD.prod hK)
  obtain ⟨β₁, hβ₁⟩ := hDK.exists_bound_of_continuousOn
    ((ω.isSmoothForm.continuousOn_inChartAt α).comp
      (continuous_snd.comp continuous_snd).continuousOn fun q hq ↦ hKα hq.2.2)
  obtain ⟨β₂, hβ₂⟩ := hDK.exists_bound_of_continuousOn hJ
  obtain ⟨β₃, hβ₃⟩ := hDK.exists_bound_of_continuousOn hX
  set c := max β₁ 0 * max 1 β₂ ^ 2 with hc
  refine ⟨2 * c, by positivity, 2 * c * β₃ ^ 2, by positivity,
    fun p u s z hz hus huK hu hs h ↦ ?_⟩
  have hp : (p, (z, extChartAt I α (u z))) ∈
      (univ ×ˢ (D ×ˢ K) : Set (OnePoint ℕ × ((ℝ × ℝ) × E))) := ⟨mem_univ _, hz, huK⟩
  rw [floerEnergyDensityWithin_eq_inChartAt ω hu hs hus h]
  set a := fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineReal -
    ω.hamiltonianVectorFieldInChartAt α (Ks p) (z, extChartAt I α (u z)) with ha
  set f := RoughForm.inChartAt (ω : RoughForm I M ℝ 2) α (extChartAt I α (u z))
  have hm : ‖![a, TauCeti.Floer.almostComplexInChartAt I α (J p) (z, extChartAt I α (u z)) a]‖ ≤
      max 1 β₂ * ‖a‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    fin_cases i
    · simpa using le_mul_of_one_le_left (norm_nonneg a) (le_max_left 1 β₂)
    · simpa using (le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hβ₂ _ hp).trans (le_max_right _ _)) (norm_nonneg a))
  have hf : ‖f‖ ≤ max β₁ 0 := (hβ₁ _ hp).trans (le_max_left _ _)
  have hXb : ‖ω.hamiltonianVectorFieldInChartAt α (Ks p) (z, extChartAt I α (u z))‖ ≤ β₃ :=
    hβ₃ _ hp
  have ha2 : ‖a‖ ^ 2 ≤
      2 * ‖fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineReal‖ ^ 2 + 2 * β₃ ^ 2 := by
    have h1 := (norm_sub_le (fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineReal)
      (ω.hamiltonianVectorFieldInChartAt α (Ks p) (z, extChartAt I α (u z)))).trans
      (add_le_add_right hXb _)
    rw [← ha] at h1
    nlinarith [norm_nonneg a, norm_nonneg (fderivWithin ℝ (extChartAt I α ∘ u) s z
      stdComplexLineReal), sq_nonneg (‖fderivWithin ℝ (extChartAt I α ∘ u) s z
        stdComplexLineReal‖ - β₃)]
  calc f ![a, TauCeti.Floer.almostComplexInChartAt I α (J p) (z, extChartAt I α (u z)) a]
      ≤ ‖f ![a, TauCeti.Floer.almostComplexInChartAt I α (J p) (z, extChartAt I α (u z)) a]‖ :=
        Real.le_norm_self _
    _ ≤ ‖f‖ * (max 1 β₂ * ‖a‖) ^ 2 :=
        ContinuousAlternatingMap.le_opNorm_mul_pow_of_le f hm
    _ ≤ max β₁ 0 * (max 1 β₂ * ‖a‖) ^ 2 := by gcongr
    _ = c * ‖a‖ ^ 2 := by rw [hc]; ring
    _ ≤ c * (2 * ‖fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineReal‖ ^ 2 +
          2 * β₃ ^ 2) := by gcongr
    _ = 2 * c * ‖fderivWithin ℝ (extChartAt I α ∘ u) s z stdComplexLineReal‖ ^ 2 +
          2 * c * β₃ ^ 2 := by ring

end JainFirst.Unconditional.Extraction.SmallEnergy
