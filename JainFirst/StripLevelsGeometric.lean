module

public import JainFirst.StripLevelsActions
public import JainFirst.StripLevelsEnergy
public import JainFirst.StripLevelsCuts
import all JainFirst.StripLevelsNeck
import all JainFirst.StripEnergyClass
import all JainFirst.Floer.Strip
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Geometric whole-neck area and energy in a simultaneous chart

Whole-neck chart confinement transports native smoothness, boundary labels and area to
the finite-neck Stokes theorem. Matching cut jets cancel the two actions, even at a
nonconstant common chord. The Hamiltonian identity then cancels the end correction.
The existence of extracted levels and the small-slice input for confinement remain
separate geometric obligations.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

omit [FiniteDimensional ℝ V] in
/-- Whole-neck chart confinement supplies smooth coordinate maps and the actual
symplectic area identity on the closed rectangle, with within derivatives. -/
theorem neck_in_symplectic_chart {form : SmoothTwoForm I M} {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {u : ℝ × ℝ → M} {a b : ℝ} (hab : a < b) (hu : ContMDiffOn P I 2 u S)
    (hmap : MapsTo u (Icc a b ×ˢ T) ψ.source) :
    ContDiffOn ℝ 2 (ψ ∘ u) (Icc a b ×ˢ T) ∧
      ∀ z ∈ Icc a b ×ˢ T, stripSymplecticAreaDensity form u z =
        neckAreaWithin σ (ψ ∘ u) a b z := by
  let R := Icc a b ×ˢ T
  have hsub : R ⊆ S := prod_mono (subset_univ _) Subset.rfl
  have hR := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_Icc_zero_one
  refine ⟨contMDiffOn_iff_contDiffOn.mp
    ((ψ.contMDiffOn.of_le (by simp)).comp (hu.mono hsub) hmap), fun z hz ↦ ?_⟩
  have hdψ := ψ.mdifferentiableAt (by simp) (hmap hz)
  have hdu := hu.mdifferentiableOn (by norm_num) z (hsub hz)
  have hD : fderivWithin ℝ (ψ ∘ u) R z =
      (mfderiv I 𝓘(ℝ, V) ψ (u z)).comp (mfderivWithin P I u S z) := by
    have h := (hdψ.hasMFDerivAt.comp_hasMFDerivWithinAt z
      (hdu.hasMFDerivWithinAt.mono hsub)).mfderivWithin (hR.uniqueMDiffOn z hz)
    rwa [mfderivWithin_eq_fderivWithin] at h
  have hd (w : ℝ × ℝ) : fderivWithin ℝ (ψ ∘ u) R z w =
      mfderiv I 𝓘(ℝ, V) ψ (u z) (mfderivWithin P I u S z w) :=
    congrArg (fun A : (ℝ × ℝ) →L[ℝ] V ↦ A w) hD
  change stripSymplecticAreaDensity form u z =
    σ (fderivWithin ℝ (ψ ∘ u) R z (1, 0))
      (fderivWithin ℝ (ψ ∘ u) R z (0, 1))
  rw [hd, hd]
  exact (form.eval₂_apply _ _ _).symm.trans (hform _ (hmap hz) _ _)

/-- Matching cut jets and confinement of the whole neck in one simultaneous
symplectic chart imply vanishing actual manifold symplectic area. The limiting
chord may be nonconstant. The boundary-plane conditions are transported by the chart. -/
theorem tendsto_geometric_neck_area_zero
    {form : SmoothTwoForm I M} {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {L₀ L₁ : Set M} {Q₀ Q₁ : Submodule ℝ V}
    (hQ₀ : σ.IsIsotropic Q₀) (hQ₁ : σ.IsIsotropic Q₁)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    {u : ℕ → ℝ × ℝ → M} {a b : ℕ → ℝ} {x y : ℝ → V}
    (hab : ∀ n, a n < b n) (hu : ∀ n, ContMDiffOn P I 2 (u n) S)
    (hmap : ∀ n, MapsTo (u n) (Icc (a n) (b n) ×ˢ T) ψ.source)
    (hu₀ : ∀ n s, s ∈ Icc (a n) (b n) → u n (s, 0) ∈ L₀)
    (hu₁ : ∀ n s, s ∈ Icc (a n) (b n) → u n (s, 1) ∈ L₁)
    (hx : ContinuousOn x T) (hy : ContinuousOn y T)
    (hleft : TendstoUniformlyOn (fun n t ↦ ψ (u n (a n, t))) x atTop T)
    (hright : TendstoUniformlyOn (fun n t ↦ ψ (u n (b n, t))) x atTop T)
    (hleftD : TendstoUniformlyOn
      (fun n ↦ derivWithin (fun t ↦ ψ (u n (a n, t))) T) y atTop T)
    (hrightD : TendstoUniformlyOn
      (fun n ↦ derivWithin (fun t ↦ ψ (u n (b n, t))) T) y atTop T) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T,
      stripSymplecticAreaDensity form (u n) z) atTop (𝓝 0) := by
  have hcoord (n : ℕ) := neck_in_symplectic_chart ψ hform (hab n) (hu n) (hmap n)
  have hbound₀ (n : ℕ) (s : ℝ) (hs : s ∈ Icc (a n) (b n)) :
      ψ (u n (s, 0)) ∈ Q₀ :=
    (hψ₀.apply_mem_iff (hmap n ⟨hs, by simp⟩)).mpr (hu₀ n s hs)
  have hbound₁ (n : ℕ) (s : ℝ) (hs : s ∈ Icc (a n) (b n)) :
      ψ (u n (s, 1)) ∈ Q₁ :=
    (hψ₁.apply_mem_iff (hmap n ⟨hs, by simp⟩)).mpr (hu₁ n s hs)
  have h := tendsto_neck_area_zero_of_matching_C1_slices hab (fun n ↦ (hcoord n).1)
    hQ₀ hQ₁ hbound₀ hbound₁ hx hy hleft hright hleftD hrightD
  exact h.congr fun n ↦ (setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    (hcoord n).2).symm

end JainFirst.StripCompactness

namespace JainFirst.Floer

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output chord : HamiltonianChord D L₀ L₁}

local notation "T" => Icc (0 : ℝ) 1

/-- Whole-neck confinement and matching cut jets imply vanishing geometric Floer
energy for actual native strips. Neither a zero Hamiltonian nor a fixed target
structure is assumed. Extraction and the displayed convergence inputs remain separate. -/
theorem tendsto_native_neck_energy_zero_in_chart
    (hω : form.IsNondegenerate) (u : ℕ → Strip D input output)
    {σ : SymplecticForm V} (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hform : ∀ z ∈ ψ.source, ∀ v w : TangentSpace I z,
      form.eval₂ z v w = σ (mfderiv I 𝓘(ℝ, V) ψ z v) (mfderiv I 𝓘(ℝ, V) ψ z w))
    {Q₀ Q₁ : Submodule ℝ V} (hQ₀ : σ.IsIsotropic Q₀) (hQ₁ : σ.IsIsotropic Q₁)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    {a b : ℕ → ℝ} {x y : ℝ → V} (hab : ∀ n, a n < b n)
    (hmap : ∀ n, MapsTo (stripMap (u n).map) (Icc (a n) (b n) ×ˢ T) ψ.source)
    (hx : ContinuousOn x T) (hy : ContinuousOn y T)
    (hleft : TendstoUniformlyOn (fun n t ↦ ψ (stripMap (u n).map (a n, t))) x atTop T)
    (hright : TendstoUniformlyOn (fun n t ↦ ψ (stripMap (u n).map (b n, t))) x atTop T)
    (hleftD : TendstoUniformlyOn
      (fun n ↦ derivWithin (fun t ↦ ψ (stripMap (u n).map (a n, t))) T) y atTop T)
    (hrightD : TendstoUniformlyOn
      (fun n ↦ derivWithin (fun t ↦ ψ (stripMap (u n).map (b n, t))) T) y atTop T)
    (hchord₀ : Tendsto (fun n ↦ (u n).slice (a n)) atTop (𝓝 chord.val))
    (hchord₁ : Tendsto (fun n ↦ (u n).slice (b n)) atTop (𝓝 chord.val)) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T,
      stripDensity D (u n).map z) atTop (𝓝 0) := by
  have hsm (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (stripMap (u n).map)
      (Set.prod (univ : Set ℝ) T) :=
    ((u n).smooth.mono (show Set.prod (univ : Set ℝ) T ⊆ closedStrip from
      fun _ hz ↦ hz.2)).of_le (by simp)
  apply tendsto_closed_neck_energy_zero (x := chord) hω u
    (fun n ↦ (hab n).le) hchord₀ hchord₁
  apply StripCompactness.tendsto_geometric_neck_area_zero ψ hform hQ₀ hQ₁ hψ₀ hψ₁
    hab hsm hmap
  · intro n s _
    have ht : chordParameter (0 : ℝ) = chordStart :=
      projIcc_of_mem zero_le_one chordStart.property
    simpa only [stripMap, ht] using (u n).atLower (stripParameter s)
  · intro n s _
    have ht : chordParameter (1 : ℝ) = chordFinish :=
      projIcc_of_mem zero_le_one chordFinish.property
    simpa only [stripMap, ht] using (u n).atUpper (stripParameter s)
  · exact hx
  · exact hy
  · exact hleft
  · exact hright
  · exact hleftD
  · exact hrightD

end JainFirst.Floer
