module

public import JainFirst.DiscSobolev
public import TauCeti.Analysis.Fredholm.LevelSet.Basic
public import TauCeti.Analysis.Fredholm.LevelSet.Smooth
import all JainFirst.DiscSobolev

/-!
# Cauchy–Riemann linearization in a normalized Sobolev chart

In a target chart with constant complex structure, the ambient weak Cauchy–Riemann map is
the bounded linear map `dbarL`. Its restriction to maps with a curved boundary condition is
read through a chart of that space. The chain rule identifies its derivative with
`boundaryDbarL` when the derivative of the boundary chart is the inclusion of the tangent
trace subspace. The implicit function theorem then gives a local slice of dimension the
index, provided that operator is surjective and Fredholm.

The chart construction is an explicit hypothesis here. In particular, these results do
not construct an exponential or tubular chart on the space of Sobolev maps. The hypotheses
`hC` and `hlin` below must still be proved for such a boundary-preserving chart before the
linear regularity results imply unconditional geometric transversality.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal NNReal ContDiff

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

omit [FiniteDimensional ℝ E] in
/-- The constant-complex-structure Cauchy–Riemann map is smooth on the ambient Sobolev space. -/
theorem contDiff_dbarL (n : ℕ∞ω) :
    ContDiff ℝ n (dbarL (E := E) (p := (p : ℝ≥0∞))) :=
  (dbarL (E := E) (p := (p : ℝ≥0∞))).contDiff

omit [FiniteDimensional ℝ E] in
/-- A holomorphic representative has zero weak Cauchy–Riemann derivative. -/
theorem dbarL_eq_zero_of_holomorphic {u : DiscW1p E p} {f : ℂ → E}
    (hf : DifferentiableOn ℂ f disc) (hu : valueL u =ᵐ[discMeasure] f) :
    dbarL u = 0 := by
  have h := (hasWeakConjWirtingerDerivOn u).ae_eq
    (hf.hasWeakConjWirtingerDerivOn_zero.congr_ae hu.symm)
  apply Lp.ext
  exact h.trans (Lp.coeFn_zero E (p : ℝ≥0∞) discMeasure).symm

variable (hp : 2 < p)

/-- Sobolev maps whose continuous boundary values lie in `L`, in a fixed target chart. -/
def boundaryMapSet (L : Set E) : Set (DiscW1p E p) :=
  {u | ∀ w : Circle, representativeL hp u (circleInclusion w) ∈ L}

/-- The actual weak holomorphic maps with boundary in `L`, as a subset of boundary maps. -/
def holomorphicBoundaryMapSet (L : Set E) : Set (boundaryMapSet hp L) :=
  {u | dbarL u.1 = 0}

/-- The tangent trace model with the real scalar structure inherited from the complex
target. This abbreviation keeps that scalar structure fixed when specializing to products. -/
abbrev boundaryModel (Λ : Circle → Submodule ℝ E) := boundarySubmodule hp id Λ

variable {hp} {Λ : Circle → Submodule ℝ E}

private theorem representative_injective : Function.Injective (representativeL (E := E) hp) := by
  intro u v huv
  apply valueL_injective
  apply Lp.ext
  filter_upwards [representativeL_ae hp u, representativeL_ae hp v,
    ae_restrict_mem disc.isOpen.measurableSet] with z hu hv hz
  rw [← hu hz, ← hv hz, huv]

/-- For a differentiable Sobolev parametrization, pointwise local additions with derivative
the identity force its derivative to be the inclusion of the tangent trace subspace.
The pointwise formula need only hold near the origin. This separates normalization from
the still necessary Sobolev differentiability theorem for the parametrization. -/
theorem hasFDerivAt_of_pointwise_localAddition
    {Φ : boundarySubmodule hp id Λ → DiscW1p E p}
    (hΦ : DifferentiableAt ℝ Φ 0)
    (A : closedBall (0 : ℂ) 1 → E → E)
    (hA : ∀ z, HasFDerivAt (A z) (ContinuousLinearMap.id ℝ E) 0)
    (hrep : ∀ z, (fun ξ ↦ representativeL hp (Φ ξ) z) =ᶠ[𝓝 0]
      fun ξ ↦ A z (representativeL hp ξ.1 z)) :
    HasFDerivAt Φ (boundarySubmodule hp id Λ).subtypeL 0 := by
  have hD : fderiv ℝ Φ 0 = (boundarySubmodule hp id Λ).subtypeL := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply representative_injective
    apply ContinuousMap.ext
    intro z
    let R := (ContinuousMap.evalCLM ℝ z).comp (representativeL (E := E) hp)
    have h₁ := R.hasFDerivAt.comp 0 hΦ.hasFDerivAt
    have hAz : HasFDerivAt (A z) (ContinuousLinearMap.id ℝ E)
        ((R.comp (boundarySubmodule hp id Λ).subtypeL) 0) := by
      simpa only [map_zero] using hA z
    have h₂ := hAz.comp 0 (R.comp (boundarySubmodule hp id Λ).subtypeL).hasFDerivAt
    have h := h₁.unique (h₂.congr_of_eventuallyEq (hrep z))
    exact DFunLike.congr_fun h ξ
  rw [← hD]
  exact hΦ.hasFDerivAt

/-- The Cauchy–Riemann map in coordinates supplied by a Sobolev parametrization `Φ`. -/
def chartDbar (Φ : boundarySubmodule hp id Λ → DiscW1p E p) :
    boundarySubmodule hp id Λ → DiscLp E p :=
  fun ξ ↦ dbarL (Φ ξ)

/-- A local slice of the actual weak solution set inside the nonlinear boundary-map space.
The model slice is the kernel of the tangent Cauchy–Riemann operator. -/
abbrev HasBoundaryModuliSlice (L : Set E) (u : boundaryMapSet hp L) : Prop :=
  ∃ χ : OpenPartialHomeomorph (boundaryMapSet hp L) (boundarySubmodule hp id Λ),
    u ∈ χ.source ∧
    IsSliceChart χ ((boundaryDbarL hp id Λ).ker : Set (boundarySubmodule hp id Λ))
      (holomorphicBoundaryMapSet hp L)

/-- A local chart of the coordinate solution set in real dimension `d`, normalized at the
origin, with a `C¹` inverse included into the tangent Sobolev model. -/
abbrev HasDiscZeroChart (Φ : boundarySubmodule hp id Λ → DiscW1p E p) (d : ℕ) : Prop :=
  ∃ (hz : chartDbar Φ 0 = 0)
    (κ : OpenPartialHomeomorph {ξ | chartDbar Φ ξ = 0} (Fin d → ℝ)),
    (⟨0, hz⟩ : {ξ | chartDbar Φ ξ = 0}) ∈ κ.source ∧
    κ ⟨0, hz⟩ = 0 ∧ 0 ∈ κ.target ∧ ContDiffAt ℝ 1 (fun k ↦ (κ.symm k).1) 0

/-- In a normalized boundary chart, the derivative is precisely the tangent trace operator. -/
theorem hasFDerivAt_chartDbar
    {Φ : boundarySubmodule hp id Λ → DiscW1p E p}
    (hlin : HasFDerivAt Φ (boundarySubmodule hp id Λ).subtypeL 0) :
    HasFDerivAt (chartDbar Φ) (boundaryDbarL hp id Λ) 0 :=
  (dbarL (E := E) (p := (p : ℝ≥0∞))).hasFDerivAt.comp 0 hlin

/-- The Cauchy–Riemann map is `C¹` wherever the boundary parametrization is `C¹`. -/
theorem contDiffOn_chartDbar
    {Φ : boundarySubmodule hp id Λ → DiscW1p E p}
    {U : Set (boundarySubmodule hp id Λ)} (hC : ContDiffOn ℝ 1 Φ U) :
    ContDiffOn ℝ 1 (chartDbar Φ) U :=
  (dbarL (E := E) (p := (p : ℝ≥0∞))).contDiff.comp_contDiffOn hC

/-- The derivative equality in Fréchet-derivative notation. -/
theorem fderiv_chartDbar
    {Φ : boundarySubmodule hp id Λ → DiscW1p E p}
    (hlin : HasFDerivAt Φ (boundarySubmodule hp id Λ).subtypeL 0) :
    fderiv ℝ (chartDbar Φ) 0 = boundaryDbarL hp id Λ :=
  (hasFDerivAt_chartDbar hlin).fderiv

/-- A regular tangent operator gives a local `C¹` slice for the coordinate zero set.
The only nonlinear analytic hypotheses are the stated smoothness and normalized derivative
of `Φ`; existence of such a parametrization is not asserted. -/
theorem exists_chartDbar_slice
    {Φ : boundarySubmodule hp id Λ → DiscW1p E p}
    {U : Set (boundarySubmodule hp id Λ)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hC : ContDiffOn ℝ 1 Φ U)
    (hlin : HasFDerivAt Φ (boundarySubmodule hp id Λ).subtypeL 0)
    (hF : (boundaryDbarL hp id Λ).IsFredholm)
    (hS : Function.Surjective (boundaryDbarL hp id Λ)) :
    ∃ e : OpenPartialHomeomorph (boundarySubmodule hp id Λ) (boundarySubmodule hp id Λ),
      0 ∈ e.source ∧ e.source ⊆ U ∧
      (∀ ξ ∈ e.source, ContDiffAt ℝ 1 e ξ) ∧
      (∀ ξ ∈ e.target, ContDiffAt ℝ 1 e.symm ξ) ∧
      IsSliceChart e ((boundaryDbarL hp id Λ).ker : Set (boundarySubmodule hp id Λ))
        {ξ | chartDbar Φ ξ = 0} := by
  have hD := hasFDerivAt_chartDbar hlin
  have hC' := contDiffOn_chartDbar hC
  have hstrict : HasStrictFDerivAt (chartDbar Φ) (boundaryDbarL hp id Λ) 0 := by
    rw [← hD.fderiv]
    exact (hC'.contDiffAt (hU.mem_nhds h0)).hasStrictFDerivAt_fderiv one_ne_zero
  exact hstrict.exists_isSliceChart_preimage_zero (LinearMap.range_eq_top.2 hS)
    hF.closedComplemented_ker hU h0 (fun ξ hξ ↦ hC'.contDiffAt (hU.mem_nhds hξ))

/-- At a holomorphic base map, the coordinate zero set has an open chart of dimension the
Fredholm index. This is the parametrized-disc dimension, before quotienting automorphisms. -/
theorem exists_chartDbar_zeroChart
    {Φ : boundarySubmodule hp id Λ → DiscW1p E p}
    {U : Set (boundarySubmodule hp id Λ)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hC : ContDiffOn ℝ 1 Φ U)
    (hlin : HasFDerivAt Φ (boundarySubmodule hp id Λ).subtypeL 0)
    (hz : chartDbar Φ 0 = 0)
    (hF : (boundaryDbarL hp id Λ).IsFredholm)
    (hS : Function.Surjective (boundaryDbarL hp id Λ))
    {d : ℕ} (hi : (boundaryDbarL hp id Λ).index = d) :
    ∃ e : OpenPartialHomeomorph {ξ | chartDbar Φ ξ = 0} (Fin d → ℝ),
      (⟨0, hz⟩ : {ξ | chartDbar Φ ξ = 0}) ∈ e.source ∧ e ⟨0, hz⟩ = 0 ∧ 0 ∈ e.target ∧
      ContDiffAt ℝ 1 (fun k ↦ (e.symm k).1) 0 := by
  have hD := hasFDerivAt_chartDbar hlin
  have hC' := contDiffOn_chartDbar hC
  have hstrict : HasStrictFDerivAt (chartDbar Φ) (boundaryDbarL hp id Λ) 0 := by
    rw [← hD.fderiv]
    exact (hC'.contDiffAt (hU.mem_nhds h0)).hasStrictFDerivAt_fderiv one_ne_zero
  have hd := (ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ hS).2 hi
  let e := levelSetChartModel hstrict (LinearMap.range_eq_top.2 hS) hF.closedComplemented_ker
    hF.finite_ker hd hz
  refine ⟨e, mem_levelSetChartModel_source _ _ _ _ _ _,
    levelSetChartModel_apply_self _ _ _ _ _ _, mem_levelSetChartModel_target _ _ _ _ _ _, ?_⟩
  let g : (boundaryDbarL hp id Λ).ker → boundarySubmodule hp id Λ := fun k ↦
    (levelSetChart hstrict (LinearMap.range_eq_top.2 hS) hF.closedComplemented_ker hz).symm k
      |>.1
  have hc : ContDiffAt ℝ 1 g 0 := contDiffAt_coe_levelSetChart_symm hstrict
    (hC'.contDiffAt (hU.mem_nhds h0)) (LinearMap.range_eq_top.2 hS) hF.closedComplemented_ker hz
  have he : (fun k ↦ (e.symm k).1) = fun k ↦
      ((levelSetChart hstrict (LinearMap.range_eq_top.2 hS) hF.closedComplemented_ker hz).symm
        (((boundaryDbarL hp id Λ).kerModelEquiv hF.finite_ker hd).symm k)).1 := by
    funext k
    exact congrArg Subtype.val (levelSetChartModel_symm_apply _ _ _ _ _ _ k)
  rw [he]
  let κ := (boundaryDbarL hp id Λ).kerModelEquiv hF.finite_ker hd
  have hc0 : ContDiffAt ℝ 1 g (κ.symm 0) := by simpa only [map_zero] using hc
  exact hc0.comp 0 κ.symm.contDiff.contDiffAt

/-- A genuine boundary-map chart transports the coordinate slice to the actual solution set.
Here `e` is an open partial homeomorphism onto the space of maps satisfying the nonlinear
boundary condition. Its `C¹` property and normalized derivative are explicit open inputs. -/
theorem exists_boundaryMap_moduliSlice (L : Set E)
    (e : OpenPartialHomeomorph (boundarySubmodule hp id Λ) (boundaryMapSet hp L))
    (h0 : 0 ∈ e.source)
    (hC : ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source)
    (hlin : HasFDerivAt (fun ξ ↦ (e ξ).1) (boundarySubmodule hp id Λ).subtypeL 0)
    (hF : (boundaryDbarL hp id Λ).IsFredholm)
    (hS : Function.Surjective (boundaryDbarL hp id Λ)) :
    ∃ χ : OpenPartialHomeomorph (boundaryMapSet hp L) (boundarySubmodule hp id Λ),
      e 0 ∈ χ.source ∧
      IsSliceChart χ ((boundaryDbarL hp id Λ).ker : Set (boundarySubmodule hp id Λ))
        (holomorphicBoundaryMapSet hp L) := by
  obtain ⟨ψ, hψ0, hψU, _, _, hψ⟩ :=
    exists_chartDbar_slice e.open_source h0 hC hlin hF hS
  refine ⟨e.symm.trans ψ, ⟨e.map_source h0, ?_⟩, isSliceChart_iff.2 ?_⟩
  · change e.symm (e 0) ∈ ψ.source
    rwa [e.left_inv h0]
  · intro u hu
    have h := (hψ.mem_iff hu.2)
    change dbarL u.1 = 0 ↔ ψ (e.symm u) ∈ (boundaryDbarL hp id Λ).ker
    change dbarL (e (e.symm u)).1 = 0 ↔ _ at h
    rwa [e.right_inv hu.1] at h

end JainFirst.DiscSobolev
