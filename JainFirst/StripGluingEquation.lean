module

public import JainFirst.StripGluingRepresentative
public import JainFirst.StripGluingQuasilinear
public import JainFirst.StripGluingOperator
public import JainFirst.StripGluingLp
import all JainFirst.StripGluingSobolev
import all JainFirst.StripGluingLp

/-!
# The coordinate strip equation and its defect

The continuous representative is extended to the plane by clamping the time coordinate.
It defines the nonlinear first-order equation on the actual completed strip domain. Its
value at zero is exactly the supplied equation residual, and on classical jets its value
is the classical coordinate equation. Thus the norm of the defect is the equation `Lᵖ`
norm, rather than a pointwise surrogate. Boundary-plane conditions and arbitrary chord-end
limits are preserved by completed corrections.

This is a coordinate equation. Global geometric boundary charts, uniform frame comparisons,
and smoothness of its weak zeros still require proofs.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (F₀ F₁ : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The continuous representative read on the plane, constant in time beyond each edge. -/
def planeRepresentativeL : Sobolev.W1p F₀ F₁ p →L[ℝ] (ℝ × ℝ →ᵇ V) :=
  (BoundedContinuousFunction.compContinuousCLM V ℝ
    ⟨fun z ↦ (z.1, projIcc 0 1 zero_le_one z.2),
      continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)⟩).comp
    (Sobolev.representativeL F₀ F₁ p)

/-- On the plane the representative agrees almost everywhere with the jet's value. -/
theorem planeRepresentativeL_ae (hp : 2 < p) (hpt : p ≠ ∞)
    (x : Sobolev.W1p F₀ F₁ p) :
    (fun z ↦ (x.1 z).1) =ᵐ[stripMeasure] planeRepresentativeL F₀ F₁ p x :=
  Sobolev.representativeL_ae hp hpt x

/-- Completed increments preserve fixed lower and upper boundary planes. -/
theorem add_planeRepresentativeL_boundary (hp : 2 < p) (hpt : p ≠ ∞)
    (hF₀ : IsClosed (F₀ : Set V)) (hF₁ : IsClosed (F₁ : Set V))
    {w : ℝ × ℝ → V} (hw₀ : ∀ s, w (s, 0) ∈ F₀) (hw₁ : ∀ s, w (s, 1) ∈ F₁)
    (x : Sobolev.W1p F₀ F₁ p) :
    (∀ s, w (s, 0) + planeRepresentativeL F₀ F₁ p x (s, 0) ∈ F₀) ∧
      ∀ s, w (s, 1) + planeRepresentativeL F₀ F₁ p x (s, 1) ∈ F₁ := by
  constructor
  · intro s
    apply F₀.add_mem (hw₀ s)
    change Sobolev.representativeL F₀ F₁ p x (s, projIcc 0 1 zero_le_one 0) ∈ F₀
    have heq : projIcc 0 1 zero_le_one 0 = (0 : unitInterval) := Subtype.ext (by simp)
    rw [heq]
    exact Sobolev.representativeL_zero_mem hp hpt hF₀ x s
  · intro s
    apply F₁.add_mem (hw₁ s)
    change Sobolev.representativeL F₀ F₁ p x (s, projIcc 0 1 zero_le_one 1) ∈ F₁
    have heq : projIcc 0 1 zero_le_one 1 = (1 : unitInterval) := Subtype.ext (by simp)
    rw [heq]
    exact Sobolev.representativeL_one_mem hp hpt hF₁ x s

/-- Completed corrections preserve an arbitrary chord-end limit after subtraction of the
chord. The filter can describe either end and includes uniformity in the time coordinate. -/
theorem add_planeRepresentativeL_preserves_end (hp : 2 < p) (hpt : p ≠ ∞)
    (x : Sobolev.W1p F₀ F₁ p) {ℓ : Filter (ℝ × ℝ)}
    (hℓ : Tendsto Prod.fst ℓ (cocompact ℝ)) {w : ℝ × ℝ → V} {chord : ℝ → V}
    (hw : Tendsto (fun z ↦ w z - chord z.2) ℓ (𝓝 0)) :
    Tendsto (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z - chord z.2) ℓ (𝓝 0) := by
  have hr : Tendsto (planeRepresentativeL F₀ F₁ p x) ℓ (𝓝 0) :=
    (Sobolev.tendsto_representativeL_ends hp hpt x).comp
      (tendsto_comap_iff.mpr hℓ)
  convert hw.add hr using 1
  · funext z
    abel
  · simp

variable {F₀ F₁ p}

/-- The classical coordinate first-order equation, allowing domain-dependent coefficients. -/
def coordinateOperator (A : ℝ × ℝ → V → V →L[ℝ] V) (G : ℝ × ℝ → V → V)
    (w : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  fderiv ℝ w z (1, 0) + A z (w z) (fderiv ℝ w z (0, 1)) + G z (w z)

/-- The coordinate strip equation near a base map, with its residual included in `Lᵖ`. -/
def stripEquation (A : ℝ × ℝ → V → V →L[ℝ] V) (G : ℝ × ℝ → V → V)
    (w b : ℝ × ℝ → V) (residual : StripEquationLp (V := V) p)
    (x : Sobolev.W1p F₀ F₁ p) : StripEquationLp (V := V) p :=
  residual + Nonlinear.quasilinearSection (planeRepresentativeL F₀ F₁ p) A G w b x

/-- The defect at the origin of the coordinate Sobolev equation is exactly its residual.
There are no differentiability or norm-comparison hypotheses in this identity. -/
@[simp] theorem stripEquation_zero (A : ℝ × ℝ → V → V →L[ℝ] V)
    (G : ℝ × ℝ → V → V) (w b : ℝ × ℝ → V) (residual : StripEquationLp (V := V) p) :
    stripEquation (F₀ := F₀) (F₁ := F₁) A G w b residual 0 = residual := by
  simp only [stripEquation, Nonlinear.quasilinearSection_zero, add_zero]

/-- On a classical correction jet, the Sobolev equation represents the full coordinate
equation, including the base residual. All coefficient and representation hypotheses are
listed explicitly. -/
theorem stripEquation_ae_coordinateOperator (hp : 2 < p) (hpt : p ≠ ∞)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {w ξ : ℝ × ℝ → V}
    (hA : Continuous (uncurry A)) (hG : Continuous (uncurry G))
    (hw : ContDiffOn ℝ 1 w (univ ×ˢ Icc (0 : ℝ) 1))
    (hξ : ContDiffOn ℝ 1 ξ (univ ×ˢ Icc (0 : ℝ) 1))
    (hb : AEStronglyMeasurable (fun z ↦ fderiv ℝ w z (0, 1)) stripMeasure)
    {B C : ℝ} {K L : ℝ≥0} (hbB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hAC : ∀ z y, ‖A z y‖ ≤ C) (hAL : ∀ z, LipschitzWith K (A z))
    (hGL : ∀ z, LipschitzWith L (G z))
    (residual : StripEquationLp (V := V) p)
    (hresidual : residual =ᵐ[stripMeasure] coordinateOperator A G w)
    (x : Sobolev.W1p F₀ F₁ p) (hx : x.1 =ᵐ[stripMeasure] jet ξ) :
    stripEquation A G w (fun z ↦ fderiv ℝ w z (0, 1)) residual x =ᵐ[stripMeasure]
      coordinateOperator A G (w + ξ) := by
  have hs := Nonlinear.quasilinearSection_ae_eq_of_ae_eq_jet
    (planeRepresentativeL_ae F₀ F₁ p hp hpt) hA hG
    (hw.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Icc)) hb
    hbB hAC hAL hGL hx
  have hopen : ∀ᵐ z ∂stripMeasure, z ∈ univ ×ˢ Ioo (0 : ℝ) 1 := by
    rw [stripMeasure_eq_openBand]
    exact ae_restrict_mem (isOpen_univ.prod isOpen_Ioo).measurableSet
  filter_upwards [hs, hresidual,
    Lp.coeFn_add residual (Nonlinear.quasilinearSection
      (planeRepresentativeL F₀ F₁ p) A G w (fun z ↦ fderiv ℝ w z (0, 1)) x), hopen]
    with z hz hr ha hzo
  change (residual + Nonlinear.quasilinearSection
    (planeRepresentativeL F₀ F₁ p) A G w (fun z ↦ fderiv ℝ w z (0, 1)) x) z = _
  rw [ha, Pi.add_apply, hr, hz]
  have hdw := ((hw.mono (prod_mono subset_rfl Ioo_subset_Icc_self)).differentiableOn
    (by norm_num) z hzo).differentiableAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hzo)
  have hdξ := ((hξ.mono (prod_mono subset_rfl Ioo_subset_Icc_self)).differentiableOn
    (by norm_num) z hzo).differentiableAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hzo)
  simp only [coordinateOperator, Pi.add_apply, fderiv_add hdw hdξ, add_apply]
  abel

end JainFirst.StripGluing
