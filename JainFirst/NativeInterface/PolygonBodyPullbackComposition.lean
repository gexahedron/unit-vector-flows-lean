module

public import JainFirst.NativeInterface.PolygonCompactJetPullback

/-! Almost-everywhere composition through the actual compact chart and its
inverse, before any choice of local fibre frame. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization

set_option backward.isDefEq.respectTransparency false

/-- Compose two localized pullbacks using measure domination for the
second substitution and pointwise inverse equations only on the measured window. -/
theorem localizedPullback_comp_ae {X Y E F G : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Zero F] [Zero G] {μ : Measure X} {ν : Measure Y} {U : Set X} {W : Set Y}
    {g : X → Y} {f : Y → X}
    (hW : MeasurableSet W) (hQ : QuasiMeasurePreserving f (ν.restrict W) μ)
    (hf : MapsTo f W U) (hg : EqOn (g ∘ f) id W)
    {x : Y → E} {y : X → F} {z : Y → G}
    {A : X → E → F} {B : Y → F → G}
    (hy : y =ᵐ[μ] U.indicator (fun q ↦ A q (x (g q))))
    (hz : z =ᵐ[ν] W.indicator (fun p ↦ B p (y (f p)))) :
    z =ᵐ[ν] W.indicator (fun p ↦ B p (A (f p) (x p))) := by
  have hOn : (fun p ↦ B p (y (f p))) =ᵐ[ν.restrict W]
      fun p ↦ B p (A (f p) (x p)) := by
    filter_upwards [hQ.tendsto_ae.eventually hy, ae_restrict_mem hW] with p hp hpW
    change y (f p) = U.indicator (fun q ↦ A q (x (g q))) (f p) at hp
    rw [indicator_of_mem (hf hpW), show g (f p) = p from hg hpW] at hp
    exact congrArg (B p) hp
  exact hz.trans ((ae_eq_restrict_iff_indicator_ae_eq₀ hW.nullMeasurableSet).1 hOn)

variable {X Y V Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {μ : Measure X} {ν : Measure Y} {U : Set X} {W : Set Y}
  {g : X → Y} {f : Y → X}

/-- For a weighted source section the factors of the original source
weight cancel exactly in the physical value slot of the localized composition. -/
theorem weightedValue_localizedPullback_comp_ae
    (hW : MeasurableSet W) (hQ : QuasiMeasurePreserving f (ν.restrict W) μ)
    (hf : MapsTo f W U) (hg : EqOn (g ∘ f) id W)
    {weight : Y → ℝ} (hweight : ∀ p ∈ W, weight p ≠ 0)
    {x : Y → V} {y : X → Z} {z : Y → V}
    {A : X → V →L[ℝ] Z} {B : X → Z →L[ℝ] V}
    (hy : y =ᵐ[μ] U.indicator (fun q ↦ (weight (g q))⁻¹ • A q (x (g q))))
    (hz : z =ᵐ[ν] W.indicator (fun p ↦ weight p • B (f p) (y (f p)))) :
    z =ᵐ[ν] W.indicator (fun p ↦ B (f p) (A (f p) (x p))) := by
  have h := localizedPullback_comp_ae hW hQ hf hg
    (A := fun q v ↦ (weight (g q))⁻¹ • A q v)
    (B := fun p v ↦ weight p • B (f p) v) hy hz
  filter_upwards [h] with p hp
  by_cases hpW : p ∈ W
  · rw [indicator_of_mem hpW] at hp ⊢
    rw [show g (f p) = p from hg hpW, map_smul, smul_smul,
      mul_inv_cancel₀ (hweight p hpW), one_smul] at hp
    exact hp
  · simpa only [indicator_of_notMem hpW] using hp

end JainFirst.NativeInterface.PolygonBodyLocalization
