module

public import JainFirst.Floer.Cards.ClassInvariantEnds
public import JainFirst.Floer.Cards.ClassInvariantAsymptotics
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics

/-!
# The remaining compressed-germ input for an actual change of end charts

This file specializes the Schwarz-reflection asymptotic theorem to the actual inverse-chart
map of two `StripLikeEnd`s. The strip-range hypothesis is discharged from the source fields.
The compressed half-disc map and its stated properties remain explicit open inputs; this
conditional result does not prove `FloerGeometry.ClassInvariant`.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer.StripLikeEnd

variable {n : ℕ} {d e : PolygonDomain n} {i : Fin (n + 1)}

/-- For an actual positive end transition, a continuous injective holomorphic compressed
half-disc map gives both requested uniform asymptotics. Every hypothesis about that
compressed map is displayed; no such map is constructed by this theorem. -/
theorem exists_tendstoUniformlyOn_translation_of_compressed
    (a : StripLikeEnd d i) (b : StripLikeEnd e i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) (hi : i ≠ 0)
    {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hzero : H 0 = 0)
    (hcont : ContinuousOn H (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}))
    (hholo : DifferentiableOn ℂ H (ball 0 r ∩ {z : ℂ | 0 < z.im}))
    (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (H z).im = 0)
    (hupper : MapsTo H (ball 0 r ∩ {z : ℂ | 0 < z.im}) {z : ℂ | 0 < z.im})
    (hinj : InjOn H (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}))
    (hexp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      H (stripExp s t) =
        -Complex.exp (-(Real.pi : ℂ) * a.closedComplexTransition b f (stripPoint s t))) :
    ∃ c : ℝ,
      TendstoUniformlyOn (fun s t ↦ (a.closedComplexTransition b f (stripPoint s t)).re - s)
        (fun _ ↦ c) atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ (a.closedComplexTransition b f (stripPoint s t)).im - t)
        (fun _ ↦ 0) atTop (Icc 0 1) := by
  apply exists_tendstoUniformlyOn_strip_translation hr hzero hcont hholo hreal hupper hinj hexp
  have hb : ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1,
      (a.closedTransition b f (s, t)).2 ∈ Icc 0 1 := by
    filter_upwards [a.eventually_closedTransition_spec b f hf] with s hs t ht
    exact (hs t ht).1.2
  simpa [endFilter, hi, stripPoint, closedComplexTransition,
    Complex.equivRealProdCLM_symm_apply] using hb

end JainFirst.Floer.StripLikeEnd
