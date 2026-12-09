module

public import JainFirst.Floer.AffineMarginCompactCuts
public import JainFirst.Floer.AffineMarginHamiltonianFamily

/-! Eventual exact agreement of the prepared Hamiltonians on every compact component set. -/

public noncomputable section

open Complex Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer

variable {p c : ℕ} {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The same additive family gives eventual exact pullbacks on all compact
sets of either fixed component as the positive scale tends to zero. -/
theorem exists_marginSewnHamiltonianFamily_compactAgreement (d : Domain p) (e : Domain c) (a : Fin p)
    {hp : 1 ≤ p} (hc : 1 ≤ c) (P : Fin (p + 1) → StripData form) (Q : Fin (c + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (hpair : Q 0 = P a.succ) :
    ∃ (R : AffineEndRadii d hp) (C : AffineEndRadii e hc),
      (∀ K : Set ℂ, IsCompact K → K ⊆ d.surface → ∀ᶠ r in 𝓝 (0 : ℝ), ∀ (_ : 0 < r),
        ∀ z ∈ K, ∀ (x : M) (v : ℂ),
          marginSewnHamiltonianFamily d e a hc R C P Q J hJ r ((outputFrame d).toFun z) x
            (fderivWithin ℝ (outputFrame d).toFun closedDisc z v) = (R.polygonData P J hJ).hamiltonianForm z x v) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ e.surface → ∀ᶠ r in 𝓝 (0 : ℝ), ∀ hr : 0 < r,
        ∀ z ∈ K, ∀ (x : M) (v : ℂ),
          marginSewnHamiltonianFamily d e a hc R C P Q J hJ r ((childGauge d e a hc r hr).toFun z) x
            (fderivWithin ℝ (childGauge d e a hc r hr).toFun closedDisc z v) = (C.polygonData Q J hJ).hamiltonianForm z x v) := by
  obtain ⟨R,C,hExact⟩ := exists_marginSewnHamiltonianFamily d e a hc P Q J hJ hpair (hp := hp)
  have hsmall := Iio_mem_nhds (marginHamiltonianScale_pos d a)
  refine ⟨R,C,?_,?_⟩
  · intro K hK hKD
    filter_upwards [eventually_compact_subset_parentCutWithMargin d a hK hKD, hsmall] with r hCut hs hr z hz x v
    exact (hExact r hr hs).1 z (hCut hz) x v
  · intro K hK hKD
    filter_upwards [eventually_compact_subset_childCut d e a hc hK hKD, hsmall] with r hCut hs hr z hz x v
    exact (hExact r hr hs).2 z (hCut hr hz) x v

end JainFirst.NativeInterface.V2.MarkedAffineSplice
