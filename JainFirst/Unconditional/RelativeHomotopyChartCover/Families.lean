module

public import JainFirst.Unconditional.RelativeHomotopyChartCover.Charts

/-!
# One countable chart family for the fixed required problems

The problem index is fixed before the extraction. Each problem keeps its
own native carrier, perturbation space, section, state spaces and full
physical-map readout. In particular, a compact problem may use one Hilbert
parameter while a moving problem uses the original pair of parameters.

The countable union is taken only over these retained problems. It does
not quantify over new choices of continuation families, weights or ends.
Every selected chart is tagged by its original problem, and every native
point is represented by a chart carrying that same tag.
-/

@[expose] public noncomputable section

open Set

namespace JainFirst.Unconditional.RelativeHomotopyChartCover

set_option autoImplicit false

variable {K : Type*} [Countable K]
  (Native Parameter Maps : K → Type*)
  [∀ k, TopologicalSpace (Native k)] [∀ k, TopologicalSpace (Parameter k)]
  (time : ∀ k, Native k → ℝ)
  (parameter : ∀ k, Native k → Parameter k)
  (physicalMap : ∀ k, Native k → Maps k)
  [∀ k, SecondCountableTopology (PositiveNativeCarrier (time k))]
  (ChartIndex : K → Type*)
  (State Target : ∀ k, ChartIndex k → Type*)
  [∀ k j, TopologicalSpace (State k j)] [∀ k j, Zero (Target k j)]
  (charts : ∀ k j, JointZeroChart (State := State k j) (Target := Target k j)
    (time k) (parameter k) (physicalMap k))

/-- A countable collection of already retained problems admits one
countable collection of its original local positive-neck charts. The
problem tag is retained in each representation, as are the exact native
map, geometric parameter and full relative perturbation parameter. -/
theorem exists_countable_requiredProblem_zero_cover
    (hLocal : ∀ k z, 0 < time k z → ∃ j, z ∈ (charts k j).nativeDomain) :
    ∃ J : Set (Sigma ChartIndex), J.Countable ∧
      ∀ k z (hz : 0 < time k z), ∃ j,
        (⟨k, j⟩ : Sigma ChartIndex) ∈ J ∧
        ∃ q : (charts k j).PositiveSourceZero,
          ((charts k j).positiveHomeomorph q).val =
            (⟨z, hz⟩ : PositiveNativeCarrier (time k)) ∧
          time k z = q.val.1.2 ∧
          parameter k z = q.val.2 ∧
          physicalMap k z = (charts k j).physicalMap q.val := by
  choose J hJ hCovered using
    (fun k ↦ exists_countable_positiveChart_zero_cover
      (time k) (parameter k) (physicalMap k) (State k) (Target k) (charts k) (hLocal k))
  letI : ∀ k, Countable (J k) := fun k ↦ (hJ k).to_subtype
  let selected : (Σ k, J k) → Sigma ChartIndex :=
    fun q ↦ ⟨q.1, q.2.val⟩
  refine ⟨range selected, countable_range selected, ?_⟩
  intro k z hz
  obtain ⟨j, hj, hq⟩ := hCovered k z hz
  exact ⟨j, ⟨⟨k, ⟨j, hj⟩⟩, rfl⟩, hq⟩

/-- The same countable family also covers by the original native open
domains. The conclusion retains the required problem index and does
not replace it by an equivalent or independently selected family. -/
theorem exists_countable_requiredProblem_chart_cover
    (hLocal : ∀ k z, 0 < time k z → ∃ j, z ∈ (charts k j).nativeDomain) :
    ∃ J : Set (Sigma ChartIndex), J.Countable ∧
      ∀ k z, 0 < time k z → ∃ j,
        (⟨k, j⟩ : Sigma ChartIndex) ∈ J ∧ z ∈ (charts k j).nativeDomain := by
  obtain ⟨J, hJ, hCover⟩ := exists_countable_requiredProblem_zero_cover
    Native Parameter Maps time parameter physicalMap ChartIndex State Target charts hLocal
  refine ⟨J, hJ, ?_⟩
  intro k z hz
  obtain ⟨j, hj, q, hq, _⟩ := hCover k z hz
  refine ⟨j, hj, ?_⟩
  have hm := ((charts k j).positiveHomeomorph q).property
  change (((charts k j).positiveHomeomorph q).val).val ∈ (charts k j).nativeDomain at hm
  simpa only [hq] using hm

end JainFirst.Unconditional.RelativeHomotopyChartCover
