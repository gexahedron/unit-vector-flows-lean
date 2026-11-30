module

public import JainFirst.Floer.V4.PolygonCharts.AffineEndPartition
public import JainFirst.Analysis.FiniteCompactPartition

/-! Refinement of the actual compact polygon body by finitely many local charts. -/

public noncomputable section

open Finset Function Set
open scoped BigOperators ContDiff

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- Every open local-chart cover of the actual compact body gives finitely
many smooth read/write weights, together with the original end weights.
Their products sum exactly to one on the original punctured surface. -/
theorem exists_bodyPatch_partition {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ d.surface ∧
      ∀ (ι : Type) (U : ι → Set ℂ), (∀ i, IsOpen (U i)) → (K ⊆ ⋃ i, U i) →
        ∃ (F : Finset ι) (ρ η : F → ℂ → ℝ),
          (∀ j, ContDiff ℝ ∞ (ρ j) ∧ range (ρ j) ⊆ Icc 0 1 ∧ tsupport (ρ j) ⊆ U j) ∧
          (∀ j, ContDiff ℝ ∞ (η j) ∧ range (η j) ⊆ Icc 0 1 ∧
            HasCompactSupport (η j) ∧ tsupport (η j) ⊆ U j) ∧
          (∀ j z, z ∈ d.surface →
            η j z * (R.bodyCutoff cutoff z * ρ j z) = R.bodyCutoff cutoff z * ρ j z) ∧
          ∀ z ∈ d.surface,
            (∑ j, η j z * (R.bodyCutoff cutoff z * ρ j z)) +
              ∑ i, R.endCutoff (cutoff - 1) i z * R.endCutoff cutoff i z = 1 := by
  obtain ⟨K, hK, hKd, hSupport⟩ := R.exists_compact_bodyCutoff hcutoff
  refine ⟨K, hK, hKd, fun ι U hU hCover ↦ ?_⟩
  obtain ⟨F, ρ, η, hρ, hη, hSum, hGuard⟩ :=
    JainFirst.Analysis.exists_finite_guarded_compact_partition hK U hU hCover
  have hGuard' (j : F) (z : ℂ) (hz : z ∈ d.surface) :
      η j z * (R.bodyCutoff cutoff z * ρ j z) = R.bodyCutoff cutoff z * ρ j z := by
    by_cases hBody : R.bodyCutoff cutoff z = 0
    · simp only [hBody, zero_mul, mul_zero]
    · rw [mul_left_comm, hGuard j z (hSupport z hz hBody)]
  refine ⟨F, ρ, η, hρ, hη, hGuard', fun z hz ↦ ?_⟩
  have hBodySum : (∑ j, η j z * (R.bodyCutoff cutoff z * ρ j z)) =
      R.bodyCutoff cutoff z := by
    simp only [hGuard' _ z hz, ← Finset.mul_sum]
    by_cases hBody : R.bodyCutoff cutoff z = 0
    · simp only [hBody, zero_mul]
    · rw [hSum z (hSupport z hz hBody), mul_one]
  rw [hBodySum]
  simpa only [R.bodyCutoff_guard_mul hcutoff hz] using R.guarded_partition hcutoff hz

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii
