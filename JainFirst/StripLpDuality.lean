module

public import TauCeti.MeasureTheory.Function.Lp.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Finite-dimensional covector representatives of the dual of Lᵖ

Scalar Lᵖ/Lᑫ duality from the pinned Tau Ceti library is applied to the coordinates
of a finite-dimensional real normed space. This gives an actual Lᑫ field of covectors,
without choosing an inner product or changing the target norm. Continuity of a
cokernel representative is an additional elliptic conclusion, proved separately.
-/

public noncomputable section

open MeasureTheory Module Set
open scoped ENNReal

namespace JainFirst.UREG

variable {S V : Type*} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- Every continuous functional on finite-dimensional-vector-valued `Lᵖ` is integration
against a covector field in `Lᑫ`, for conjugate exponents `1 < p, q < ∞`. -/
theorem exists_memLp_dual_representative (hp : 1 < p) (hpt : p ≠ ∞)
    (ℓ : Lp V p μ →L[ℝ] ℝ) :
    ∃ η : S → V →L[ℝ] ℝ, MemLp η q μ ∧
      ∀ f : Lp V p μ, ℓ f = ∫ z, η z (f z) ∂μ := by
  classical
  let b := Module.finBasis ℝ V
  let r (i : Fin (finrank ℝ V)) : V →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let e (i : Fin (finrank ℝ V)) : ℝ →L[ℝ] V :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  choose g hg using fun i ↦ Lp.toDual_surjective (𝕜 := ℝ) (μ := μ) (p := q) hp hpt
    (ℓ.comp ((e i).compLpL p μ))
  have hgi (i : Fin (finrank ℝ V)) (f : Lp ℝ p μ) :
      ℓ ((e i).compLpL p μ f) = ∫ z, g i z * f z ∂μ := by
    rw [← Lp.toDual_apply]
    exact congrArg (fun L : (Lp ℝ p μ →L[ℝ] ℝ) ↦ L f) (hg i).symm
  let η : S → V →L[ℝ] ℝ := fun z ↦ ∑ i, g i z • r i
  have hη : MemLp η q μ := by
    refine memLp_finsetSum Finset.univ (f := fun i z ↦ g i z • r i) fun i _ ↦ ?_
    simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      Function.comp_def] using
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (r i)).comp_memLp' (Lp.memLp (g i))
  refine ⟨η, hη, fun f ↦ ?_⟩
  have hsplit : f = ∑ i, (e i).compLpL p μ ((r i).compLpL p μ f) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i ↦ (e i).compLpL p μ ((r i).compLpL p μ f)),
      ae_all_iff.2 fun i ↦ (e i).coeFn_compLpL ((r i).compLpL p μ f),
      ae_all_iff.2 fun i ↦ (r i).coeFn_compLpL f] with z hz he hr
    rw [hz]
    simp [he, hr, e, r]
  have hint (i : Fin (finrank ℝ V)) : Integrable (fun z ↦ g i z * r i (f z)) μ :=
    (Lp.memLp (g i)).integrable_mul ((r i).comp_memLp' (Lp.memLp f))
  calc
    ℓ f = ∑ i, ℓ ((e i).compLpL p μ ((r i).compLpL p μ f)) := by
      conv_lhs => rw [hsplit]
      exact map_sum ℓ _ _
    _ = ∑ i, ∫ z, g i z * r i (f z) ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hgi]
      exact integral_congr_ae (((r i).coeFn_compLpL f).mono fun z hz ↦ by
        simpa only using congrArg (fun a ↦ g i z * a) hz)
    _ = ∫ z, ∑ i, g i z * r i (f z) ∂μ :=
      (integral_finsetSum _ fun i _ ↦ hint i).symm
    _ = ∫ z, η z (f z) ∂μ := by
      congr 1
      funext z
      simp [η]

end JainFirst.UREG
