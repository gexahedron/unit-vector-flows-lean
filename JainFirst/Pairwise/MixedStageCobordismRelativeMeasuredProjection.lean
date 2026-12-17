module

public import JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
public import JainFirst.Native.StripAnalysis.StripPlaneProjectionTails
import all JainFirst.Floer.Strip
import all JainFirst.Native.BlockF2TraceBound
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# From an original real trace idempotent to its measured orthogonal projector

The native quantitative projection is not an orthogonal projection in a
chosen Hilbert norm. Compose it with the fixed real measurement and use
injective columns from the limiting range. The true measured orthogonal
projector inherits the value and longitudinal derivative rate, without
claiming the original idempotent was orthogonal or that the change of
model was an isometry.
-/

public noncomputable section

open Filter Function Metric Module Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise

open Floer Native.StripAnalysis
open Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 160000

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

local notation "Pt" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b:max => (ite (b = true) (atTop : Filter ℝ) atBot)

/-- The measured *orthogonal* projector is smooth and has the exact
limiting range and first-jet decay of a certified native idempotent.
No fixed orthonormality of the premeasurement native model is needed. -/
theorem exists_mixedStageCobordismRelativeMeasuredProjectionTail
    (e : V ≃L[ℝ] W) (P : ℝ → V →L[ℝ] V) (Q : V →L[ℝ] V)
    (hP : ContDiff ℝ ∞ P) (hQ : ∀ x ∈ Q.range, Q x = x)
    (hRank : ∀ s, finrank ℝ (P s).range = finrank ℝ Q.range)
    (positive : Bool) {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0))
    {B : ℝ} (hB : 0 < B)
    (hEnd : ∀ᶠ s in tail positive, ‖P s - Q‖ + ‖deriv P s‖ ≤ B * ρ s) :
    let L := fun s ↦ (P s).range.map e.toLinearMap
    let L₀ := Q.range.map e.toLinearMap
    ContDiff ℝ ∞ (fun s ↦ (L s).starProjection) ∧
      ∃ C > (0 : ℝ), ∀ᶠ s in tail positive,
        ‖(L s).starProjection - L₀.starProjection‖ +
          ‖deriv (fun z ↦ (L z).starProjection) s‖ ≤ C * ρ s := by
  let L (s : ℝ) := (P s).range.map e.toLinearMap
  let L₀ := Q.range.map e.toLinearMap
  have hDim (s : ℝ) : finrank ℝ (L s) = finrank ℝ Q.range :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective (P s).range).finrank_eq.symm.trans (hRank s)
  have hSmooth : ContDiff ℝ ∞ (fun s ↦ (L s).starProjection) := by
    let b := finBasis ℝ V
    let q (s : ℝ) (i : Fin (finrank ℝ V)) := e (P s (b i))
    refine contDiff_starProjection_of_spanning L hDim q
      (fun i ↦ e.contDiff.comp (hP.clm_apply contDiff_const)) ?_
    intro s
    let A := e.toLinearMap.comp (P s).toLinearMap
    change Submodule.span ℝ (range (A ∘ b)) = _
    rw [range_comp]
    rw [← Submodule.map_span, b.span_eq, Submodule.map_top, LinearMap.range_comp]
  let T (z : Pt) := P z.1
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hStrip : ∀ᶠ s in tail positive, ∀ t ∈ Width, DifferentiableWithinAt ℝ T closedStrip (s, t) ∧
      ‖T (s, t) - Q‖ + ‖fderivWithin ℝ T closedStrip (s, t)‖ ≤ B * ρ s := by
    filter_upwards [hEnd] with s hs
    intro t ht
    have hD : HasFDerivAt T ((fderiv ℝ P s).comp F) (s, t) :=
      ((hP.differentiable (by simp) s).hasFDerivAt.comp (s, t) F.hasFDerivAt)
    refine ⟨hD.differentiableAt.differentiableWithinAt, ?_⟩
    have he := hD.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedStrip (s,t) ht)
    have hn : ‖(fderiv ℝ P s).comp F‖ ≤ ‖deriv P s‖ := by
      calc
        _ ≤ ‖fderiv ℝ P s‖ * ‖F‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ P s‖ * 1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
          (norm_nonneg (fderiv ℝ P s))
        _ = _ := by rw [mul_one, norm_deriv_eq_norm_fderiv]
    rw [he]
    exact (add_le_add le_rfl hn).trans hs
  let : NormedSpace ℝ Q.range := inferInstance
  let : FiniteDimensional ℝ Q.range := inferInstance
  let ι := Q.range.subtypeL
  let read (R : V →L[ℝ] V) : Q.range →L[ℝ] W := e.toContinuousLinearMap ∘L R ∘L ι
  let A := read ∘ T
  let A₀ := read Q
  have hRead : ContDiff ℝ ∞ read :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hAz : A₀ = e.toContinuousLinearMap ∘L ι := by
    apply ContinuousLinearMap.ext
    intro x
    change e (Q x.val) = e x.val
    rw [hQ _ x.property]
  have hInj : Injective A₀ := by
    rw [hAz]
    exact e.injective.comp Subtype.val_injective
  have hA₀ : A₀.range = L₀ := by
    rw [hAz, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    exact congrArg (fun S : Submodule ℝ V ↦ S.map e.toLinearMap) (Submodule.range_subtype Q.range)
  obtain ⟨C,hC,hA⟩ := exists_closedStrip_tail_C1_comp read (hRead.contDiffAt.of_le (by simp)) hρ hB hStrip
  have hTail : ∀ᶠ s in tail positive, ∀ t ∈ Width, DifferentiableWithinAt ℝ A closedStrip (s, t) ∧
      ‖A (s, t) - A₀‖ + ‖fderivWithin ℝ A closedStrip (s, t)‖ ≤ C * ρ s := by
    filter_upwards [hA, hStrip] with s hs hs'
    exact fun t ht ↦ ⟨(hRead.differentiable (by simp)).differentiableAt.comp_differentiableWithinAt
      (s,t) (hs' t ht).1, hs t ht⟩
  have h0 : (0 : ℝ) ∈ Width := ⟨le_rfl, zero_le_one⟩
  have hLim : Tendsto (fun s ↦ A (s, 0)) (tail positive) (𝓝 A₀) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hCr := hρ.const_mul C
    rw [mul_zero] at hCr
    filter_upwards [hA, hCr.eventually (Iio_mem_nhds hε)] with s hs hsmall
    rw [dist_eq_norm]
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs _ h0)).trans_lt hsmall
  have hNear : ∀ᶠ s in tail positive, Injective (A (s, 0)) :=
    hLim.eventually (isOpen_cobordismFixedBoundary_injectiveOperator.mem_nhds hInj)
  have hRange : ∀ᶠ s in tail positive, L s = (A (s,0)).range := by
    filter_upwards [hNear] with s hs
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩
      exact ⟨P s x.val, ⟨x.val,rfl⟩, rfl⟩
    · exact (LinearMap.finrank_range_of_inj hs).trans (hDim s).symm
  obtain ⟨N,hN,hEst⟩ := exists_stripPlaneProjection_tail_C1 A A₀ hInj positive hρ hC hTail 0 h0 L hRange
  have hProj := congrArg (fun S : Submodule ℝ W ↦ S.starProjection) hA₀
  exact ⟨hSmooth,N,hN,by simpa only [hProj] using hEst⟩

end JainFirst.Pairwise
