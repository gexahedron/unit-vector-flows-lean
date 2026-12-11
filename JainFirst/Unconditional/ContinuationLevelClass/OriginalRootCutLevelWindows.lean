module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCoefficientCutStateGeometry


/-! Full original root cuts remain in fixed longitudinal level windows.
The support estimate and original anchor limits give a common finite
window containing every root cut. This is the geometric input for
transferring original neck readings to the final continuous complement. -/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology BigOperators

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 StripCompactness ContinuationBubbles StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M Wret ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Wret] [NormedSpace ℝ Wret]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lo hi : Set M} {loRoot hiRoot : ι → Set M} {lower upper : CI → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {data : ι → ContinuationData form} {site : ι → R2}
  {filled : ι → M} {K' : ι → Set M}
  {δ₀ δ : ℝ} {NSeed N L₀ : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ NSeed} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P₀}
  {Q : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P}
  {R : FrozenPayloadTrimmedPackingRetains Q₀ Q}
  {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}


/-- A finite family of vanishing physical supports with convergent
translated centers fits in one fixed family of longitudinal windows.
The cuts are arbitrary sets here; their full support bound is explicit. -/
theorem finite_physical_cuts_inside_level_windows
    {J : Type} [Fintype J] (family : Set J)
    (center : J → ℕ → ℂ) (shift : J → ℕ → ℝ) (point : J → ℂ)
    (width : J → ℕ → ℝ) (cut : J → ℕ → Set ℂ)
    (hCenter : ∀ j ∈ family,Tendsto
      (fun n ↦ center j n-(shift j n:ℂ)) atTop (𝓝 (point j)))
    (hWidth : ∀ j ∈ family,Tendsto (width j) atTop (𝓝 0))
    (hSupport : ∀ᶠ n in atTop,∀ j ∈ family,∀ z ∈ cut j n,
      dist z (center j n) ≤ width j n) :
    ∃ R₀ > (0:ℝ),∀ R ≥ R₀,∀ᶠ n in atTop,∀ j ∈ family,
      ∀ z ∈ cut j n,|z.re-shift j n| < R := by
  classical
  let bound : ℝ := 3+∑ j,‖point j‖
  have hBound : 0 < bound := by
    have hSum : (0:ℝ) ≤ ∑ j,‖point j‖ :=
      Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
    dsimp only [bound]
    linarith
  refine ⟨bound,hBound,?_⟩
  intro R hR
  refine Filter.eventually_all.2 fun j ↦ ?_
  by_cases hj : j ∈ family
  · have hC := (hCenter j hj).norm.eventually
      (Iio_mem_nhds (show ‖point j‖ < ‖point j‖+1 by linarith))
    have hW := (hWidth j hj).eventually
      (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
    filter_upwards [hC,hW,hSupport] with n hc hw hs _ z hz
    have hDist : ‖z-center j n‖ ≤ width j n := by
      simpa only [dist_eq_norm] using hs j hj z hz
    have hRe : |z.re-shift j n| ≤ ‖z-(shift j n:ℂ)‖ := by
      simpa only [Complex.sub_re,Complex.ofReal_re] using
        Complex.abs_re_le_norm (z-(shift j n:ℂ))
    have hTriangle := norm_add_le (z-center j n) (center j n-(shift j n:ℂ))
    have hSumId : (z-center j n)+(center j n-(shift j n:ℂ)) =
        z-(shift j n:ℂ) := by abel
    rw [hSumId] at hTriangle
    have hEstimate := hRe.trans
      (hTriangle.trans (add_le_add hDist (le_refl ‖center j n-(shift j n:ℂ)‖)))
    have hPoint : ‖point j‖ ≤ ∑ k,‖point k‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    dsimp only [bound] at hR
    linarith
  · exact Eventually.of_forall fun _ hFalse ↦ (hj hFalse).elim

namespace CoefficientForestCutState

variable {actual : FrozenPayloadPackingActualMaps level a R}
  {T : OriginalRescaledMatchedBubbleTrees P
    (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩)}
  {hLo : ∀ r,loRoot r ⊆ lo} {hHi : ∀ r,hiRoot r ⊆ hi}
  {hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo}
  {hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi}
  {σ : ℕ → ℕ}
  (S : CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi
    Finset.univ σ)

/-- Once all original nodes are processed, every full exposed root cut
lies in a fixed window about its own original selected level center.
No replacement level, additional localization, or end estimate is used. -/
theorem root_cuts_inside_original_level_windows :
    ∃ R₀ > (0:ℝ),∀ Rwin ≥ R₀,∀ᶠ n in atTop,
      ∀ j,T.forest.parent j = none →
      ∀ z ∈ originalForestPhysicalCut actual σ S.radius j n,
        |z.re-a (level (Q.root j)) (R.select (σ n))| < Rwin := by
  classical
  have hFront (j : Fin N) (hj : T.forest.parent j = none) :
      j ∈ (Finset.univ : Finset (Fin N)) ∧
        ∀ parent,T.forest.IsParent parent j →
          parent ∉ (Finset.univ : Finset (Fin N)) := by
    refine ⟨Finset.mem_univ _,?_⟩
    intro parent ⟨q,hq⟩
    rw [hj] at hq
    cases hq
  apply finite_physical_cuts_inside_level_windows
    {j | T.forest.parent j = none}
    (fun j n ↦ P.center j (σ n))
    (fun j n ↦ a (level (Q.root j)) (R.select (σ n)))
    (fun j ↦ Complex.equivRealProdCLM.symm (site (Q.root j)))
    (fun j n ↦ (2*S.radius j n)*|P.scale j (σ n)|)
    (originalForestPhysicalCut actual σ S.radius)
  · intro j _hj
    simpa only [Function.comp_apply] using
      (actual.shapes.anchors.anchor j).1.comp S.clock_strict.tendsto_atTop
  · intro j hj
    simpa only [mul_zero,mul_assoc] using
      (S.physical_small j (hFront j hj)).const_mul 2
  · filter_upwards [S.support] with n hn j hj z hz
    exact hn j (hFront j hj) z hz

end CoefficientForestCutState
end JainFirst.Unconditional.ContinuationLevelClass

#print axioms JainFirst.Unconditional.ContinuationLevelClass.finite_physical_cuts_inside_level_windows
#print axioms JainFirst.Unconditional.ContinuationLevelClass.CoefficientForestCutState.root_cuts_inside_original_level_windows
