module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableAlternative
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableAffine
public import JainFirst.StripBubble2Separation
import all JainFirst.StripBubble2Separation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The fixed compact test of a boundary comparable window can avoid
any given finite set of old collapse points. The exterior real annulus
need not be free of all those points. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StableExtraction StripCompactness
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7700000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

theorem comparable_boundary_affine_fixed_window_extracts_smaller_or_disc
    (hω : form.IsSymplectic) (hJ : form.Tames J) {j : N → M}
    (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    {e : M → W} (he : IsSmoothEmbedding I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    {Z : Set ℂ} (hZ : Z.Finite) (hZP : Z ⊆ HP)
    {u : ℕ → ℂ → M} {O : ℕ → Set ℂ} (hOpen : ∀ n, IsOpen (O n))
    (hSmooth : ∀ n, ContMDiffOn IC I ∞ (u n) (HP ∩ O n))
    (hConf : ∀ n, MapsTo (u n) (HP ∩ O n) K)
    (hCR : ∀ n z, z ∈ HP ∩ O n → mfderivWithin IC I (u n) HP z Complex.I =
      J (u n z) (mfderivWithin IC I (u n) HP z (1 : ℂ)))
    (hTrace : ∀ n z, z ∈ O n → z.im = 0 → u n z ∈ range j)
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hc : ∀ n, (c n).im = 0)
    (hd : ∀ n, 0 < d n)
    (hExhaust : ∀ T : Set ℂ, IsCompact T → T ⊆ HP \ Z →
      ∀ᶠ n in atTop, MapsTo (planeRescale (c n) (d n)) T (O n))
    {g : ℕ → ℂ → ℝ} {B : ℝ} (hg : ∀ n, Integrable (g n)) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hB : ∀ᶠ n in atTop, ∫ z,g n z ≤ B)
    (hRead : ∀ n, EqOn (g n) (boundaryAreaDensity form (u n) HP) (HP ∩ O n))
    {Q : Set ℂ} (hQ : IsCompact Q) (hAvoid : Q ⊆ HP \ Z)
    {δ : ℝ} (hδ : 0 < δ)
    (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in affineFootprint (c n) (d n) Q,g n z) :
    (∃ ε > 0, ∃ (σ : ℕ → ℕ) (q : ℂ) (y : ℕ → ℂ) (r : ℕ → ℝ),
      StrictMono σ ∧ q ∈ HP \ Z ∧ (∀ n, y n ∈ HP \ Z) ∧ Tendsto y atTop (𝓝 q) ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, affineFootprint (c (σ n)) (d (σ n)) (HP ∩ closedBall (y n) (r n/2)) ⊆ O (σ n) ∧
        ε ≤ ∫ z in affineFootprint (c (σ n)) (d (σ n)) (HP ∩ closedBall (y n) (r n/2)),g (σ n) z) ∨
    (∃ (σ : ℕ → ℕ) (w : ℂ → M) (D : Floer.HolomorphicDisc I (range j) J),
      StrictMono σ ∧ ContMDiffOn IC I ∞ w HP ∧ MapsTo w HP K ∧
      (∀ z ∈ HP, mfderivWithin IC I w HP z Complex.I =
        J (w z) (mfderivWithin IC I w HP z (1 : ℂ))) ∧
      (∀ z, z.im = 0 → w z ∈ range j) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n) ∘ planeRescale (c (σ n)) (d (σ n)))
        (e ∘ w) atTop (HP \ Z) ∧
      (∀ z ∈ HP, D.val ((z-Complex.I)/(z+Complex.I)) = w z) ∧
      D.val.Nonconstant ∧ δ ≤ D.val.area form ∧ D.val.area form ≤ B ∧
      MapsTo D.val (closedBall 0 1) K ∧
      (∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt I p ∘ u (σ n) ∘ planeRescale (c (σ n)) (d (σ n))) HP)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ w) HP) atTop
        ((HP \ Z) ∩ w ⁻¹' (extChartAt I p).source)) ∧
      IntegrableOn (boundaryAreaDensity form w HP) HP ∧
      D.val.area form = ∫ z in HP,boundaryAreaDensity form w HP z) := by
  let A (n : ℕ) := planeRescale (c n) (d n)
  let V (n : ℕ) := A n ⁻¹' O n
  let w (n : ℕ) := u n ∘ A n
  let a (n : ℕ) (z : ℂ) := (d n)^2 * g n (A n z)
  have hData (n : ℕ) := boundary_comparable_affine_window_data (form := form)
    (hOpen n) (hSmooth n) (hCR n) (hTrace n) (hConf n) (hc n) (hd n)
  have hHP : MeasurableSet HP := (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have hIm (n : ℕ) (z : ℂ) : (A n z).im = d n*z.im := by
    simp only [A,planeRescale,add_im,Complex.smul_im,hc,zero_add,smul_eq_mul]
  have hAHP (n : ℕ) : MapsTo (A n) HP HP := fun z hz ↦ by
    change 0 ≤ (A n z).im
    rw [hIm]
    exact mul_nonneg (hd n).le hz
  have hRead' (n : ℕ) : EqOn (a n) (boundaryAreaDensity form (w n) HP) (HP ∩ V n) := by
    intro z hz
    change (d n)^2 * g n (A n z) = boundaryAreaDensity form (w n) HP z
    rw [hRead n ⟨hAHP n hz.1,hz.2⟩]
    exact ((hData n).2.2.2.2.2 hz).symm
  have ha (n : ℕ) : IntegrableOn (a n) HP := by
    have hAdd := (measurePreserving_add_left (volume : Measure ℂ) (c n)).integrable_comp_of_integrable (hg n)
    have hS := hAdd.comp_smul (hd n).ne'
    exact (hS.const_mul ((d n)^2)).integrableOn
  have ha₀ (n : ℕ) : 0 ≤ᵐ[volume.restrict HP] a n :=
    Eventually.of_forall fun z ↦ mul_nonneg (sq_nonneg _) (hg₀ n _)
  have hB' : ∀ᶠ n in atTop, (∫ z in HP,a n z) ≤ B := by
    filter_upwards [hB] with n hn
    change (∫ z in HP,(d n)^2 * g n (c n+d n • z)) ≤ B
    rw [← integral_affineFootprint hHP (c n) (hd n).ne' (g n)]
    exact (setIntegral_le_integral (hg n) (Eventually.of_forall (hg₀ n))).trans hn
  have hEx' (T : Set ℂ) (hT : IsCompact T) (hTS : T ⊆ HP \ Z) :
      ∀ᶠ n in atTop,T ⊆ V n := hExhaust T hT hTS
  have hQcharge : ∀ᶠ n in atTop, δ ≤ ∫ z in Q,a n z := by
    filter_upwards [hCharge] with n hn
    change δ ≤ ∫ z in Q,(d n)^2 * g n (c n+d n • z)
    rw [← integral_affineFootprint hQ.measurableSet (c n) (hd n).ne' (g n)]
    exact hn
  rcases comparable_boundary_charge_extracts_smaller_or_disc hω hJ hL hClosed he hK hZ hZP
    (fun n ↦ (hData n).1) hEx' (fun n ↦ (hData n).2.1) (fun n ↦ (hData n).2.2.1)
    (fun n z hz ↦ (hData n).2.2.2.2.1 z hz) (fun n ↦ (hData n).2.2.2.1)
    ha ha₀ hB' hRead' hQ hAvoid hδ hQcharge with hSmall|hComparable
  · left
    obtain ⟨ε,hε,σ,q,y,r,hσ,hq,hy,hlim,hr,hr0,hSmall⟩ := hSmall
    refine ⟨ε,hε,σ,q,y,r,hσ,hq,hy,hlim,hr,hr0,?_⟩
    filter_upwards [hSmall] with n hn
    refine ⟨by simpa only [affineFootprint,planeRescale] using image_subset_iff.2 hn.1,?_⟩
    rw [integral_affineFootprint
      (hHP.inter measurableSet_closedBall) (c (σ n)) (hd (σ n)).ne' (g (σ n))]
    exact hn.2
  · right
    exact hComparable

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_boundary_affine_fixed_window_extracts_smaller_or_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_boundary_affine_fixed_window_extracts_smaller_or_disc
