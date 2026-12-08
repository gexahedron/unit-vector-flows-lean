module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsBlowup
public import JainFirst.Unconditional.Extraction.LevelChartConvergence
import all JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsConcentration
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-! The native continuation density, including the original Hamiltonian,
supplies the positive mass used to choose a normalized descendant. The
control is measured on the original embedded graph and on the original
closed strip; the parent may use either signed affine coordinate. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {X H M Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "S" => StripCompactness.complexStrip

private theorem descendant_seed_mass_in_parent (f : ℂ → ℝ) (shift : ℝ) (c p : ℂ)
    {r s : ℝ} (hr : r ≠ 0) (hs : 0 < s) :
    (∫ z in ContinuationBubbles.affineFootprint (descendantCentre shift c r p) (r*s)
      (ball 0 1),f z) =
      ∫ z in ball p s, affineDensityPullback ((shift : ℂ) + c) r f z := by
  rw [descendant_affine_mass shift c p hr hs.ne' isOpen_ball.measurableSet,
    ← affineFootprint_ball_one p hs]
  exact (by simpa only [ContinuationBubbles.affineFootprint,StripCompactness.affineFootprint,
    affineDensityPullback,planeRescale,Complex.real_smul] using
    (StripCompactness.integral_affineFootprint (K := ball (0 : ℂ) 1)
      isOpen_ball.measurableSet p hs.ne' (affineDensityPullback ((shift : ℂ) + c) r f)).symm)

/-- Starting at genuine native concentration in the parent coordinate,
produce a new original-source Hofer normalization on one further strict
subsequence, with both relative scales vanishing. The needed pointwise
estimate is the original graph's density comparison on the parent's
bounded source window, not an autonomous replacement for its density. -/
theorem exists_normalized_native_descendant_of_parent_concentration
    (u : ℕ → ContinuationStrip D lower upper input output)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (shift : ℕ → ℝ) (a : ℕ → ℂ) {r : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (hr₀ : Tendsto r atTop (𝓝 0))
    {g : ℕ → ℂ → Y} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) S)
    (p : ℂ) {η C B : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hBound : ∀ᶠ n in atTop, ∀ z ∈ ball p 1,
      let x := planeRescale ((shift n : ℂ) + a n) (r n) z
      let G := ‖fderivWithin ℝ (g (σ n)) S x‖
      continuationBubbleComplexDensity (u (σ n)) x ≤ C * (G * (G+B)))
    (hMass : ∀ d > 0, ∀ᶠ n in atTop, η ≤ ∫ z in ball p d,
      affineDensityPullback ((shift n : ℂ) + a n) (r n)
        (continuationBubbleComplexDensity (u (σ n))) z) :
    ∃ (τ : ℕ → ℕ) (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n, c n ∈ S) ∧ (∀ n, 0 < ε n) ∧
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (c n - ((shift (τ n) : ℂ) + a (τ n))) / (r (τ n) : ℂ)) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ ε n / |r (τ n)|) atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ ε n * R n / |r (τ n)|) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (g (σ (τ n))) S (c n)‖ = 1 ∧
        ∀ y ∈ S, dist (c n) y ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (g (σ (τ n))) S y‖ ≤ 2 := by
  let f (i : ℕ) := continuationBubbleComplexDensity (u i)
  obtain ⟨τ,s,hτ,_,hs,hs₀,hSeed,_⟩ := descendant_seed_of_parent_concentration hσ f shift a hr p hMass
  let c₀ (n : ℕ) := (shift (τ n) : ℂ) + a (τ n)
  let r₀ (n : ℕ) := r (τ n)
  let ϕ (n : ℕ) (x : ℂ) := ‖fderivWithin ℝ (g (σ (τ n))) S x‖
  let e (n : ℕ) := affineDensityPullback (c₀ n) (r₀ n) (f (σ (τ n)))
  have hCont (n : ℕ) : ContinuousOn (ϕ n) S :=
    ((hg _).continuousOn_fderivWithin Extraction.uniqueDiffOn_complexStrip (by simp)).norm
  have hOff (n : ℕ) (z : ℂ) (h : planeRescale (c₀ n) (r₀ n) z ∉ S) : e n z = 0 := by
    have h' : planeRescale (c₀ n) (r₀ n) z ∉ equivRealProdCLM ⁻¹' openStrip := by
      intro hO
      apply h
      exact Ioo_subset_Icc_self hO
    simp only [e,f,affineDensityPullback,continuationBubbleComplexDensity,indicator_of_notMem h',
      mul_zero]
  have hSeed' (n : ℕ) : η ≤ ∫ z in ball p (s n), e n z := by
    rw [← descendant_seed_mass_in_parent (f (σ (τ n))) (shift (τ n)) (a (τ n))
      p (hr (τ n)) (hs n)]
    exact hSeed n
  have habs : ∀ᶠ n in atTop, |r₀ n| ≤ 1 :=
    (((hr₀.comp hτ.tendsto_atTop).abs).eventually (gt_mem_nhds (by norm_num))).mono
      fun _ hn ↦ hn.le
  have hCap (A : ℝ) : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ z ∈ ball p (s n),
      |r₀ n| * ϕ n (planeRescale (c₀ n) (r₀ n) z) ≤ A → e n z ≤ C' := by
    let F := max A 0
    refine ⟨C * (F * (F+B)),?_⟩
    filter_upwards [habs,hτ.tendsto_atTop.eventually hBound,
      hs₀.eventually (gt_mem_nhds one_pos)] with n hn hBd hsn z hz hA
    let x := planeRescale (c₀ n) (r₀ n) z
    let G := ϕ n x
    have hG : 0 ≤ G := norm_nonneg _
    have hScaled : |r₀ n| * G ≤ F := hA.trans (le_max_left _ _)
    have hBB : |r₀ n| * B ≤ B := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hn hB
    have hBd' : f (σ (τ n)) x ≤ C * (G * (G+B)) :=
      hBd z (ball_subset_ball hsn.le hz)
    change (r₀ n)^2 * f (σ (τ n)) x ≤ _
    calc
      _ ≤ (r₀ n)^2 * (C * (G * (G+B))) := mul_le_mul_of_nonneg_left hBd' (sq_nonneg _)
      _ = C * ((|r₀ n| *G) * ((|r₀ n| *G) + |r₀ n| *B)) := by
        calc
          _ = C * ((r₀ n)^2 * (G * (G+B))) := by ring
          _ = _ := by rw [← sq_abs (r₀ n)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hScaled (add_le_add hScaled hBB)
          (by positivity) (le_max_right _ _)) hC
  obtain ⟨κ,c,ε,R,hκ,hc,hε,hp,hrel,hR,hrelR,hgrad⟩ :=
    exists_normalized_descendant_from_seed isClosed_complexStrip hCont
      (fun _ _ _ ↦ norm_nonneg _) (fun n ↦ hr (τ n)) hs hs₀ hOff hη hSeed' hCap
  have hτρ := (hτ.comp hκ).tendsto_atTop
  have hε₀ : Tendsto ε atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ (ε n / |r (τ (κ n))|) * |r (τ (κ n))|) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,abs_zero,mul_zero] using
        hrel.mul ((hr₀.comp hτρ).abs)
    exact h.congr fun n ↦ div_mul_cancel₀ _ (abs_ne_zero.2 (hr _))
  exact ⟨τ ∘ κ,c,ε,R,hτ.comp hκ,hσ.comp (hτ.comp hκ),hc,hε,hε₀,hp,hrel,hR,hrelR,hgrad⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_normalized_native_descendant_of_parent_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_normalized_native_descendant_of_parent_concentration
