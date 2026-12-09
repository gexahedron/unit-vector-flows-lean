module

public import JainFirst.Floer.NativeStripBoundaryScaleControlledComplementLargeRadius
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripClassCore

/-!
# The actual retained main class from body and neck image control

The native maps and original full chord paths are retained. The geometric
inputs explicitly control the punctured body, the uniform family tails and
the boundary neck; no convergence definition containing a class identity
is used. The same quantitative excision complement is compared uniformly
to the actual principal strip before the fixed-end labelled homotopy is
constructed. No first-bubble exhaustion or no-neck theorem is inferred.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- The actual closed lower physical cut rectangle in the compact square. -/
@[expose] def nativeLowerDiscRectangle (s a R : ℝ) : Set Square :=
  Icc (stripParameter (s-a*R)) (stripParameter (s+a*R)) ×ˢ Iic (chordParameter (a*R))

/-- Its actual closed exterior, including the three nonphysical seam edges. -/
@[expose] def nativeLowerDiscExterior (s a R : ℝ) : Set Square :=
  lowerRectangleExterior (stripParameter (s-a*R)) (stripParameter (s+a*R)) (chordParameter (a*R))

/-- The filled rectangle and its true exterior cover the original square. -/
theorem nativeLowerDiscRectangle_or_exterior (s a R : ℝ) (z : Square) :
    z ∈ nativeLowerDiscRectangle s a R ∨ z ∈ nativeLowerDiscExterior s a R := by
  by_cases hl : z.1 ≤ stripParameter (s-a*R)
  · exact Or.inr (Or.inl (Or.inl ⟨hl, mem_univ _⟩))
  by_cases hr : stripParameter (s+a*R) ≤ z.1
  · exact Or.inr (Or.inl (Or.inr ⟨hr, mem_univ _⟩))
  by_cases ht : chordParameter (a*R) ≤ z.2
  · exact Or.inr (Or.inr ⟨mem_univ _, ht⟩)
  exact Or.inl ⟨⟨le_of_not_ge hl, le_of_not_ge hr⟩, le_of_not_ge ht⟩

/-- A larger positive-scale cut has smaller exterior, with the original
compactification clocks and no unclamped replacement. -/
theorem nativeLowerDiscExterior_antitone (s : ℝ) {a r R : ℝ} (ha : 0 ≤ a) (h : r ≤ R) :
    nativeLowerDiscExterior s a R ⊆ nativeLowerDiscExterior s a r := by
  have hm : a*r ≤ a*R := mul_le_mul_of_nonneg_left h ha
  have hl : stripParameter (s-a*R) ≤ stripParameter (s-a*r) :=
    stripParameter_strictMono.monotone (by linarith only [hm])
  have hr : stripParameter (s+a*r) ≤ stripParameter (s+a*R) :=
    stripParameter_strictMono.monotone (by linarith only [hm])
  have ht : chordParameter (a*r) ≤ chordParameter (a*R) := monotone_projIcc zero_le_one hm
  intro z hz
  rcases hz with (hz | hz) | hz
  · exact Or.inl (Or.inl ⟨hz.1.trans hl, mem_univ _⟩)
  · exact Or.inl (Or.inr ⟨hr.trans hz.1, mem_univ _⟩)
  · exact Or.inr ⟨mem_univ _, ht.trans hz.2⟩

/-- For any fixed normalized cut radius the actual physical filled
rectangle shrinks to the original finite boundary attaching point. -/
theorem eventually_nativeLowerDiscRectangle_subset_ball {s a : ℕ → ℝ} {s₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀)) (ha : Tendsto a atTop (𝓝 0))
    (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, nativeLowerDiscRectangle (s n) (a n) R ⊆
      ball (stripParameter s₀, (0 : CI)) ρ := by
  have hl : Tendsto (fun n ↦ stripParameter (s n-a n*R)) atTop (𝓝 (stripParameter s₀)) := by
    simpa only [Function.comp_def, zero_mul, sub_zero] using
      continuous_stripParameter.continuousAt.tendsto.comp (hs.sub (ha.mul_const R))
  have hr : Tendsto (fun n ↦ stripParameter (s n+a n*R)) atTop (𝓝 (stripParameter s₀)) := by
    simpa only [Function.comp_def, zero_mul, add_zero] using
      continuous_stripParameter.continuousAt.tendsto.comp (hs.add (ha.mul_const R))
  have ht : Tendsto (fun n ↦ chordParameter (a n*R)) atTop (𝓝 (0 : CI)) := by
    have H := (show Continuous chordParameter from continuous_projIcc).continuousAt.tendsto.comp
      (ha.mul_const R)
    simpa only [Function.comp_def, zero_mul, show chordParameter 0 = 0 from
      projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)] using H
  filter_upwards [Metric.tendsto_nhds.1 hl ρ hρ, Metric.tendsto_nhds.1 hr ρ hρ,
    Metric.tendsto_nhds.1 ht ρ hρ] with n hnₗ hnᵣ hnₜ z hz
  have hx : dist z.1 (stripParameter s₀) < ρ := by
    rw [Subtype.dist_eq, Real.dist_eq] at hnₗ hnᵣ ⊢
    obtain ⟨hl₀, _⟩ := abs_lt.1 hnₗ
    obtain ⟨_, hr₁⟩ := abs_lt.1 hnᵣ
    have hz₀ : (stripParameter (s n-a n*R) : ℝ) ≤ (z.1 : ℝ) := hz.1.1
    have hz₁ : (z.1 : ℝ) ≤ (stripParameter (s n+a n*R) : ℝ) := hz.1.2
    exact abs_lt.2 ⟨by linarith only [hl₀, hz₀], by linarith only [hr₁, hz₁]⟩
  have hy : dist z.2 (0 : CI) < ρ := by
    rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
      abs_of_nonneg (chordParameter (a n*R)).property.1] at hnₜ
    rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg z.2.property.1]
    exact (show (z.2 : ℝ) ≤ (chordParameter (a n*R) : ℝ) from hz.2).trans_lt hnₜ
  exact max_lt hx hy

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- Actual native class conservation from explicit punctured compact-square
body and rectangular annular image control. The body hypothesis includes
both compactified tails. Both full original chords match by the type of v.
The conclusion is proved through the same actual excision complement. -/
theorem eventually_actualStrip_lowerDisc_class_eq_main_add_disc [CompactSpace M]
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁)
    (hCompact₀ : IsCompact L₀) (hCompact₁ : IsCompact L₁)
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₀ = range j)
    (u : ℕ → Strip P input output) (v : Strip P input output)
    (d : HolomorphicDisc IM L₀ (P.complexStructure.freezeSmooth 0))
    (s a : ℕ → ℝ) {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    (ha : ∀ n, 0 < a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (u n).complexMap ∘ boundaryAffine false (s n) (a n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane)
    (hNode : v.map (stripParameter s₀, 0) = d.val 1)
    (hAway : ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
      ρ ≤ dist z (stripParameter s₀, 0) → dist ((u n).map z) (v.map z) < η)
    (hNeck : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ nativeLowerDiscExterior (s n) (a n) R₀,
        dist z (stripParameter s₀, 0) < ρ → dist ((u n).map z) (d.val 1) < η) :
    ∀ᶠ n in atTop, (u n).polygonClass = v.polygonClass +
      lowerNativeDiscLabelClass L₀ L₁ (d.val.relClass : DiscClass L₀) := by
  obtain ⟨ε, hε, hCompare⟩ := ret.exists_pos_fixed_end_homotopy hCompact₀ hCompact₁
  let κ := ε/4
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨ρ₀, hρ₀, R₀, _hR₀, hN⟩ := hNeck κ hκ
  obtain ⟨ρv, hρv, hV⟩ := Metric.continuousAt_iff.1 v.map.continuous.continuousAt κ hκ
  let ρ := min ρ₀ ρv
  have hρ : 0 < ρ := lt_min hρ₀ hρv
  have hVnear (z : Square) (hz : dist z (stripParameter s₀, 0) < ρ) :
      dist (v.map z) (d.val 1) < κ := by
    simpa only [hNode] using hV (hz.trans_le (min_le_right ρ₀ ρv))
  obtain ⟨r, hr, hRmin, R, hrR, hExc⟩ :=
    exists_eventually_actualStrip_lowerDisc_class_difference_controlled_largeRadius
      ret hCompact₀ hω hj hL u d s a ha ha₀ hConv R₀ hκ
  have hR₀R : R₀ ≤ R := hRmin.trans hrR.le
  have hFill := eventually_nativeLowerDiscRectangle_subset_ball hs ha₀ R hρ
  filter_upwards [hExc, hFill, hAway ρ hρ κ hκ, hN] with n hn hFilln hAn hNn
  obtain ⟨g, k, hk₀, hk₁, hkIn, hkOut, hCore, hkEnds, hkUpper, hDiff, hgDist, hkDist⟩ := hn
  have hClose (z : Square) : dist (k z) (v.map z) < ε := by
    rcases nativeLowerDiscRectangle_or_exterior (s n) (a n) R z with hz | hz
    · rw [hkIn z hz]
      have h := hVnear z (hFilln hz)
      have hb : κ < ε := by dsimp [κ]; linarith only [hε]
      have h' : dist (d.val 1) (v.map z) < κ := by simpa only [dist_comm] using h
      exact h'.trans hb
    · have hk := hkDist z hz
      by_cases hnear : dist z (stripParameter s₀, 0) < ρ
      · have hu := hNn z (nativeLowerDiscExterior_antitone (s n) (ha n).le hR₀R hz)
          (hnear.trans_le (min_le_left ρ₀ ρv))
        have hv : dist (d.val 1) (v.map z) < κ := by simpa only [dist_comm] using hVnear z hnear
        have h₁ := dist_triangle (k z) ((u n).map z) (v.map z)
        have h₂ := dist_triangle ((u n).map z) (d.val 1) (v.map z)
        have h₃ : dist (k z) (v.map z) < 3*κ := by linarith only [hk, hu, hv, h₁, h₂]
        exact h₃.trans (by dsimp [κ]; linarith only [hε])
      · have hu := hAn z (le_of_not_gt hnear)
        have h₁ := dist_triangle (k z) ((u n).map z) (v.map z)
        have h₂ : dist (k z) (v.map z) < 2*κ := by linarith only [hk, hu, h₁]
        exact h₂.trans (by dsimp [κ]; linarith only [hε])
  obtain ⟨H, hLower, hUpper, hFixed⟩ := hCompare k v.map hk₀ hk₁ v.atLower v.atUpper hClose
  have hkClass : signedSquareClass (stripLabels L₀ L₁) false true k hk₀ hk₁ = v.polygonClass := by
    have h := signedSquareClass_eq_of_fixed_end_homotopy (stripLabels L₀ L₁) false true
      k v.map hk₀ hk₁ v.atLower v.atUpper H (signedSquareEnd k 0) (signedSquareEnd k 1)
      hLower hUpper
      (hFixed 0 fun t ↦ (hkEnds t).1.trans (v.atOutput t).symm)
      (hFixed 1 fun t ↦ (hkEnds t).2.trans (v.atInput t).symm)
    exact h.trans v.polygonClass_eq_signedSquareClass.symm
  calc
    (u n).polygonClass = ((u n).polygonClass - signedSquareClass (stripLabels L₀ L₁) false true k hk₀ hk₁) +
        signedSquareClass (stripLabels L₀ L₁) false true k hk₀ hk₁ := (sub_add_cancel _ _).symm
    _ = lowerNativeDiscLabelClass L₀ L₁ (d.val.relClass : DiscClass L₀) + v.polygonClass := by rw [hDiff, hkClass]
    _ = _ := add_comm _ _

end JainFirst.Floer.V4
