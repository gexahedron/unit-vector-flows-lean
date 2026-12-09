module

public import JainFirst.Unconditional.CrossBlock.Compactness.Basic
public import JainFirst.Unconditional.CrossBlock.Compactness.CompactMass
public import JainFirst.NativeStripShiftMass
public import JainFirst.StripEscapingWindowMass
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-!
# Uniformly shrinking slices of the actual finite-area strip limit, values in a compact region

Package P6 of `research/agents/cross_block_bubbles/compactness/PLAN.md`: confined copy of
`nativeStrip_limit_sliceWidth` (NativeStripSliceWidth:50).

The base proof uses no compactness of its own; its two callees (compact-window mass convergence and the small-window
collapse) are replaced by their confined versions of package P5b. The translated strips used in the collapse stay in
`K` (`Strip.range_longitudinalShift_subset`). The base window `K` is renamed `K'`, `K` being the compact target
region. The proof is otherwise the base proof.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.Floer JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false

local notation "Iℂ" => 𝓘(ℝ, ℂ)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {input output : HamiltonianChord D L₀ L₁}

/-- **Confined slice width.** Copy of `nativeStrip_limit_sliceWidth` for strips with values in a compact set `K` of
a target which need not be compact, with closed labels: every sufficiently far longitudinal slice of the genuine
smooth part of the limit has uniformly small diameter. -/
theorem nativeStrip_limit_sliceWidth_confined
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    {K : Set M} (hK : IsCompact K)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    (huK : ∀ n, range (u n).map ⊆ K)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (Z : Finset ℂ) {v : ℂ → M}
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ (Z : Set ℂ)))
    (hgrad : ∀ K', IsCompact K' → K' ⊆ complexStrip \ (Z : Set ℂ) → ∃ C, ∀ n, ∀ z ∈ K',
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    (hsm : ContMDiffOn Iℂ I ∞ v ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ)))
    (hjets : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ 1 (extChartAt I p ∘ (u n).complexMap))
      (iteratedFDeriv ℝ 1 (extChartAt I p ∘ v)) atTop
        (({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ)) ∩ v ⁻¹' (extChartAt I p).source)) :
    ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (v ((s : ℂ) + t • Complex.I)) (v (s : ℂ)) < ε := by
  classical
  let U : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  let Ω := U \ (Z : Set ℂ)
  let S := complexStrip \ (Z : Set ℂ)
  have hΩ : IsOpen Ω := (isOpen_Ioo.preimage continuous_im).sdiff Z.finite_toSet.isClosed
  have hΩS : Ω ⊆ S := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hvalΩ := hval.mono hΩS
  let a := boundaryAreaDensity form v univ
  have harea : IntegrableOn a Ω := (homogeneousStrip_limit_local_mass u hH hΩ
    (fun _ hz ↦ hz.1) hsm hvalΩ hjets).2 hΩ.measurableSet Subset.rfl
      (Eventually.of_forall fun n ↦
        (setIntegral_le_integral (u n).integrable_complexDensity
          (Eventually.of_forall (u n).complexDensity_nonneg)).trans
            ((u n).integral_complexDensity.trans_le (hA n))) |>.1
  intro ε hε
  by_contra! hbad
  choose s hs t ht hwide using fun n : ℕ ↦ hbad (n : ℝ)
  have hesc : Tendsto (fun n ↦ |s n|) atTop atTop :=
    tendsto_atTop_mono hs tendsto_natCast_atTop_atTop
  let K' := complexStrip ∩ closedBall (0 : ℂ) 2
  have hK' : IsCompact K' := (isCompact_closedBall (0 : ℂ) 2).inter_left
    isClosed_complexStrip
  have hdisj := eventually_affineFootprint_disjoint_of_abs_tendsto_atTop hesc hK'
    Z.finite_toSet.isCompact
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdisj
  let shift (n : ℕ) := s (n + N)
  let t' (n : ℕ) := t (n + N)
  have hmono : StrictMono (fun n : ℕ ↦ n + N) := fun _ _ h ↦ Nat.add_lt_add_right h N
  have hesc' : Tendsto (fun n ↦ |shift n|) atTop atTop :=
    hesc.comp hmono.tendsto_atTop
  let T (n : ℕ) := affineFootprint (shift n : ℂ) 1 K'
  have hT (n : ℕ) : IsCompact (T n) := isCompact_affineFootprint hK' _ _
  have hTS (n : ℕ) : T n ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · have hz' : z.im ∈ Icc (0 : ℝ) 1 := hz.1
      simpa [complexStrip] using hz'
    · exact fun h ↦ disjoint_left.1 (hN _ (Nat.le_add_left _ _))
        (mem_image_of_mem _ hz) h
  have hmass (n : ℕ) : Tendsto (fun k ↦ ∫ z in T n, (u k).complexDensity z) atTop
      (𝓝 (∫ z in T n ∩ Ω, a z)) :=
    tendsto_nativeCompactMass_of_homogeneous_jets_confined he.isEmbedding he' hK u hH huK Z hsm
      hvalΩ hjets (hT n) (hTS n) (hgrad (T n) (hT n) (hTS n))
  have hareaTail : Tendsto (fun n ↦ ∫ z in T n ∩ Ω, a z) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_escapingAffineFootprint
      ((integrable_indicator_iff hΩ.measurableSet).2 harea) hesc' hK'
    simpa only [T, setIntegral_indicator hΩ.measurableSet] using h
  have happ (n : ℕ) : ∃ k : ℕ,
      (∫ z in T n, (u k).complexDensity z) <
        (∫ z in T n ∩ Ω, a z) + 1 / ((n : ℝ) + 1) ∧
      ∀ z ∈ T n, dist ((u k).complexMap z) (v z) < ε / 8 := by
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hA' := (hmass n).eventually (gt_mem_nhds (lt_add_of_pos_right _ hpos))
    have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hT n)).1
      (hval.mono (hTS n))
    have hB := Metric.tendstoUniformlyOn_iff.1 hU (ε / 8) (by positivity)
    obtain ⟨k, hk, hk'⟩ := (hA'.and hB).exists
    exact ⟨k, hk, fun z hz ↦ by simpa only [dist_comm] using hk' z hz⟩
  choose k hkArea hkVal using happ
  let w (n : ℕ) := (u (k n)).longitudinalShift (shift n)
  have hwK (n : ℕ) : range (w n).map ⊆ K :=
    Strip.range_longitudinalShift_subset (huK (k n)) (shift n)
  have hwE (n : ℕ) : (w n).energy ≤ A := by
    rw [show (w n).energy = (u (k n)).energy from (u (k n)).longitudinalShift_energy (shift n)]
    exact hA (k n)
  have hwMass (n : ℕ) :
      (∫ z in K', (w n).complexDensity z) = ∫ z in T n, (u (k n)).complexDensity z :=
    (u (k n)).longitudinalShift_mass (shift n) hK'.measurableSet
  have hzero : Tendsto (fun n ↦ ∫ z in K', (w n).complexDensity z) atTop (𝓝 0) := by
    have hb := hareaTail.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n ↦ integral_nonneg (w n).complexDensity_nonneg) fun n ↦ ?_
    rw [hwMass n]
    exact (hkArea n).le
  obtain ⟨σ, q, _, hcollapse, _⟩ := exists_nativeStrip_smallWindow_collapse_confined he he' hω
    hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hK w hH hwK hwE (by norm_num : (0 : ℝ) < 2) hzero
  let c (t : ℝ) : ℂ := t • Complex.I
  let C := c '' Icc (0 : ℝ) 1
  have hC : IsCompact C := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hCV : C ⊆ complexStrip ∩ ball (0 : ℂ) 2 := by
    rintro _ ⟨r, hr, rfl⟩
    have him : (c r).im = r := by simp [c]
    have hnorm : ‖c r‖ = r := by simp [c, Real.norm_eq_abs, abs_of_nonneg hr.1]
    refine ⟨?_, ?_⟩
    · change (c r).im ∈ Icc (0 : ℝ) 1
      rwa [him]
    · rw [mem_ball_zero_iff, hnorm]
      exact hr.2.trans_lt (by norm_num : (1 : ℝ) < 2)
  have hC₀' : c 0 ∈ C := mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  have ht' (n : ℕ) : t' n ∈ Icc (0 : ℝ) 1 := ht (n + N)
  have happrox (n : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      dist ((w n).complexMap (c r)) (v ((shift n : ℂ) + c r)) < ε / 8 := by
    rw [(u (k n)).longitudinalShift_complexMap]
    have hc : c r ∈ C := mem_image_of_mem _ hr
    have hi : c r ∈ K' := ⟨(hCV hc).1, ball_subset_closedBall (hCV hc).2⟩
    have hT' : (shift n : ℂ) + c r ∈ T n :=
      ⟨c r, hi, by change (shift n : ℂ) + (1 : ℝ) • c r = _; rw [one_smul]⟩
    rw [add_comm (c r) (shift n : ℂ)]
    exact hkVal n _ hT'
  have hclose := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1
    (hcollapse.mono hCV)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hclose (ε / 8)
    (by positivity)).exists
  have hA₀ := happrox (σ n) 0 ⟨le_rfl, zero_le_one⟩
  have hA₁ := happrox (σ n) (t' (σ n)) (ht' (σ n))
  have hB₀ := hn (c 0) hC₀'
  have hB₁ := hn (c (t' (σ n))) (mem_image_of_mem _ (ht' (σ n)))
  let x := v ((shift (σ n) : ℂ) + c (t' (σ n)))
  let y := v ((shift (σ n) : ℂ) + c 0)
  let x' := (w (σ n)).complexMap (c (t' (σ n)))
  let y' := (w (σ n)).complexMap (c 0)
  have hd₀ := dist_triangle x x' y
  have hd₁ := dist_triangle x' q y
  have hd₂ := dist_triangle q y' y
  rw [dist_comm x x'] at hd₀
  rw [dist_comm x' q] at hd₁
  have hf : dist x y < ε := by
    change dist x' x < ε / 8 at hA₁
    change dist y' y < ε / 8 at hA₀
    change dist q x' < ε / 8 at hB₁
    change dist q y' < ε / 8 at hB₀
    linarith
  have hW := hwide (σ n + N)
  have hEq : dist x y = dist (v ((s (σ n + N) : ℂ) + t (σ n + N) • Complex.I))
      (v (s (σ n + N) : ℂ)) := by simp [x, y, shift, t', c]
  exact (not_lt_of_ge hW) (hEq ▸ hf)

end JainFirst.Unconditional.CrossBlock.Confined
