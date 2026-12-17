module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.EscapingLevelCharges
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LocalGradient

/-! Uniform horizontal local Lipschitz bounds for the actual unpunctured
autonomous limit, read directly from the original moving windows. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold NNReal Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

theorem limit_horizontal_lipschitz_of_native_window_energy
    {i : M → Y} (hi : Isometry i) (hiSmooth : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {δ C R r : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hr : 0 < r)
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in W z r, continuationDensity D (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, continuationDensity D (u n).map q))
    {v : R2 → M}
    (hval : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (u n).map (z + (a n, 0))) v atTop closedStrip)
    (hMass : ∀ z ∈ closedStrip, R ≤ |z.1| → ∀ᶠ n in atTop,
      (∫ q in W z r, continuationDensity D (u n).map (q + (a n, 0))) < δ / 2) :
    ∃ B ≥ 0, ∀ s a' : ℝ, R ≤ |s| → |a' - s| ≤ r / 4 →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (v (a', t)) (v (s, t)) ≤ B * |a' - s| := by
  let ρ := min (r / 4) (min (1 / 4) (δ / 4))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hρ4 : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hρr : ρ ≤ r / 4 := min_le_left _ _
  have hρsq : ρ ^ 2 < δ / 2 := by
    have : ρ ^ 2 ≤ (1 / 4) * (δ / 4) := by
      rw [sq]; exact mul_le_mul hρ4 hρδ hρ.le (by norm_num)
    linarith
  let B := C * δ / ρ ^ 2 + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro s s' hs hss t ht
  let z : R2 := (s,t)
  let y : R2 := (s',t)
  have hz : z ∈ closedStrip := ht
  have hy : y ∈ closedStrip := ht
  refine le_of_tendsto ((hval.tendsto_at hy).dist (hval.tendsto_at hz)) ?_
  filter_upwards [hMass z hz hs] with n hn
  let k : R2 := (a n,0)
  let z₀ : R2 := z + k
  let y₀ : R2 := y + k
  let e := continuationDensity D (u n).map
  let f := i ∘ stripMap (u n).map
  have hTrans : shiftedContinuationWindow (a n) (W z r) = W z₀ r := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hD : dist (p+k) z₀ = dist p z := dist_add_right _ _ _
      exact ⟨mem_ball.2 (hD.trans_lt (mem_ball.1 hp.1)),by simpa [closedStrip,k] using hp.2⟩
    · intro hq
      refine ⟨q-k,⟨?_,?_⟩,sub_add_cancel _ _⟩
      · have hD : dist (q-k) z = dist q z₀ := by
          change dist (q-k) z = dist q (z+k)
          rw [← dist_add_right (q-k) z k,sub_add_cancel]
        exact mem_ball.2 (hD.trans_lt (mem_ball.1 hq.1))
      · simpa [closedStrip,k] using hq.2
  have hMassOrig : (∫ q in W z₀ r, e q) < δ / 2 := by
    have h := shifted_continuation_window_integral (u n) (a n) (W z r)
    rw [hTrans] at h
    exact h ▸ hn
  have hGrad (x : R2) (hx : x ∈ W z₀ (r/2)) :
      ‖fderivWithin ℝ f closedStrip x‖ ≤ B := by
    have hsub : W x ρ ⊆ W z₀ r := by
      intro q hq
      refine ⟨mem_ball.2 ((dist_triangle q x z₀).trans_lt ?_),hq.2⟩
      have hh := mem_ball.1 hq.1
      have hxx := mem_ball.1 hx.1
      linarith
    have hMeas : MeasurableSet (W z₀ r) :=
      measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
    have hI : IntegrableOn e (W z₀ r) :=
      (continuationDensity_integrable_closed (u n)).mono_set inter_subset_right
    have hPos : 0 ≤ᵐ[volume.restrict (W z₀ r)] e := by
      apply (ae_restrict_iff' hMeas).2
      filter_upwards [closedStrip_ae_le_openStrip (S := W z₀ r) inter_subset_right] with q hq hqW
      exact (u n).density_nonneg (hq hqW)
    have hle : (∫ q in W x ρ, e q) ≤ ∫ q in W z₀ r, e q :=
      setIntegral_mono_set hI hPos (Eventually.of_forall hsub)
    have hsmall : ρ ^ 2 + ∫ q in W x ρ, e q < δ := by linarith
    have hh := hEstimate n hx.2 hρ hρ4 hsmall
    set d := ‖fderivWithin ℝ f closedStrip x‖
    have hCd := mul_le_mul_of_nonneg_left hsmall.le hC
    have hd : d ^ 2 ≤ C * δ / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hd' : d ≤ d ^ 2 + 1 := by nlinarith [sq_nonneg (d - 1 / 2)]
    exact hd'.trans (by dsimp [B]; linarith)
  have hSmooth : DifferentiableOn ℝ f closedStrip :=
    (contMDiffOn_iff_contDiffOn.1
      (hiSmooth.comp_contMDiffOn ((u n).smooth.of_le (by simp)))).differentiableOn_one
  have hLip : LipschitzOnWith ⟨B,hB⟩ f (W z₀ (r/2)) :=
    (convex_ball z₀ (r/2)).inter convex_closedStrip |>.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx ↦ ((hSmooth x hx.2).hasFDerivWithinAt).mono inter_subset_right) hGrad
  have hd : dist y₀ z₀ = |s' - s| := by
    rw [show y₀ = y+k by rfl,show z₀ = z+k by rfl,dist_add_right,Prod.dist_eq,Real.dist_eq]
    change max |s'-s| (dist t t) = _
    rw [dist_self,max_eq_left (abs_nonneg _)]
  have hly : y₀ ∈ W z₀ (r/2) := ⟨by rw [mem_ball,hd]; linarith, by simpa [closedStrip,y₀,y,k] using ht⟩
  have hlz : z₀ ∈ W z₀ (r/2) := ⟨mem_ball_self (half_pos hr), by simpa [closedStrip,z₀,z,k] using ht⟩
  have hh := hLip.dist_le_mul y₀ hly z₀ hlz
  rw [hd] at hh
  rw [← hi.dist_eq]
  change dist (f y₀) (f z₀) ≤ B * |s'-s|
  exact hh

/-- Finite actual limit energy and convergence of the original masses on
compact windows supply the uniform far-window hypothesis without any choice
of a second subsequence. -/
theorem native_limit_horizontal_lipschitz_of_finite_energy
    {i : M → Y} (hi : Isometry i) (hiSmooth : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in W z r, continuationDensity D (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, continuationDensity D (u n).map q))
    {v : R2 → M}
    (hval : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (u n).map (z + (a n, 0))) v atTop closedStrip)
    {ρ : R2 → ℝ} (hρ : IntegrableOn ρ closedStrip)
    (hρ₀ : 0 ≤ᵐ[volume.restrict closedStrip] ρ)
    (hMass : ∀ V : Set R2, IsCompact V → V ⊆ closedStrip →
      Tendsto (fun n ↦ ∫ z in shiftedContinuationWindow (a n) V, continuationDensity D (u n).map z)
        atTop (𝓝 (∫ z in V, ρ z))) :
    ∃ (R B : ℝ), 0 ≤ B ∧ ∀ s a' : ℝ, R ≤ |s| → |a' - s| ≤ (1 : ℝ) / 16 →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (v (a', t)) (v (s, t)) ≤ B * |a' - s| := by
  let R (n : ℕ) := (n : ℝ) + 1
  let Q (n : ℕ) := Icc (-R n) (R n) ×ˢ Icc (0 : ℝ) 1
  have hw (n : ℕ) : Q n ⊆ closedStrip := fun _ h ↦ h.2
  have hQ (n : ℕ) : MeasurableSet (Q n) := measurableSet_Icc.prod measurableSet_Icc
  have hUnion : (⋃ n, Q n) = closedStrip := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact hw n hn
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_gt |z.1|
      have h := abs_le.1 (hn.le.trans (le_add_of_nonneg_right zero_le_one) : |z.1| ≤ R n)
      exact mem_iUnion.2 ⟨n,h,hz⟩
  have hMono : Monotone Q := by
    intro m n hmn
    have hmn' : R m ≤ R n := add_le_add_left (Nat.cast_le.2 hmn) _
    exact prod_mono (Icc_subset_Icc (neg_le_neg hmn') hmn') Subset.rfl
  have hT : Tendsto (fun n ↦ ∫ z in Q n, ρ z) atTop (𝓝 (∫ z in closedStrip, ρ z)) := by
    have h := tendsto_setIntegral_of_monotone hQ hMono (hUnion.symm ▸ hρ)
    rwa [hUnion] at h
  have hTail : Tendsto (fun n ↦ ∫ z in closedStrip \ Q n, ρ z) atTop (𝓝 0) := by
    simp_rw [setIntegral_sdiff (hQ _) hρ (hw _)]
    have hc : Tendsto (fun _ : ℕ ↦ ∫ z in closedStrip, ρ z) atTop
        (𝓝 (∫ z in closedStrip, ρ z)) := tendsto_const_nhds
    simpa only [sub_self] using hc.sub hT
  obtain ⟨n, hn⟩ := (hTail.eventually (gt_mem_nhds (half_pos hδ))).exists
  have hSmall (z : R2) (hz : z ∈ closedStrip) (hzR : R n + 1 ≤ |z.1|) :
      ∀ᶠ n in atTop, (∫ q in W z (1/4), continuationDensity D (u n).map (q + (a n, 0))) < δ / 2 := by
    let V := closedBall z (1/4) ∩ closedStrip
    have hS : IsClosed (closedStrip : Set R2) := isClosed_Icc.preimage continuous_snd
    have hc : IsCompact V := (isCompact_closedBall _ _).inter_right hS
    have hVS : V ⊆ closedStrip := inter_subset_right
    have hVS' : V ⊆ closedStrip \ Q n := by
      intro q hq
      refine ⟨hq.2,?_⟩
      intro hqQ
      have hd := mem_closedBall.1 hq.1
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at hd
      have hab := abs_le.2 hqQ.1
      have htri : |z.1| ≤ |q.1 - z.1| + |q.1| := by
        calc
          |z.1| = |(z.1 - q.1) + q.1| := by rw [sub_add_cancel]
          _ ≤ |z.1 - q.1| + |q.1| := abs_add_le _ _
          _ = |q.1 - z.1| + |q.1| := by rw [abs_sub_comm z.1 q.1]
      linarith [hd.1]
    have hρ' : 0 ≤ᵐ[volume.restrict (closedStrip \ Q n)] ρ :=
      ae_mono (Measure.restrict_mono sdiff_subset le_rfl) hρ₀
    have hVm := (setIntegral_mono_set (hρ.mono_set sdiff_subset) hρ'
      (Eventually.of_forall hVS')).trans_lt hn
    have hVM := (hMass V hc hVS).eventually (gt_mem_nhds hVm)
    filter_upwards [hVM] with j hj
    rw [shifted_continuation_window_integral]
    have hsub : shiftedContinuationWindow (a j) (W z (1/4)) ⊆
        shiftedContinuationWindow (a j) V := image_mono
      (inter_subset_inter_left _ ball_subset_closedBall)
    let e := continuationDensity D (u j).map
    have hV' := shiftedContinuationWindow_subset_closedStrip (a j) hVS
    have hm := shiftedContinuationWindow_measurable (a j) hc.measurableSet
    have hpos : 0 ≤ᵐ[volume.restrict (shiftedContinuationWindow (a j) V)] e := by
      apply (ae_restrict_iff' hm).2
      filter_upwards [closedStrip_ae_le_openStrip hV'] with q hq hqW
      exact (u j).density_nonneg (hq hqW)
    exact (setIntegral_mono_set ((continuationDensity_integrable_closed (u j)).mono_set hV')
      hpos (Eventually.of_forall hsub)).trans_lt hj
  obtain ⟨B,hB,h⟩ := limit_horizontal_lipschitz_of_native_window_energy hi hiSmooth
    hδ hC (r := 1/4) (R := R n+1) (by norm_num) u a hEstimate hval hSmall
  exact ⟨R n+1,B,hB,by convert h using 1; norm_num⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.limit_horizontal_lipschitz_of_native_window_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.limit_horizontal_lipschitz_of_native_window_energy


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_limit_horizontal_lipschitz_of_finite_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_limit_horizontal_lipschitz_of_finite_energy
