module

public import JainFirst.Floer.V4.PairExistence.ChordNativeDecayTransport
import JainFirst.Floer.StripParameterTopology
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import all JainFirst.Floer.V4.PairExistence.ChordNativeDecayTransport
import all JainFirst.NativeInterface.Ends
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Centered constant-end decay in every native ambient chart

All-order exponential decay in an actual centered chart at each constant chord
implies the native ambient-chart asymptotics at exactly the same rate. The
coordinate map is applied to the original strip, and the proof includes both
Lagrangian edges. The analytic coordinate estimates are discharged separately.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace JainFirst.Floer.V4

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output)

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "Iᵂ" => 𝓘(ℝ, W)
local notation "Iᑫ" => 𝓘(ℝ, ℝ × W)

/-- Compactification puts a constant end uniformly inside any open target
neighborhood, including both transverse edges. No equation is used. -/
theorem compactifiedMap_constantEnd_mapsTo
    (vmap : C(ChordInterval × ChordInterval, M)) (out : Bool) {x : M}
    (hEnd : ∀ t, vmap (if out then chordStart else chordFinish, t) = x)
    {U : Set M} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s t, t ∈ T → (if out then s ≤ -R else R ≤ s) →
      stripMap vmap (s, t) ∈ U := by
  let q : ChordInterval := if out then chordStart else chordFinish
  let C := chordParameter '' T
  have hC : IsCompact C := isCompact_Icc.image continuous_projIcc
  have hqC : ({q} : Set ChordInterval) ×ˢ C ⊆ vmap ⁻¹' U := by
    rintro ⟨r, v⟩ ⟨hr, hv⟩
    obtain rfl := mem_singleton_iff.mp hr
    obtain ⟨t, ht, rfl⟩ := hv
    change vmap (q, chordParameter t) ∈ U
    rw [hEnd]
    exact hx
  obtain ⟨V, W, hV, _, hqV, hCW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hC (hU.preimage vmap.continuous) hqC
  have hVq : V ∈ 𝓝 q := hV.mem_nhds (hqV (mem_singleton q))
  cases out
  · obtain ⟨r, hr⟩ := eventually_atTop.1 (stripParameter_tendsto_atTop.eventually hVq)
    refine ⟨max 0 r, le_max_left _ _, fun s t ht hs ↦ ?_⟩
    exact hVW ⟨hr s ((le_max_right 0 r).trans hs), hCW (mem_image_of_mem _ ht)⟩
  · obtain ⟨r, hr⟩ := eventually_atBot.1 (stripParameter_tendsto_atBot.eventually hVq)
    refine ⟨max 0 (-r), le_max_left _ _, fun s t ht hs ↦ ?_⟩
    have hr' : -(max 0 (-r)) ≤ r := by
      simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-r))
    exact hVW ⟨hr s (hs.trans hr'), hCW (mem_image_of_mem _ ht)⟩

/-- The actual smooth compactified map has native ambient-chart exponential
estimates at both constant ends whenever its centered coordinate jets do.
This formulation also applies to continuation maps with arbitrary compact cores. -/
theorem compactified_constantEnds_ambient_decay
    (vmap : C(ChordInterval × ChordInterval, M))
    (hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap vmap) closedStrip)
    (endpoint : Bool → M)
    (hEnd : ∀ out t, vmap (if out then chordStart else chordFinish, t) = endpoint out)
    (rate : ℝ) (hRate : 0 < rate)
    (hcoords : ∀ out : Bool, ∃ ψ : PartialDiffeomorph I Iᵂ M W ∞,
      endpoint out ∈ ψ.source ∧ ψ (endpoint out) = 0 ∧
      ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ T →
        (if out then s ≤ -R else R ≤ s) →
          ‖iteratedFDerivWithin ℝ k (ψ ∘ stripMap vmap) S (s, t)‖ ≤
            C * Real.exp (-rate * |s|)) :
    ∀ out : Bool, ∀ x₀ : M, ∀ K : Set ℝ, IsCompact K → K ⊆ T →
      (∀ t ∈ K, endpoint out ∈ (extChartAt I x₀).source) → ∀ k : ℕ,
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ K →
        (if out then s ≤ -R else R ≤ s) →
        stripMap vmap (s, t) ∈ (extChartAt I x₀).source ∧
          ‖iteratedFDerivWithin ℝ k
            (fun z : ℝ × ℝ ↦ extChartAt I x₀ (stripMap vmap z) -
              extChartAt I x₀ (endpoint out)) closedStrip (s, t)‖ ≤
            C * Real.exp (-rate * |s|) := by
  intro out x₀ K hK hKT hxK k
  obtain ⟨ψ, hψ, hψ0, hJ⟩ := hcoords out
  let x := endpoint out
  let χ := extChartAt I x₀
  let v := stripMap vmap
  let w := ψ ∘ v
  have hψsymm : ψ.symm 0 = x := (congrArg ψ.symm hψ0).symm.trans (ψ.left_inv hψ)
  let F (p : ℝ × W) := ψ.symm p.2
  let O₀ := (univ : Set ℝ) ×ˢ ψ.target
  let O := O₀ ∩ F ⁻¹' χ.source
  have hF : ContMDiffOn Iᑫ I ∞ F O₀ :=
    ψ.symm.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h.2)
  have hO : IsOpen O := hF.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod ψ.open_target) (isOpen_extChartAt_source x₀)
  have hΦ : ContDiffOn ℝ ∞ (χ ∘ F) O := by
    have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
      simpa only [χ, extChartAt_source] using
        (contMDiffOn_extChartAt (I := I) (x := x₀))
    exact contMDiffOn_iff_contDiffOn.mp (hχ.comp (hF.mono inter_subset_left) inter_subset_right)
  have hchord (t : ℝ) : F (t, 0) = endpoint out := hψsymm
  have hKO : K ×ˢ ({0} : Set W) ⊆ O := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have h0 : y = 0 := hy
    subst y
    refine ⟨⟨mem_univ _, hψ0 ▸ ψ.map_source hψ⟩, ?_⟩
    change F (t, 0) ∈ χ.source
    rw [hchord t]
    exact hxK t ht
  obtain ⟨U, V, _, hV, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hO hKO
  obtain ⟨b, hb, hbV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0V (mem_singleton 0)))
  let b₀ := b / 2
  have hb₀ : 0 < b₀ := half_pos hb
  let K' := K ×ˢ closedBall (0 : W) b₀
  have hK' : IsCompact K' := hK.prod (isCompact_closedBall _ _)
  have hK'O : K' ⊆ O := fun _ h ↦ hUV ⟨hKU h.1,
    hbV (closedBall_subset_ball (half_lt_self hb) h.2)⟩
  obtain ⟨ρ, hρ, _, hρone, _, hρO⟩ := hK'.exists_contDiff_cutoff_eventuallyEq_one hO hK'O
  let Φ (p : ℝ × W) := ρ p • (χ ∘ F) p
  have hΦ' : ContDiff ℝ ∞ Φ := hΦ.contDiff_smul_of_tsupport_subset hO hρ.contDiffOn hρO
  obtain ⟨q, hq, hsource⟩ := compactifiedMap_constantEnd_mapsTo vmap out (hEnd out)
    ψ.open_source hψ
  let A := if out then Iic (-q) else Ici q
  let Q := A ×ˢ T
  have hQ : UniqueDiffOn ℝ Q := by
    cases out
    · exact (uniqueDiffOn_Ici q).prod (uniqueDiffOn_Icc zero_lt_one)
    · exact (uniqueDiffOn_Iic (-q)).prod (uniqueDiffOn_Icc zero_lt_one)
  have hQmap : MapsTo v Q ψ.source := fun z hz ↦ hsource z.1 z.2 hz.2 (by cases out <;> exact hz.1)
  have hw : ContDiffOn ℝ ∞ w Q :=
    contMDiffOn_iff_contDiffOn.mp (ψ.contMDiffOn.comp
      (hsmooth.mono (fun _ hz ↦ hz.2)) hQmap)
  classical
  choose Cᵢ Rᵢ hCᵢ hRᵢ hbᵢ using hJ
  let B := 1 + ∑ i : Fin (k + 1), Cᵢ i
  let R₀ := 1 + q + ∑ i : Fin (k + 1), Rᵢ i
  have hCins (i : ℕ) (hi : i ≤ k) : Cᵢ i ≤ B := by
    have h := Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ Cᵢ j)
      (fun j _ ↦ hCᵢ j) (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (k + 1)))
    dsimp [B]
    linarith
  have hRins (i : ℕ) (hi : i ≤ k) : Rᵢ i ≤ R₀ := by
    have h := Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ Rᵢ j)
      (fun j _ ↦ hRᵢ j) (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (k + 1)))
    dsimp [R₀]
    linarith
  have hR₀q : q < R₀ := by
    dsimp [R₀]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j : Fin (k + 1) ↦ fun _ ↦ hRᵢ j)]
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j : Fin (k + 1) ↦ fun _ ↦ hCᵢ j)]
  have hlim : Tendsto (fun s : ℝ ↦ Cᵢ 0 * Real.exp (-rate * s)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hRate)
    simpa only [Function.comp_def, neg_mul, id_eq, mul_zero] using h.const_mul (Cᵢ 0)
  obtain ⟨q₁, hq₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hb₀))
  let R := max R₀ q₁
  have hRpos : 0 ≤ R := (hq.trans hR₀q.le).trans (le_max_left _ _)
  obtain ⟨C, hC, hcomp⟩ :=
    exists_scaled_coordinate_iteratedFDerivWithin_le hQ hΦ' hK k B
  refine ⟨C, R, hC, hRpos, fun s t ht hs ↦ ?_⟩
  let z := (s, t)
  let ε := Real.exp (-rate * |s|)
  have hε : 0 < ε := Real.exp_pos _
  have hε₁ : ε ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRate.le) (abs_nonneg _))
  have hAbs : R ≤ |s| := by
    cases out
    · exact hs.trans (le_abs_self s)
    · exact (le_neg.mpr hs).trans (neg_le_abs s)
  have hlen : A ∈ 𝓝 s := by
    cases out
    · exact Ici_mem_nhds (hR₀q.trans_le ((le_max_left _ _).trans hs))
    · apply Iic_mem_nhds
      exact hs.trans_lt (neg_lt_neg (hR₀q.trans_le (le_max_left _ _)))
  have hzQ : z ∈ Q := ⟨mem_of_mem_nhds hlen, hKT ht⟩
  have hset : Q =ᶠ[𝓝 z] S := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hlen] with p hp
    exact ⟨fun h ↦ ⟨mem_univ _, h.2⟩, fun h ↦ ⟨hp, h.2⟩⟩
  have hjet (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDerivWithin ℝ i w Q z‖ ≤ Cᵢ i * ε := by
    rw [iteratedFDerivWithin_congr_set hset]
    apply hbᵢ i s t (hKT ht)
    have hRi := (hRins i hi).trans (le_max_left R₀ q₁)
    cases out
    · exact hRi.trans hs
    · exact hs.trans (neg_le_neg hRi)
  have hwsmall : w z ∈ closedBall (0 : W) b₀ := by
    rw [mem_closedBall, dist_zero_right]
    have h := hjet 0 (Nat.zero_le _)
    rw [norm_iteratedFDerivWithin_zero] at h
    exact h.trans ((hq₁ _ ((le_max_right R₀ q₁).trans hAbs)).le)
  have hfwd (p : ℝ × ℝ) (hp : p ∈ Q) : F (p.2, w p) = stripMap vmap p := by
    exact ψ.left_inv (hQmap hp)
  have hsrc : stripMap vmap z ∈ χ.source := by
    rw [← hfwd z hzQ]
    exact (hK'O ⟨ht, hwsmall⟩).2
  refine ⟨hsrc, ?_⟩
  let native (p : ℝ × ℝ) := χ (stripMap vmap p) - χ (endpoint out)
  let cut (p : ℝ × ℝ) := Φ (p.2, w p) - Φ (p.2, 0)
  have hd₁ : ContinuousWithinAt (fun p : ℝ × ℝ ↦ (p.2, w p)) Q z :=
    continuous_snd.continuousWithinAt.prodMk (hw.continuousOn z hzQ)
  have hd₀ : ContinuousWithinAt (fun p : ℝ × ℝ ↦ (p.2, (0 : W))) Q z :=
    continuous_snd.continuousWithinAt.prodMk continuousWithinAt_const
  have hne : native =ᶠ[𝓝[Q] z] cut := by
    filter_upwards [self_mem_nhdsWithin, hd₁.tendsto.eventually (hρone _ ⟨ht, hwsmall⟩),
      hd₀.tendsto.eventually (hρone _ ⟨ht, mem_closedBall_self hb₀.le⟩)] with p hp h₁ h₀
    change χ (stripMap vmap p) - χ (endpoint out) =
      ρ (p.2, w p) • χ (F (p.2, w p)) - ρ (p.2, 0) • χ (F (p.2, 0))
    rw [h₁, h₀, one_smul, one_smul, hfwd p hp, hchord p.2]
  have he : native z = cut z := hne.eq_of_nhdsWithin hzQ
  have hstrip : closedStrip = S := by
    ext p
    exact ⟨fun hp ↦ ⟨mem_univ _, hp⟩, fun hp ↦ hp.2⟩
  rw [hstrip]
  change ‖iteratedFDerivWithin ℝ k native S z‖ ≤ C * ε
  rw [← iteratedFDerivWithin_congr_set hset, hne.iteratedFDerivWithin_eq he]
  exact hcomp hw contDiff_snd.contDiffOn hzQ ht hε hε₁
    (fun i hi ↦ (hjet i hi).trans (mul_le_mul_of_nonneg_right (hCins i hi) hε.le))
    (fun i _ ↦ (norm_iteratedFDerivWithin_strip_snd_le hQ hzQ (hKT ht) i).trans hB)



/-- Centered estimates at two actual constant Hamiltonian chords yield the
existing native asymptotic predicate at exactly the same rate. -/
theorem exponentialChordAsymptotics_of_constant_coordinates (rate : ℝ) (hRate : 0 < rate)
    (hcoords : ∀ out : Bool, ∃ ψ : PartialDiffeomorph I Iᵂ M W ∞,
      (∀ t : ChordInterval, (if out then output else input).val t =
        (if out then output else input).val chordStart) ∧
      (if out then output else input).val chordStart ∈ ψ.source ∧
      ψ ((if out then output else input).val chordStart) = 0 ∧
      ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ T →
        (if out then s ≤ -R else R ≤ s) →
          ‖iteratedFDerivWithin ℝ k (ψ ∘ stripMap u.map) S (s, t)‖ ≤
            C * Real.exp (-rate * |s|)) :
    NativeInterface.ExponentialChordAsymptotics P u rate := by
  let endpoint (out : Bool) := (if out then output else input).val chordStart
  have hEnd : ∀ out t, u.map (if out then chordStart else chordFinish, t) = endpoint out := by
    intro out t
    obtain ⟨ψ, hc, _⟩ := hcoords out
    cases out
    · exact (u.atInput t).trans (hc t)
    · exact (u.atOutput t).trans (hc t)
  have hcoord : ∀ out : Bool, ∃ ψ : PartialDiffeomorph I Iᵂ M W ∞,
      endpoint out ∈ ψ.source ∧ ψ (endpoint out) = 0 ∧
      ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ T →
        (if out then s ≤ -R else R ≤ s) →
          ‖iteratedFDerivWithin ℝ k (ψ ∘ stripMap u.map) S (s, t)‖ ≤
            C * Real.exp (-rate * |s|) := by
    intro out
    obtain ⟨ψ, -, hp, hz, hj⟩ := hcoords out
    exact ⟨ψ, hp, hz, hj⟩
  intro out x₀ K hK hKT hxK k
  obtain ⟨ψ, hconst, -⟩ := hcoords out
  have hx : ∀ t ∈ K, endpoint out ∈ (extChartAt I x₀).source := by
    intro t ht
    have h := hxK t ht
    rwa [hconst] at h
  obtain ⟨C, R, hC, hR, hbound⟩ := compactified_constantEnds_ambient_decay u.map u.smooth
    endpoint hEnd rate hRate hcoord out x₀ K hK hKT hx k
  refine ⟨C, R, hC, hR, fun s t ht hs ↦ ?_⟩
  obtain ⟨hsrc, hj⟩ := hbound s t ht hs
  refine ⟨hsrc, ?_⟩
  have he : (fun z : ℝ × ℝ ↦ extChartAt I x₀ (stripMap u.map z) -
      extChartAt I x₀ ((if out then output else input).val (chordParameter z.2))) =
      (fun z : ℝ × ℝ ↦ extChartAt I x₀ (stripMap u.map z) -
        extChartAt I x₀ (endpoint out)) := by
    funext z
    rw [hconst]
  rw [he]
  exact hj

end JainFirst.Floer.V4
