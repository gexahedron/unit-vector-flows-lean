module

public import JainFirst.Floer.V4.PairExistence.ChordNativeDecayTransport
import all JainFirst.Floer.V4.PairExistence.ChordNativeDecayTransport
public import JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
public import JainFirst.Floer.V4.PairExistence.StripChordDecay
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Ambient comparison of the true moving-frame end jets

A smooth ambient readout of the actual Hamiltonian flow preserves the
original order-wise decay from the chord, through both closed strip edges.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace JainFirst.Floer.V4

variable {E H M W F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} (hform : form.IsSymplectic) {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output)

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "Iᵂ" => 𝓘(ℝ, W)
local notation "Iᑫ" => 𝓘(ℝ, ℝ × W)

/-- Every derivative of the geometric ambient difference retains the exact
rate of the actual centered straightened profile. -/
theorem exists_ambientChordJets_of_chordFlow_coordinates (ι : M → F)
    (hι : ContMDiff I 𝓘(ℝ, F) ∞ ι) (rate : ℝ) (hRate : 0 < rate)
    (hcoords : ∀ out : Bool, ∃ ψ : PartialDiffeomorph I Iᵂ M W ∞,
      (if out then output else input).val chordStart ∈ ψ.source ∧
      ψ ((if out then output else input).val chordStart) = 0 ∧
      ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ T →
        (if out then s ≤ -R else R ≤ s) →
          ‖iteratedFDerivWithin ℝ k
            (ψ ∘ stripMap (chordFlowStraightenedMap hform.isNondegenerate u)) S (s, t)‖ ≤
            C * Real.exp (-rate * |s|)) :
    ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ T →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k (fun z : ℝ × ℝ ↦ ι (stripMap u.map z) -
        ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
        C * Real.exp (-rate * |s|) := by
  intro out k
  let K := T
  have hK : IsCompact K := isCompact_Icc
  have hKT : K ⊆ T := Subset.rfl
  obtain ⟨ψ, hψ, hψ0, hJ⟩ := hcoords out
  let g := if out then output else input
  let x := g.val chordStart
  let v := stripMap (chordFlowStraightenedMap hform.isNondegenerate u)
  let w := ψ ∘ v
  have hψsymm : ψ.symm 0 = x := (congrArg ψ.symm hψ0).symm.trans (ψ.left_inv hψ)
  let F (p : ℝ × W) := chordFlow P 0 p.1 (ψ.symm p.2)
  let O := (univ : Set ℝ) ×ˢ ψ.target
  have hF : ContMDiffOn Iᑫ I ∞ F O := by
    change ContMDiffOn Iᑫ I ∞ ((fun p : (ℝ × ℝ) × M ↦ chordFlow P p.1.1 p.1.2 p.2) ∘
      fun p : ℝ × W ↦ ((0, p.1), ψ.symm p.2)) O
    apply (chordFlow_contMDiff P hform.isNondegenerate).comp_contMDiffOn
    have hfst : ContMDiff Iᑫ 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × W → ℝ) := contDiff_fst.contMDiff
    have hsnd : ContMDiff Iᑫ Iᵂ ∞ (Prod.snd : ℝ × W → W) := contDiff_snd.contMDiff
    refine ((contMDiff_const (c := (0 : ℝ))).prodMk hfst).contMDiffOn.prodMk ?_
    exact ψ.symm.contMDiffOn.comp hsnd.contMDiffOn (fun _ h ↦ h.2)
  have hO : IsOpen O := isOpen_univ.prod ψ.open_target
  have hΦ : ContDiffOn ℝ ∞ (ι ∘ F) O := (hι.comp_contMDiffOn hF).contDiffOn
  have hchord (t : ℝ) (ht : t ∈ T) : F (t, 0) = g.val (chordParameter t) := by
    have hpar : (chordParameter t).val = t := congrArg Subtype.val
      (show chordParameter t = ⟨t, ht⟩ from projIcc_of_mem zero_le_one ht)
    have h := chord_eq_flow P hform.isNondegenerate g (chordParameter t)
    rw [hpar] at h
    simpa only [F, hψsymm] using h
  have hKO : K ×ˢ ({0} : Set W) ⊆ O := by
    rintro ⟨t, y⟩ ⟨_, hy⟩
    have h0 : y = 0 := hy
    subst y
    exact ⟨mem_univ _, hψ0 ▸ ψ.map_source hψ⟩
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
  let Φ (p : ℝ × W) := ρ p • (ι ∘ F) p
  have hΦ' : ContDiff ℝ ∞ Φ := hΦ.contDiff_smul_of_tsupport_subset hO hρ.contDiffOn hρO
  let u' := chordFlowStraightenedStrip hform u
  obtain ⟨q, hq, hsource⟩ := u'.exists_end_mapsTo_of_isOpen out isCompact_Icc ψ.open_source (by
    intro t ht
    cases out <;> simpa only [Bool.false_eq_true, ite_false, ite_true,
      chordFlowStraightenedChord_apply] using hψ)
  let A := if out then Iic (-q) else Ici q
  let Q := A ×ˢ T
  have hQ : UniqueDiffOn ℝ Q := by
    cases out
    · exact (uniqueDiffOn_Ici q).prod (uniqueDiffOn_Icc zero_lt_one)
    · exact (uniqueDiffOn_Iic (-q)).prod (uniqueDiffOn_Icc zero_lt_one)
  have hQmap : MapsTo v Q ψ.source := fun z hz ↦ hsource z.1 z.2 hz.2 (by cases out <;> exact hz.1)
  have hw : ContDiffOn ℝ ∞ w Q :=
    contMDiffOn_iff_contDiffOn.mp (ψ.contMDiffOn.comp
      (u'.smooth.mono (fun _ hz ↦ hz.2)) hQmap)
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
  have hfwd (p : ℝ × ℝ) (hp : p ∈ Q) : F (p.2, w p) = stripMap u.map p := by
    change chordFlow P 0 p.2 (ψ.symm (ψ (v p))) = _
    rw [show ψ.symm (ψ (v p)) = v p from ψ.left_inv (hQmap hp)]
    change chordFlow P 0 p.2 (stripMap (chordFlowStraightenedMap hform.isNondegenerate u) p) = _
    rw [stripMap_chordFlowStraightenedMap hform.isNondegenerate u hp.2,
      chordFlow_trans P hform.isNondegenerate, chordFlow_self]
  let native (p : ℝ × ℝ) := ι (stripMap u.map p) - ι (g.val (chordParameter p.2))
  let cut (p : ℝ × ℝ) := Φ (p.2, w p) - Φ (p.2, 0)
  have hd₁ : ContinuousWithinAt (fun p : ℝ × ℝ ↦ (p.2, w p)) Q z :=
    continuous_snd.continuousWithinAt.prodMk (hw.continuousOn z hzQ)
  have hd₀ : ContinuousWithinAt (fun p : ℝ × ℝ ↦ (p.2, (0 : W))) Q z :=
    continuous_snd.continuousWithinAt.prodMk continuousWithinAt_const
  have hne : native =ᶠ[𝓝[Q] z] cut := by
    filter_upwards [self_mem_nhdsWithin, hd₁.tendsto.eventually (hρone _ ⟨ht, hwsmall⟩),
      hd₀.tendsto.eventually (hρone _ ⟨ht, mem_closedBall_self hb₀.le⟩)] with p hp h₁ h₀
    change ι (stripMap u.map p) - ι (g.val (chordParameter p.2)) =
      ρ (p.2, w p) • ι (F (p.2, w p)) - ρ (p.2, 0) • ι (F (p.2, 0))
    rw [h₁, h₀, one_smul, one_smul, hfwd p hp, hchord p.2 hp.2]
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

end JainFirst.Floer.V4

