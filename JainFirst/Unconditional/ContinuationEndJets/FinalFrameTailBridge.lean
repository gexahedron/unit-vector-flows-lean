module

public import JainFirst.Unconditional.ContinuationEndJets.ZeroHTailEngine
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
public import JainFirst.Pairwise.HamiltonianImageStripMaps
public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
public import JainFirst.Floer.V4.PairExistence.ChordDecayTransport
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import all JainFirst.Pairwise.HamiltonianImageStripMaps
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeWindowJets
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Final-time Hamiltonian frame bridge for compact continuation strips

For any compact symplectic manifold `(M, form)` and any full native continuation strip
`u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output` whose datum `D` matches an
ordinary strip datum `P` on the negative (`Iic 0`) or positive (`Ici 1`) collar:

1. Straightening `u.map` to the final-time frame (`vMap := chordToFinalMap P h u.map`) satisfies
   every tail-ray premise of `ZeroHTailEngine` for the zero-Hamiltonian datum
   `chordFinalFrameData P hω` and the moved lower brane `chordFinalLowerBrane P lower`.
2. Applying `exists_zeroHTail_allOrders_of_witness` yields all-order centered Darboux chart jets
   for `vMap` at the pre-chosen rate `W.rate`.
3. Flowing back via `(t, y) ↦ chordFlow P 1 t y` (`exists_finalFrameFlow_transportJets`)
   transports those all-order jets back to the **original unstraightened continuation map**
   `stripMap u.map`, giving both:
   * all-order smooth ambient readout jets toward the actual parametrized end chord `g`;
   * all-order native `extChartAt` exponential chord asymptotics toward `g`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndJets

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Iₚ" => 𝓘(ℝ, Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

section EndFaceLimit

variable {M : Type} [MetricSpace M]

/-- Uniform convergence of any continuous compactified square `vMap : C(ChordInterval × ChordInterval, M)`
to a constant point `x` at the end face (`out = true` → `chordStart`, `out = false` → `chordFinish`),
valid on any metric space `M` (compact or noncompact). -/
theorem tendsto_stripMap_of_constant_endFace (vMap : C(ChordInterval × ChordInterval, M))
    (out : Bool) {x : M}
    (hface : ∀ t : ChordInterval, vMap (if out then chordStart else chordFinish, t) = x) :
    Tendsto (stripMap vMap) ((F out) ×ˢ 𝓟 Width) (𝓝 x) := by
  let eCoord : ChordInterval := if out then chordStart else chordFinish
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hopen : IsOpen (vMap ⁻¹' ball x ε) := isOpen_ball.preimage vMap.continuous
  have hsub : ({eCoord} : Set ChordInterval) ×ˢ (univ : Set ChordInterval) ⊆ vMap ⁻¹' ball x ε := by
    rintro ⟨c, t⟩ ⟨hc, _⟩
    have hc' : c = eCoord := hc
    subst hc'
    change vMap (eCoord, t) ∈ ball x ε
    rw [hface t]
    exact mem_ball_self hε
  obtain ⟨U₁, U₂, hU₁, _, hce, hU₂u, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  have hLim : Tendsto stripParameter (F out) (𝓝 eCoord) := by
    cases out
    · exact stripParameter_tendsto_atTop
    · exact stripParameter_tendsto_atBot
  have hev : ∀ᶠ s in F out, stripParameter s ∈ U₁ :=
    hLim.eventually (hU₁.mem_nhds (hce (mem_singleton eCoord)))
  refine eventually_prod_principal_iff.mpr (hev.mono fun s hs t _ ↦ ?_)
  exact hProd ⟨hs, hU₂u (mem_univ (chordParameter t))⟩

end EndFaceLimit

section Transport

variable {E H M W V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (P : StripData form) (hω : form.IsSymplectic)

private theorem norm_iteratedFDerivWithin_snd_le {Q : Set Point}
    (hQ : UniqueDiffOn ℝ Q) {z : Point} (hz : z ∈ Q) (ht : z.2 ∈ Width) (i : ℕ) :
    ‖iteratedFDerivWithin ℝ i (Prod.snd : Point → ℝ) Q z‖ ≤ 1 := by
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hQ contDiff_snd.contDiffAt hz]
  by_cases hi : i = 0
  · subst i
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [show (Prod.snd : Point → ℝ) = L ∘ id from rfl,
    L.iteratedFDeriv_comp_left contDiffAt_id le_rfl]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (calc
      _ ≤ 1 * ‖iteratedFDeriv ℝ i (id : Point → Point) z‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_snd_le _ _ _) (norm_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using
        norm_iteratedFDeriv_id_le_one (Nat.pos_of_ne_zero hi) z)

/-- General transport from all-order centered chart jets of `chordToFinalMap P h uMap` back to the
original map `stripMap uMap`, for ANY map `χ : M → V` smooth on an open set `O_χ` containing
`g '' K` (unifying both global smooth readouts `ι` and local `extChartAt I x₀` charts). -/
theorem exists_finalFrameFlow_transportJets
    {L₀ L₁ : Set M} {g : HamiltonianChord P L₀ L₁}
    (uMap : C(ChordInterval × ChordInterval, M))
    (hu : ContMDiffOn Iₚ I ∞ (stripMap uMap) closedStrip)
    (out : Bool)
    (hface : ∀ t : ChordInterval, uMap (if out then chordStart else chordFinish, t) = g.val t)
    {ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞}
    (hψ : g.val chordFinish ∈ ψ.source) (hψ0 : ψ (g.val chordFinish) = 0)
    {rate : ℝ} (hRate : 0 < rate)
    (hjets : ∀ k : ℕ, ∃ B ≥ (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ k (ψ ∘ stripMap (chordToFinalMap P hω.isNondegenerate uMap)) S (s, t)‖ ≤
        B * Real.exp (-rate * |s|))
    {χ : M → V} {O_χ : Set M} (hOχ : IsOpen O_χ) (hχ : ContMDiffOn I 𝓘(ℝ, V) ∞ χ O_χ)
    {K : Set ℝ} (hK : IsCompact K) (hKT : K ⊆ Width)
    (hgK : ∀ t ∈ K, g.val (chordParameter t) ∈ O_χ) (k : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t : ℝ, t ∈ K → (if out then s ≤ -R else R ≤ s) →
      stripMap uMap (s, t) ∈ O_χ ∧
      ‖iteratedFDerivWithin ℝ k
        (fun z : Point ↦ χ (stripMap uMap z) - χ (g.val (chordParameter z.2)))
        closedStrip (s, t)‖ ≤ C * Real.exp (-rate * |s|) := by
  let hnd := hω.isNondegenerate
  let vMap := chordToFinalMap P hnd uMap
  let v := stripMap vMap
  let w := ψ ∘ v
  let x := g.val chordFinish
  have hψsymm : ψ.symm 0 = x := (congrArg ψ.symm hψ0).symm.trans (ψ.left_inv hψ)
  let Φmap (p : ℝ × W) := chordFlow P 1 p.1 (ψ.symm p.2)
  let O₀ := (univ : Set ℝ) ×ˢ ψ.target
  let O := O₀ ∩ Φmap ⁻¹' O_χ
  have hΦmap : ContMDiffOn 𝓘(ℝ, ℝ × W) I ∞ Φmap O₀ := by
    change ContMDiffOn 𝓘(ℝ, ℝ × W) I ∞
      ((fun p : (ℝ × ℝ) × M ↦ chordFlow P p.1.1 p.1.2 p.2) ∘
        fun p : ℝ × W ↦ ((1, p.1), ψ.symm p.2)) O₀
    apply (chordFlow_contMDiff P hnd).comp_contMDiffOn
    have hfst : ContMDiff 𝓘(ℝ, ℝ × W) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × W → ℝ) := contDiff_fst.contMDiff
    have hsnd : ContMDiff 𝓘(ℝ, ℝ × W) 𝓘(ℝ, W) ∞ (Prod.snd : ℝ × W → W) := contDiff_snd.contMDiff
    refine ((contMDiff_const (c := (1 : ℝ))).prodMk hfst).contMDiffOn.prodMk ?_
    exact ψ.symm.contMDiffOn.comp hsnd.contMDiffOn (fun _ h ↦ h.2)
  have hO : IsOpen O := hΦmap.continuousOn.isOpen_inter_preimage (isOpen_univ.prod ψ.open_target) hOχ
  have hχΦ : ContDiffOn ℝ ∞ (χ ∘ Φmap) O :=
    contMDiffOn_iff_contDiffOn.mp (hχ.comp (hΦmap.mono inter_subset_left) inter_subset_right)
  have hchord (t : ℝ) (ht : t ∈ Width) : Φmap (t, 0) = g.val (chordParameter t) := by
    have hpar : (chordParameter t).val = t := congrArg Subtype.val
      (show chordParameter t = ⟨t, ht⟩ from projIcc_of_mem zero_le_one ht)
    have h := chord_eq_flow_from_final P hnd g (chordParameter t)
    rw [hpar] at h
    simpa only [Φmap, hψsymm] using h
  have hKO : K ×ˢ ({0} : Set W) ⊆ O := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hy0 : y = 0 := hy
    subst hy0
    refine ⟨⟨mem_univ _, hψ0 ▸ ψ.map_source hψ⟩, ?_⟩
    change Φmap (t, 0) ∈ O_χ
    rw [hchord t (hKT ht)]
    exact hgK t ht
  obtain ⟨U₁, U₂, _, hU₂, hKU₁, h0U₂, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hO hKO
  obtain ⟨b, hb, hbU₂⟩ := Metric.mem_nhds_iff.mp (hU₂.mem_nhds (h0U₂ (mem_singleton 0)))
  let b₀ := b / 2
  have hb₀ : 0 < b₀ := half_pos hb
  let K' := K ×ˢ closedBall (0 : W) b₀
  have hK' : IsCompact K' := hK.prod (isCompact_closedBall _ _)
  have hK'O : K' ⊆ O := fun _ h ↦ hUV ⟨hKU₁ h.1, hbU₂ (closedBall_subset_ball (half_lt_self hb) h.2)⟩
  obtain ⟨ρ, hρ, _, hρone, _, hρO⟩ := hK'.exists_contDiff_cutoff_eventuallyEq_one hO hK'O
  let Φ (p : ℝ × W) := ρ p • (χ ∘ Φmap) p
  have hΦ' : ContDiff ℝ ∞ Φ := hχΦ.contDiff_smul_of_tsupport_subset hO hρ.contDiffOn hρO
  have hv_face (t : ChordInterval) : vMap (if out then chordStart else chordFinish, t) = x := by
    rw [chordToFinalMap_apply, hface t, ← chord_eq_flow_from_final P hnd g t,
      chordFlow_trans P hnd, chordFlow_self]
  have hv_lim : Tendsto v ((F out) ×ˢ 𝓟 Width) (𝓝 x) :=
    tendsto_stripMap_of_constant_endFace vMap out hv_face
  have hnear_src : ∀ᶠ s in F out, ∀ t ∈ Width, v (s, t) ∈ ψ.source :=
    eventually_prod_principal_iff.mp (hv_lim.eventually (ψ.open_source.mem_nhds hψ))
  obtain ⟨q, hq, hsource⟩ := fixedBoundaryWindow_tail_eventually_exists out hnear_src
  let Aset := if out then Iic (-q) else Ici q
  let Q := Aset ×ˢ Width
  have hQ : UniqueDiffOn ℝ Q := by
    cases out
    · exact (uniqueDiffOn_Ici q).prod (uniqueDiffOn_Icc zero_lt_one)
    · exact (uniqueDiffOn_Iic (-q)).prod (uniqueDiffOn_Icc zero_lt_one)
  have hQmap : MapsTo v Q ψ.source := fun z hz ↦ hsource z.1 (by cases out <;> exact hz.1) z.2 hz.2
  have hv_smooth : ContMDiffOn Iₚ I ∞ v closedStrip := chordToFinalMap_smooth P hnd uMap hu
  have hw : ContDiffOn ℝ ∞ w Q :=
    contMDiffOn_iff_contDiffOn.mp (ψ.contMDiffOn.comp (hv_smooth.mono (fun _ hz ↦ hz.2)) hQmap)
  have hJ (i : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
      (if out then s ≤ -R else R ≤ s) →
        ‖iteratedFDerivWithin ℝ i w S (s, t)‖ ≤ C * Real.exp (-rate * |s|) := by
    obtain ⟨C, hC, hev⟩ := hjets i
    obtain ⟨R, hR, hray⟩ := fixedBoundaryWindow_tail_eventually_exists out hev
    exact ⟨C, R, hC, hR, fun s t ht hs ↦ hray s (by cases out <;> exact hs) t ht⟩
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
  obtain ⟨C, hC, hcomp⟩ := exists_scaled_coordinate_iteratedFDerivWithin_le hQ hΦ' hK k B
  refine ⟨C, R, hC, hRpos, fun s t ht hs ↦ ?_⟩
  let z : Point := (s, t)
  let ε := Real.exp (-rate * |s|)
  have hε : 0 < ε := Real.exp_pos _
  have hε₁ : ε ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRate.le) (abs_nonneg _))
  have hAbs : R ≤ |s| := by
    cases out
    · exact hs.trans (le_abs_self s)
    · exact (le_neg.mpr hs).trans (neg_le_abs s)
  have hlen : Aset ∈ 𝓝 s := by
    cases out
    · exact Ici_mem_nhds (hR₀q.trans_le ((le_max_left _ _).trans hs))
    · apply Iic_mem_nhds
      exact hs.trans_lt (neg_lt_neg (hR₀q.trans_le (le_max_left _ _)))
  have hzQ : z ∈ Q := ⟨mem_of_mem_nhds hlen, hKT ht⟩
  have hset : Q =ᶠ[𝓝 z] S := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hlen] with p hp
    exact ⟨fun h ↦ ⟨mem_univ _, h.2⟩, fun h ↦ ⟨hp, h.2⟩⟩
  have hjet (i : ℕ) (hi : i ≤ k) : ‖iteratedFDerivWithin ℝ i w Q z‖ ≤ Cᵢ i * ε := by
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
  have hfwd (p : Point) (hp : p ∈ Q) : Φmap (p.2, w p) = stripMap uMap p := by
    change chordFlow P 1 p.2 (ψ.symm (ψ (v p))) = _
    rw [show ψ.symm (ψ (v p)) = v p from ψ.left_inv (hQmap hp)]
    have h1 := stripMap_chordFromFinalMap P hnd vMap hp.2
    rw [chordFromFinalMap_toFinal] at h1
    exact h1.symm
  have hsrc : stripMap uMap z ∈ O_χ := by
    rw [← hfwd z hzQ]
    exact (hK'O ⟨ht, hwsmall⟩).2
  refine ⟨hsrc, ?_⟩
  let native (p : Point) := χ (stripMap uMap p) - χ (g.val (chordParameter p.2))
  let cut (p : Point) := Φ (p.2, w p) - Φ (p.2, 0)
  have hd₁ : ContinuousWithinAt (fun p : Point ↦ (p.2, w p)) Q z :=
    continuous_snd.continuousWithinAt.prodMk (hw.continuousOn z hzQ)
  have hd₀ : ContinuousWithinAt (fun p : Point ↦ (p.2, (0 : W))) Q z :=
    continuous_snd.continuousWithinAt.prodMk continuousWithinAt_const
  have hne : native =ᶠ[𝓝[Q] z] cut := by
    filter_upwards [self_mem_nhdsWithin, hd₁.tendsto.eventually (hρone _ ⟨ht, hwsmall⟩),
      hd₀.tendsto.eventually (hρone _ ⟨ht, mem_closedBall_self hb₀.le⟩)] with p hp h₁ h₀
    change χ (stripMap uMap p) - χ (g.val (chordParameter p.2)) =
      ρ (p.2, w p) • χ (Φmap (p.2, w p)) - ρ (p.2, 0) • χ (Φmap (p.2, 0))
    rw [h₁, h₀, one_smul, one_smul, hfwd p hp, hchord p.2 hp.2]
  have he : native z = cut z := hne.eq_of_nhdsWithin hzQ
  have hstrip : closedStrip = S := Set.ext fun p ↦ ⟨fun hp ↦ ⟨mem_univ _, hp⟩, fun hp ↦ hp.2⟩
  rw [hstrip]
  change ‖iteratedFDerivWithin ℝ k native S z‖ ≤ C * ε
  rw [← iteratedFDerivWithin_congr_set hset, hne.iteratedFDerivWithin_eq he]
  exact hcomp hw contDiff_snd.contDiffOn hzQ ht hε hε₁
    (fun i hi ↦ (hjet i hi).trans (mul_le_mul_of_nonneg_right (hCins i hi) hε.le))
    (fun i _ ↦ (norm_iteratedFDerivWithin_snd_le hQ hzQ (hKT ht) i).trans hB)

end Transport

section ContinuationEnd

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (hω : form.IsSymplectic)

/-- **Master compact-continuation end-jet theorem**: given a continuation strip `u` whose datum `D`
matches `P` on the end collar (`Iic 0` or `Ici 1`) and a pre-chosen `ZeroHEndRateWitness W` for the
final-time frame `chordFinalFrameData P hω`, the strip `u` satisfies:
1. all-order centered Darboux chart jets in `W.ψ` for `chordToFinalMap P h u.map` at `W.rate`;
2. all-order ambient readout jets toward the actual parametrized end chord `g` for EVERY smooth
   finite-dimensional readout `ι : M → V`;
3. all-order native `extChartAt` exponential chord asymptotics toward `g` for EVERY `x₀ : M` and
   compact `K ⊆ [0, 1]` with `g '' K ⊆ (extChartAt I x₀).source`. -/
theorem exists_compactContinuation_endJets_of_witness
    {D : ContinuationData form} {P : StripData form}
    {lower upper : BraneData I M}
    [lower.model.Boundaryless] [upper.model.Boundaryless]
    [IsManifold lower.model ∞ lower.carrier] [IsManifold upper.model ∞ upper.carrier]
    {L₀ L₁ : Set M}
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hLowLag : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hUpLag : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (out : Bool) {s₀ : ℝ}
    (hExact : D.ExactOnStripData P (cobordismFixedBoundary_endRay out s₀))
    {lowerTrack upperTrack : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (hLowCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀, lowerTrack (stripParameter r) = L₀)
    (hUpCollar : ∀ r ∈ cobordismFixedBoundary_endRay out s₀, upperTrack (stripParameter r) = L₁)
    (u : ContinuationStrip D lowerTrack upperTrack input output)
    (g : HamiltonianChord P L₀ L₁)
    (hg_end : (if out then output else input) = g.val)
    {p : (chordFinalLowerBrane P lower).carrier} {q : upper.carrier}
    (hp : (chordFinalLowerBrane P lower).embedding p = g.val chordFinish)
    (hq : upper.embedding q = g.val chordFinish)
    (W : ZeroHEndRateWitness (finrank ℝ (chordFinalLowerBrane P lower).modelSpace)
      (chordFinalFrameData P hω) (chordFinalLowerBrane P lower).embedding upper.embedding out p q) :
    (∀ k : ℕ, ∃ B ≥ (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ k (W.ψ ∘ stripMap (chordToFinalMap P hω.isNondegenerate u.map)) S (s, t)‖ ≤
        B * Real.exp (-W.rate * |s|)) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (ι : M → V) (_ : ContMDiff I 𝓘(ℝ, V) ∞ ι) (k : ℕ),
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t : ℝ, t ∈ Width → (if out then s ≤ -R else R ≤ s) →
        ‖iteratedFDerivWithin ℝ k
          (fun z : Point ↦ ι (stripMap u.map z) - ι (g.val (chordParameter z.2)))
          closedStrip (s, t)‖ ≤ C * Real.exp (-W.rate * |s|)) ∧
    (∀ (x₀ : M) (K : Set ℝ), IsCompact K → K ⊆ Width →
        (∀ t ∈ K, g.val (chordParameter t) ∈ (extChartAt I x₀).source) →
      ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t : ℝ, t ∈ K → (if out then s ≤ -R else R ≤ s) →
        stripMap u.map (s, t) ∈ (extChartAt I x₀).source ∧
        ‖iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I x₀ (stripMap u.map z) -
            extChartAt I x₀ (g.val (chordParameter z.2)))
          closedStrip (s, t)‖ ≤ C * Real.exp (-W.rate * |s|)) := by
  let hnd := hω.isNondegenerate
  let A' := chordFinalFrameData P hω
  let L₀' := chordFinalLowerBrane P lower
  let vMap := chordToFinalMap P hnd u.map
  let v := stripMap vMap
  have hv_smooth : ContMDiffOn Iₚ I ∞ v closedStrip := chordToFinalMap_smooth P hnd u.map u.smooth
  have hu_face (t : ChordInterval) :
      u.map (if out then chordStart else chordFinish, t) = g.val t := by
    cases out
    · simpa only [Bool.false_eq_true, ite_false, ← hg_end] using u.atInput t
    · simpa only [ite_true, ← hg_end] using u.atOutput t
  have hv_face (t : ChordInterval) :
      vMap (if out then chordStart else chordFinish, t) = L₀'.embedding p := by
    rw [chordToFinalMap_apply, hu_face t, ← chord_eq_flow_from_final P hnd g t,
      chordFlow_trans P hnd, chordFlow_self, hp]
  have hlim : Tendsto v ((F out) ×ˢ 𝓟 Width) (𝓝 (L₀'.embedding p)) :=
    tendsto_stripMap_of_constant_endFace vMap out hv_face
  have hlo (s : ℝ) (hs : s ∈ cobordismFixedBoundary_endRay out s₀) : v (s, 0) ∈ range L₀'.embedding := by
    change v (s, 0) ∈ L₀'.support
    rw [chordFinalLowerBrane_support, hL₀]
    change chordFlow P (chordParameter 0).val 1 (u.map (stripParameter s, chordParameter 0)) ∈
      chordFlow P 0 1 '' L₀
    have h0 : chordParameter (0 : ℝ) = chordStart := by ext; simp [chordParameter, projIcc]
    rw [h0]
    exact ⟨u.map (stripParameter s, chordStart), hLowCollar s hs ▸ u.atLower (stripParameter s), rfl⟩
  have hup (s : ℝ) (hs : s ∈ cobordismFixedBoundary_endRay out s₀) : v (s, 1) ∈ range upper.embedding := by
    change v (s, 1) ∈ upper.support
    rw [hL₁]
    have h1 : chordParameter (1 : ℝ) = chordFinish := by ext; simp [chordParameter, projIcc]
    change chordFlow P (chordParameter 1).val 1 (u.map (stripParameter s, chordParameter 1)) ∈ L₁
    rw [h1, show (chordFinish : ℝ) = 1 from rfl, chordFlow_self]
    exact hUpCollar s hs ▸ u.atUpper (stripParameter s)
  have hdt_eq (z : Point) (hz : z.1 ∈ cobordismFixedBoundary_endRay out s₀) :
      stripTimeDerivative P u.map z = continuationTimeDerivative D u.map z := by
    unfold stripTimeDerivative continuationTimeDerivative
    have hH : (fun y ↦ P.hamiltonian (z.2, y)) = (fun y ↦ D.hamiltonian (z, y)) :=
      funext fun y ↦ (hExact.hamiltonian z.1 hz z.2 y).symm
    rw [hH]
  have hcr : ∀ z ∈ cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A'.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0 := by
    intro z hz
    have hu_res : chordFrameResidual P (chordFromFinalMap P hnd vMap) z = 0 := by
      rw [chordFromFinalMap_toFinal]
      unfold chordFrameResidual
      rw [hdt_eq z hz.1, ← hExact.complexStructure z.1 hz.1 z.2 (stripMap u.map z)]
      exact u.equation z hz.2
    have hv_res := (chordFromFinalMap_residual_eq_zero_iff P hω vMap hv_smooth hz.2).1 hu_res
    unfold chordFrameResidual at hv_res
    rwa [chordFinalFrameData_timeDerivative] at hv_res
  have heInt : IntegrableOn (stripSymplecticAreaDensity form v)
      (cobordismFixedBoundary_endRay out s₀ ×ˢ Width) := by
    have hmeas_ray : MeasurableSet (cobordismFixedBoundary_endRay out s₀) := by
      cases out
      · exact measurableSet_Ici
      · exact measurableSet_Iic
    have hμ : (volume : Measure Point).restrict (cobordismFixedBoundary_endRay out s₀ ×ˢ Width) =
        volume.restrict (cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        restrict_Ioo_eq_restrict_Icc]
    rw [IntegrableOn, hμ]
    have hsub : cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1 ⊆ openStrip := fun _ hz ↦ hz.2
    refine (u.finiteEnergy.mono_set hsub).congr ?_
    filter_upwards [ae_restrict_mem (hmeas_ray.prod measurableSet_Ioo)] with z hz
    have hS_nhds : S ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.2)
        (fun _ hw ↦ ⟨mem_univ _, Ioo_subset_Icc_self hw⟩)
    have h1 := chordFromFinalMap_density P hω vMap hv_smooth hz.2
    rw [chordFromFinalMap_toFinal] at h1
    have h2 : stripDensity P u.map z = continuationDensity D u.map z := by
      unfold stripDensity continuationDensity
      rw [hdt_eq z hz.1]
    have h3 : stripDensity A' vMap z = stripSymplecticAreaDensity form v z := by
      unfold stripDensity
      rw [chordFinalFrameData_timeDerivative, stripSymplecticAreaDensity, mfderivWithin_of_mem_nhds hS_nhds]
      exact form.eval₂_apply _ _ _
    exact (h2.symm.trans h1).trans h3
  have hChart := fun k ↦ exists_zeroHTail_allOrders_of_witness hω A' (fun _ _ ↦ rfl)
    (chordFlowForward_lagrangianEmbedding P hω hLowLag) hUpLag out (hp.trans hq.symm) W
    hv_smooth hlim hlo hup hcr heInt k
  refine ⟨hChart, ?_, ?_⟩
  · intro V _ _ _ ι hι k
    obtain ⟨C, R, hC, hR, hbound⟩ := exists_finalFrameFlow_transportJets P hω u.map u.smooth out
      hu_face (hp ▸ W.hx) (hp ▸ W.hcenter) W.rate_pos hChart isOpen_univ hι.contMDiffOn
      isCompact_Icc Subset.rfl (fun _ _ ↦ mem_univ _) k
    exact ⟨C, R, hC, hR, fun s t ht hs ↦ (hbound s t ht hs).2⟩
  · intro x₀ K hK hKT hgK k
    exact exists_finalFrameFlow_transportJets P hω u.map u.smooth out
      hu_face (hp ▸ W.hx) (hp ▸ W.hcenter) W.rate_pos hChart
      (isOpen_extChartAt_source x₀) ((extChartAt_source I x₀).symm ▸ contMDiffOn_extChartAt (I := I) (x := x₀))
      hK hKT hgK k

end ContinuationEnd

end JainFirst.Unconditional.ContinuationEndJets
