module

public import JainFirst.Pairwise.CobordismFixedBoundaryEndCoordinates
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeWindowJets
public import JainFirst.Pairwise.CobordismFixedBoundaryRateChartTransfer
public import JainFirst.Floer.V4.PairExistence.ChordStripWindowDomains
import all JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.BoundaryBootstrapRemoval
import all JainFirst.Floer.StripDomain
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Every actual native zero-H tail derivative for a varying time structure

The lower and upper charts are adapted to the different fixed structures
at the two physical boundary times. The interior window sees the original
varying family. Uniform first jets or positive first-jet decay may be
bootstrapped without changing the boundary constraints or the true map.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti TopologicalSpace WithLp
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

namespace JainFirst.Pairwise

open Floer Floer.V4

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "I𝓌" => 𝓘(ℝ, W)
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The actual zero-H limit is uniform over the entire closed time interval. -/
theorem cobordismFixedBoundary_tendsto_actualEnd {form : SmoothTwoForm I M} {A : StripData form}
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0) (out : Bool) :
    Tendsto (stripMap u.map) ((F out) ×ˢ 𝓟 T) (𝓝 ((if out then output else input).val chordStart)) := by
  let g := if out then output else input
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hFace (t : ℝ) (_ : t ∈ T) : g.val (chordParameter t) ∈ ball (g.val chordStart) ε := by
    exact Metric.mem_ball.2 (by
      rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g (chordParameter t), dist_self]
      exact hε)
  obtain ⟨R, _, hR⟩ := u.exists_end_mapsTo_of_isOpen out isCompact_Icc isOpen_ball hFace
  apply eventually_prod_principal_iff.mpr
  cases out
  · exact (eventually_ge_atTop R).mono fun s hs t ht ↦ hR s t ht hs
  · exact (eventually_le_atBot (-R)).mono fun s hs t ht ↦ hR s t ht hs

omit [FiniteDimensional ℝ E] in
private theorem exists_cobordismFixedBoundary_actualTailWindowJets {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord A L₀ L₁} (u₀ : Strip A input output)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0) {x : M}
    {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {χ : PartialDiffeomorph I I𝓌 M W ∞}
    (hxψ : x ∈ ψ.source) (hxχ : x ∈ χ.source) (hzψ : ψ x = 0) (hzχ : χ x = 0)
    (out : Bool) (hlim : Tendsto (stripMap u₀.map) ((F out) ×ˢ 𝓟 T) (𝓝 x))
    {rate C : ℝ} (hrate : 0 ≤ rate) (hC : 0 ≤ C)
    (hC1 : ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      ‖ψ (stripMap u₀.map (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap u₀.map) S (s, t)‖ ≤ C * Real.exp (-rate * |s|))
    (kind : Option Bool) {R : W ≃ₗᵢ[ℝ] W} (hR : Involutive R)
    (htrace : kind ≠ none → ∀ s : ℝ, stripMap u₀.map (s, chordWindowBase kind) ∈ χ.source →
      let w := χ (stripMap u₀.map (s, chordWindowBase kind))
      let B := cobordismFixedBoundary_endComplex A χ (chordWindowBase kind, w)
      R w = w ∧ ∀ v, R (B v) = -B (R v)) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ chordWindowTimes kind,
      ‖iteratedFDerivWithin ℝ k (ψ ∘ stripMap u₀.map) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  let c := chordWindowBase kind
  let u := stripMap u₀.map
  have hu : ContMDiffOn P I ∞ u S := by
    rw [← closedStrip_eq_stripProduct]
    exact u₀.smooth
  let f := χ ∘ u
  let B := cobordismFixedBoundary_endComplex A χ
  have hB : ContDiffOn ℝ ∞ B (univ ×ˢ χ.target) := contDiffOn_cobordismFixedBoundary_endComplex χ
  obtain ⟨d, hd, hdχ⟩ := Metric.mem_nhds_iff.1 (χ.open_target.mem_nhds (hzχ ▸ χ.map_source hxχ))
  let K₀ := closedBall (0 : W) (d / 2)
  have hK₀ : K₀ ⊆ χ.target := (closedBall_subset_ball (half_lt_self hd)).trans hdχ
  obtain ⟨ρ, hρ, _, hρone, _, hρt⟩ := (isCompact_closedBall (0 : W) (d / 2)).exists_contDiff_cutoff_eventuallyEq_one
    χ.open_target hK₀
  let B' (p : ℝ × W) := ρ p.2 • B p
  have hB' : ContDiff ℝ ∞ B' := hB.contDiff_smul_of_tsupport_subset
    (isOpen_univ.prod χ.open_target) (hρ.comp contDiff_snd).contDiffOn
    (fun p hp ↦ ⟨mem_univ _, hρt (tsupport_comp_subset_preimage ρ continuous_snd hp)⟩)
  have hB'eq (t : ℝ) (w : W) (hw : w ∈ K₀) : B' (t, w) = B (t, w) := by
    change ρ w • B (t, w) = B (t, w)
    rw [(hρone w hw).self_of_nhds, one_smul]
  let U := χ.source ∩ χ ⁻¹' ball (0 : W) (d / 2)
  have hU : IsOpen U := χ.contMDiffOn.continuousOn.isOpen_inter_preimage χ.open_source isOpen_ball
  have hxU : x ∈ U := ⟨hxχ, hzχ ▸ mem_ball_self (half_pos hd)⟩
  have hnear' := eventually_prod_principal_iff.mp (hlim.eventually (hU.mem_nhds hxU))
  obtain ⟨r, hr, hnear⟩ := tail_eventually_exists out hnear'
  let Q := (stripEndRay out r) ×ˢ T
  have hQ : Q ⊆ S := fun _ h ↦ ⟨mem_univ _, h.2⟩
  have hmap : MapsTo u Q χ.source := fun z hz ↦ (hnear z.1 hz.1 z.2 hz.2).1
  have hf : ContDiffOn ℝ ∞ f Q := contMDiffOn_iff_contDiffOn.1 (χ.contMDiffOn.comp (hu.mono hQ) hmap)
  have hnearQ : ∀ᶠ s : ℝ in F out, s ∈ stripEndRay out r := by
    cases out
    · exact eventually_ge_atTop r
    · exact eventually_le_atBot (-r)
  have hJsq (z : ℝ × ℝ) (hz : z ∈ Q) (w : W) : B' (z.2, f z) (B' (z.2, f z) w) = -w := by
    have hsrc := hmap hz
    have htar : f z ∈ χ.target := χ.map_source hsrc
    have hK : f z ∈ K₀ := ball_subset_closedBall (hnear z.1 hz.1 z.2 hz.2).2
    rw [hB'eq z.2 _ hK]
    let J := A.complexStructure.freezeSmooth z.2
    have h := (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply χ.toOpenPartialHomeomorph htar
      (χ.mdifferentiableAt (by simp) (χ.map_target htar)) (χ.symm.mdifferentiableAt (by simp) htar) w
    simpa only [B, cobordismFixedBoundary_endComplex, SmoothAlmostComplexStructure.toContMDiff_chartPushforward]
      using h
  have hRayClosed : IsClosed (stripEndRay out r) := by cases out <;> simp [stripEndRay, isClosed_Iic, isClosed_Ici]
  have hRayUnique : UniqueDiffOn ℝ (stripEndRay out r) := by
    cases out <;> simp [stripEndRay, uniqueDiffOn_Iic, uniqueDiffOn_Ici]
  have hClosed : ∀ z ∈ Q, fderivWithin ℝ f Q z (1, 0) =
      -B (z.2, f z) (fderivWithin ℝ f Q z (0, 1)) :=
    (cobordismFixedBoundary_endCoordinateEquation u₀ hZero χ hRayClosed hRayUnique hmap).2
  have hN : ∀ᶠ s : ℝ in F out, stripEndRay out r ∈ 𝓝 s := by
    cases out
    · exact (eventually_gt_atTop r).mono fun _ hs ↦ Ici_mem_nhds hs
    · exact (eventually_lt_atBot (-r)).mono fun _ hs ↦ Iic_mem_nhds hs
  have hcr' : ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      fderivWithin ℝ f S (s, t) (1, 0) + B' (t, f (s, t)) (fderivWithin ℝ f S (s, t) (0, 1)) = 0 := by
    filter_upwards [hnearQ, hN] with s hs hN' t ht
    have hz : (s, t) ∈ Q := ⟨hs, ht⟩
    have hw : f (s, t) ∈ K₀ := ball_subset_closedBall (hnear s hs t ht).2
    have hset : Q = S ∩ Prod.fst ⁻¹' stripEndRay out r := by
      ext z
      exact ⟨fun hz ↦ ⟨⟨mem_univ _, hz.2⟩, hz.1⟩, fun hz ↦ ⟨hz.2, hz.1.2⟩⟩
    have hDerivative : fderivWithin ℝ f Q (s, t) = fderivWithin ℝ f S (s, t) := by
      rw [hset, fderivWithin_inter (continuous_fst.continuousAt.preimage_mem_nhds hN')]
    have h := hClosed (s, t) hz
    change fderivWithin ℝ f Q (s, t) (1, 0) = -B (t, f (s, t)) (fderivWithin ℝ f Q (s, t) (0, 1)) at h
    rw [hDerivative] at h
    rw [hB'eq t _ hw, h]
    exact neg_add_cancel _
  have h0 : ∀ i ≤ (1 : ℕ), ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      ‖iteratedFDerivWithin ℝ i (ψ ∘ stripMap u₀.map) S (s, t)‖ ≤ C' * Real.exp (-rate * |s|) := by
    intro i hi
    refine ⟨C, hC, hC1.mono fun s hs t ht ↦ ?_⟩
    rcases i with _ | i
    · rw [norm_iteratedFDerivWithin_zero]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht)
    · have hzero : i = 0 := by omega
      subst i
      have hd : UniqueDiffWithinAt ℝ S (s, t) :=
        (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) _ ⟨mem_univ _, ht⟩
      change ‖iteratedFDerivWithin ℝ 1 (ψ ∘ stripMap u₀.map) S (s, t)‖ ≤ _
      rw [norm_iteratedFDerivWithin_one _ hd]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht)
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_cobordismFixedBoundary_centeredEndChartJets hxψ hxχ hzψ hzχ hu out hlim
    hrate (show T ⊆ T from Subset.rfl) 0 (fun i hi ↦ h0 i (hi.trans zero_le_one))
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_cobordismFixedBoundary_centeredEndChartJets hxψ hxχ hzψ hzχ hu out hlim
    hrate (show T ⊆ T from Subset.rfl) 1 h0
  have hC' : ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      ‖f (s, t)‖ + ‖fderivWithin ℝ f S (s, t)‖ ≤ (C₀ + C₁) * Real.exp (-rate * |s|) := by
    filter_upwards [hb₀, hb₁] with s hz hd t ht
    have h₀ := hz t ht
    have h₁ := hd t ht
    rw [norm_iteratedFDerivWithin_zero] at h₀
    have huq : UniqueDiffWithinAt ℝ S (s, t) :=
      (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) _ ⟨mem_univ _, ht⟩
    rw [norm_iteratedFDerivWithin_one (χ ∘ u) huq] at h₁
    rw [add_mul]
    exact add_le_add h₀ h₁
  obtain ⟨Ω, K, hK, hKU, hΩ, hwidth, hshape, hcover, hreal⟩ := exists_chordStripWindow_geometry kind
  have hc : c ∈ T := by cases kind with | none => simp [c, chordWindowBase] | some b => cases b <;> simp [c, chordWindowBase]
  have htrace' : ∀ᶠ s : ℝ in F out, ∀ y : ℝ, (y : ℂ) ∈ Ω →
      R (f (s, c)) = f (s, c) ∧ ∀ v, R (B' (c, f (s, c)) v) = -B' (c, f (s, c)) (R v) := by
    filter_upwards [hnearQ] with s hs y hy
    have hw : f (s, c) ∈ K₀ := ball_subset_closedBall (hnear s hs c hc).2
    rw [hB'eq c (f (s, c)) hw]
    exact htrace (hreal y hy) s (hmap (show (s, c) ∈ Q from ⟨hs, hc⟩))
  have hj (i : ℕ) := exists_cobordismFixedBoundary_timeDependentWindowJets hK hKU hΩ hwidth (kind.getD false) c hshape
    hcover hR hB' out hf hcr' (hnearQ.mono fun s hs t ht ↦
      ContinuousLinearMap.ext (hJsq (s, t) ⟨hs, ht⟩)) htrace' hrate (add_nonneg hC₀ hC₁) hC' i
  have htSub : chordWindowTimes kind ⊆ T := by
    cases kind with
    | none => exact Icc_subset_Icc (by norm_num) (by norm_num)
    | some b => cases b <;> exact Icc_subset_Icc (by norm_num) (by norm_num)
  exact exists_cobordismFixedBoundary_centeredEndChartJets hxχ hxψ hzχ hzψ hu out hlim hrate htSub k (fun i _ ↦ hj i)

variable {A₀ A₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀]
  [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ A₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ A₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The literal time-dependent strip has uniform jets at rate zero, or
jets at a positive rate, from corresponding first-jet bounds in one true chart. -/
theorem exists_cobordismFixedBoundary_actualEndAllOrders
    {form : SmoothTwoForm I M} {A : StripData form} {i₀ : N₀ → M} {i₁ : N₁ → M}
    {input output : HamiltonianChord A (range i₀) (range i₁)}
    (hω : form.IsNondegenerate) (h₀ : hω.IsLagrangianEmbedding I₀ i₀) (h₁ : hω.IsLagrangianEmbedding I₁ i₁)
    (u₀ : Strip A input output) (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (out : Bool) {a : N₀} {b : N₁}
    (ha : i₀ a = (if out then output else input).val chordStart)
    (hb : i₁ b = (if out then output else input).val chordStart)
    {ψ : PartialDiffeomorph I I𝓌 M W ∞}
    (hx : (if out then output else input).val chordStart ∈ ψ.source)
    (hzero : ψ ((if out then output else input).val chordStart) = 0)
    {rate C : ℝ} (hrate : 0 ≤ rate) (hC : 0 ≤ C)
    (hC1 : ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      ‖ψ (stripMap u₀.map (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap u₀.map) S (s, t)‖ ≤
        C * Real.exp (-rate * |s|))
    (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      ‖iteratedFDerivWithin ℝ k (ψ ∘ stripMap u₀.map) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  let u := stripMap u₀.map
  let x := (if out then output else input).val chordStart
  have hlim := cobordismFixedBoundary_tendsto_actualEnd u₀ hZero out
  have hlo (s : ℝ) : u (s, 0) ∈ range i₀ := by
    simpa [u, stripMap, chordParameter, chordStart] using u₀.atLower (stripParameter s)
  have hup (s : ℝ) : u (s, 1) ∈ range i₁ := by
    simpa [u, stripMap, chordParameter, chordFinish] using u₀.atUpper (stripParameter s)
  have hl {n : ℕ} (χ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
      (hs : x ∈ χ.source) (hχ : χ x = 0) (upper : Bool) {L : Set M}
      (himg : χ.toOpenPartialHomeomorph.IsImage L (boundaryPlane n))
      (hstd : ∀ v ∈ χ.target ∩ (boundaryPlane n : Set _),
        cobordismFixedBoundary_endComplex A χ (chordWindowBase (some upper), v) = boundaryStandardComplex n)
      (htr : ∀ s : ℝ, u (s, chordWindowBase (some upper)) ∈ L) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ chordWindowTimes (some upper),
        ‖iteratedFDerivWithin ℝ k (ψ ∘ u) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
    let R := boundaryReflection n
    have hR : Involutive R := fun w ↦ by
      apply ofLp_injective (p := 2)
      simp only [R, boundaryReflection_ofLp, neg_neg]
    apply exists_cobordismFixedBoundary_actualTailWindowJets u₀ hZero hx hs hzero hχ out hlim hrate hC hC1 (some upper) hR ?_ k
    intro _ s hs'
    let w := χ (u (s, chordWindowBase (some upper)))
    have hw : w ∈ boundaryPlane n := (himg hs').2 (htr s)
    have ht : w ∈ χ.target := χ.map_source hs'
    change R w = w ∧ ∀ v, R (cobordismFixedBoundary_endComplex A χ (chordWindowBase (some upper), w) v) =
      -cobordismFixedBoundary_endComplex A χ (chordWindowBase (some upper), w) (R v)
    rw [hstd w ⟨ht, hw⟩]
    refine ⟨?_, fun v ↦ ?_⟩
    · apply ofLp_injective (p := 2)
      rw [mem_boundaryPlane] at hw
      simp only [R, boundaryReflection_ofLp, hw, neg_zero]
      exact Prod.ext rfl hw.symm
    · apply ofLp_injective (p := 2)
      simp only [R, boundaryReflection_ofLp, boundaryStandardComplex_ofLp, ofLp_neg,
        Prod.neg_mk, neg_neg]
  obtain ⟨χ₀, hχ₀, hz₀, him₀, _, hstd₀⟩ := exists_lagrangianBoundaryChart hω (A.freezeSmooth_tames 0) h₀ a
  obtain ⟨χ₁, hχ₁, hz₁, him₁, _, hstd₁⟩ := exists_lagrangianBoundaryChart hω (A.freezeSmooth_tames 1) h₁ b
  have hxs₀ : x ∈ χ₀.source := by simpa only [x, ← ha] using hχ₀
  have hzx₀ : χ₀ x = 0 := by simpa only [x, ← ha] using hz₀
  have hxs₁ : x ∈ χ₁.source := by simpa only [x, ← hb] using hχ₁
  have hzx₁ : χ₁ x = 0 := by simpa only [x, ← hb] using hz₁
  obtain ⟨B₀, hB₀, hlow⟩ := hl χ₀ hxs₀ hzx₀ false him₀ hstd₀
    (fun s ↦ by simpa [chordWindowBase] using hlo s)
  obtain ⟨B₁, hB₁, hupp⟩ := hl χ₁ hxs₁ hzx₁ true him₁ hstd₁
    (fun s ↦ by simpa [chordWindowBase] using hup s)
  obtain ⟨Bm, hBm, hmid⟩ := exists_cobordismFixedBoundary_actualTailWindowJets u₀ hZero hx hx hzero hzero out hlim hrate hC hC1
    none (R := LinearIsometryEquiv.refl ℝ W) (fun _ ↦ rfl) (fun hn ↦ (hn rfl).elim) k
  let B := B₀ + B₁ + Bm
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [hlow, hupp, hmid] with s hs₀ hs₁ hsm t ht
  obtain ⟨side, hh⟩ := chordWindowTimes_cover t ht
  cases side with
  | none =>
    exact (hsm t hh).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.exp_nonneg _))
  | some b =>
    cases b
    · exact (hs₀ t hh).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.exp_nonneg _))
    · exact (hs₁ t hh).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.exp_nonneg _))


end JainFirst.Pairwise
