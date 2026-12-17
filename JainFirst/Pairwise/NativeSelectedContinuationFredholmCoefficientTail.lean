module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFullChordJet

/-! Read the actual fixed-state coefficient pair at its true full limiting
feature jet. No separate section, principal, weight, or exponential rate
is selected. The closed range of the original coefficient background
already contains the limiting feature. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z] [FiniteDimensional ℝ Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "Endo" => (E →L[ℝ] E)

namespace ContinuationSectionCoefficients

variable {S : SpatialStripTube I (M := M) δ planes}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {a₀ : HilbertParameters}
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}

theorem stateCoefficient_limit_of_fullBackground
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (out : Bool) (a : ℝ → Z) {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail out) (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ᶠ s in tail out, ∀ t ∈ Width, ‖C.background (s,t) - a t‖ ≤ B * ρ s) :
    let J₀ (t : ℝ) : Endo := C.principal (a₀, a t, 0)
    let Z₀ (t : ℝ) : Endo := fderiv ℝ (fun x : E ↦ C.zeroth (a₀, a t, x)) 0
    (∀ t ∈ Width, a t ∈ closure (range C.background)) ∧
    ∃ B' ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
      ‖C.statePrincipal (s,t) - J₀ t‖ + ‖C.statePotential (s,t) - Z₀ t‖ ≤ B' * ρ s := by
  let K := closure (range C.background)
  have hc : IsCompact K := C.background.isBounded_range.isCompact_closure
  have ha (t : ℝ) (ht : t ∈ Width) : a t ∈ K := by
    have H := hρ.const_mul B
    rw [mul_zero] at H
    have hT : Tendsto (fun s : ℝ ↦ C.background (s,t)) (tail out) (𝓝 (a t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) (hTail.mono (fun _ h ↦ h t ht)) H
    let _ : (tail out).NeBot := by
      cases out
      · change (atBot : Filter ℝ).NeBot
        infer_instance
      · change (atTop : Filter ℝ).NeBot
        infer_instance
    exact isClosed_closure.mem_of_tendsto hT (Eventually.of_forall fun s ↦ subset_closure (mem_range_self (s,t)))
  refine ⟨ha, ?_⟩
  let G (q : Z × E) := C.principal (a₀, q)
  let H (q : Z × E) := C.zeroth (a₀, q)
  let U := C.domain ×ˢ ball (0 : E) S.radius
  have hU : IsOpen U := C.domain_open.prod isOpen_ball
  have hG : ContDiffOn ℝ ∞ G U := contDiffOn_coeff_freeze a₀ C.principal_smooth
  have hH : ContDiffOn ℝ ∞ H U := contDiffOn_coeff_freeze a₀ C.zeroth_smooth
  let c (p : Z) := (G (p,0), (fderiv ℝ H (p,0)).comp (ContinuousLinearMap.inr ℝ Z E))
  have hInto : MapsTo (fun p : Z ↦ (p, (0 : E))) C.domain U :=
    fun p hp ↦ ⟨hp, mem_ball_self S.radius_pos⟩
  have hcC : ContDiffOn ℝ ∞ c C.domain :=
    (hG.comp (contDiffOn_id.prodMk contDiffOn_const) hInto).prodMk
      (((hH.fderiv_of_isOpen (m := ∞) hU (by simp)).comp
        (contDiffOn_id.prodMk contDiffOn_const) hInto).clm_comp contDiffOn_const)
  obtain ⟨D,hD,U',hU',hKU',he⟩ := exists_smoothReadout_eq_near_compact hc C.domain_open C.background_mem c hcC
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Z) R).exists_bound_of_continuousOn
    (hD.continuous_fderiv (by simp)).continuousOn
  let M' := max 0 M
  refine ⟨2 * M' * B, by positivity, ?_⟩
  filter_upwards [hTail] with s hst t ht
  let p := C.background (s,t)
  have hp : p ∈ K := subset_closure (mem_range_self (s,t))
  have hq : a t ∈ K := ha t ht
  have hLp : p ∈ closedBall (0 : Z) R := mem_closedBall_zero_iff.mpr (hR p hp)
  have hLq : a t ∈ closedBall (0 : Z) R := mem_closedBall_zero_iff.mpr (hR (a t) hq)
  have hLip : ‖c p - c (a t)‖ ≤ M' * ‖p - a t‖ := by
    rw [← he (hKU' hp), ← he (hKU' hq)]
    exact (convex_closedBall (0 : Z) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hD.differentiable (by simp) z)
      (fun z hz ↦ (hM z hz).trans (le_max_right _ _)) hLq hLp
  have hRef : fderiv ℝ (fun x : E ↦ H (a t,x)) 0 =
      (fderiv ℝ H (a t,0)).comp (ContinuousLinearMap.inr ℝ Z E) := by
    have hx : (a t,(0 : E)) ∈ U := ⟨C.background_mem hq, mem_ball_self S.radius_pos⟩
    have hd := ((hH.differentiableOn (by simp) _ hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hf : HasFDerivAt (fun x : E ↦ (a t,x)) (ContinuousLinearMap.inr ℝ Z E) 0 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id 0)
    exact (hd.comp 0 hf).fderiv
  rw [C.statePotential_readout, hRef]
  change ‖(c p).1 - (c (a t)).1‖ + ‖(c p).2 - (c (a t)).2‖ ≤ _
  have hM' : 0 ≤ M' := le_max_left _ _
  have H := hLip.trans (mul_le_mul_of_nonneg_left (hst t ht) hM')
  exact (add_le_add ((norm_fst_le (c p - c (a t))).trans H)
    ((norm_snd_le (c p - c (a t))).trans H)).trans_eq (by ring)

end ContinuationSectionCoefficients

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
