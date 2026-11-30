module

public import JainFirst.Floer.V4.Regularity
public import JainFirst.Unconditional.Polygon.CutObstructionCore
public import JainFirst.Unconditional.Polygon.CutPuncture
import all JainFirst.Floer.V4.Regularity

/-!
# No V4 operator chart at the output-angle cut

`V4.OperatorChart.Realizes` must lift every smooth end-fixed admissible family through the
configuration, and `V4.AnalyticRealization`/`V4.Regularity` demand a realizing chart with
Fredholm derivative at every positive configuration, respectively at every representative of
an isolated orbit.

At a configuration whose output angle is `0` (a *cut representative*), the output puncture
of any realizing chart is stationary to first order (`hasFDerivAt_outputPuncture_of_cut`).
If, in addition, there is an end-fixed admissible family of *solutions* through the
configuration which rotates the output puncture by an amount comparable to `t²` while every
puncture and every map value moves by `O(t²)`, then the lifted zeros of the nonlinear section
are invisible to first order relative to their norm, and a Fredholm derivative is impossible
(`false_of_fredholm_invisible_zeros`).

For the selected block geometry the rotation family `t ↦ (R_{t²} d, u ∘ R_{t²}⁻¹)` has these
properties at every stable arity: its perturbation data and end charts are exactly equivariant
(`descendStablePolygonData_equivariant`, `descendStablePolygonData_endChart_equivariant`).
Those two geometric inputs are the explicit hypotheses below; they are not discharged here.
-/

public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Unconditional.Polygon

open Floer Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

private theorem openDisc_subset_surface' {n : ℕ} (d : PolygonDomain n) :
    openDisc ⊆ d.surface := by
  intro w hw
  have hn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  refine ⟨mem_closedBall_zero_iff.mpr hn.le, ?_⟩
  rintro ⟨i, rfl⟩
  have hp : ‖d.puncture i‖ = 1 := by simp [PolygonDomain.puncture]
  rw [hp] at hn
  exact (lt_irrefl 1) hn

/-- The residual at an interior point only depends on the map near that point. -/
theorem polygonResidual_congr_of_eqOn {n : ℕ} {X : Fin (n + 1) → O} {d : PolygonDomain n}
    {f g : ℂ → M} {w : ℂ} (hw : w ∈ openDisc) (h : EqOn f g d.surface) :
    polygonResidual D (X := X) d f w = polygonResidual D (X := X) d g w := by
  have hev : f =ᶠ[𝓝 w] g := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)
    fun y hy ↦ h (openDisc_subset_surface' d hy)
  have hval : f w = g w := hev.eq_of_nhds
  have hmf : mfderiv 𝓘(ℝ, ℂ) I f w = mfderiv 𝓘(ℝ, ℂ) I g w := hev.mfderiv_eq
  unfold polygonResidual PolygonData.derivative
  rw [hmf, hval]

/-- A ratio estimate: a map differentiable at `0` whose values along a sequence move by
`O(ρ)` with `ρ = o(‖b‖)` has derivative readings `o(‖b‖)`. -/
private theorem tendsto_inv_norm_smul_of_hasFDerivAt {B W : Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : B → W} {T : B →L[ℝ] W} (hg : HasFDerivAt g T 0)
    {b : ℕ → B} (hbt : Tendsto b atTop (𝓝 0)) (hb0 : ∀ k, b k ≠ 0)
    {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k) (C : ℝ)
    (hmove : ∀ᶠ k in atTop, ‖g (b k) - g 0‖ ≤ C * ρ k)
    (hρ : ∀ ε > 0, ∀ᶠ k in atTop, ρ k ≤ ε * ‖b k‖) :
    Tendsto (fun k ↦ ‖b k‖⁻¹ • T (b k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ho := (hg.isLittleO.comp_tendsto hbt).def (by positivity : 0 < ε / 3)
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((ho.and hmove).and (hρ (ε / 3 / (|C| + 1)) (by positivity)))
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hK k hk
  simp only [comp_apply, sub_zero] at h₁
  have hbpos : 0 < ‖b k‖ := norm_pos_iff.2 (hb0 k)
  have hT : ‖T (b k)‖ ≤ ε / 3 * ‖b k‖ + |C| * (ε / 3 / (|C| + 1) * ‖b k‖) := by
    have e : T (b k) = (g (b k) - g 0) - (g (b k) - g 0 - T (b k)) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have : C * ρ k ≤ |C| * (ε / 3 / (|C| + 1) * ‖b k‖) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (hρ0 k)).trans
        (mul_le_mul_of_nonneg_left h₃ (abs_nonneg C))
    linarith
  have hT' : ‖T (b k)‖ < ε * ‖b k‖ := by
    have hq : |C| * (ε / 3 / (|C| + 1)) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_iff₀ hC]
      nlinarith [abs_nonneg C]
    have : |C| * (ε / 3 / (|C| + 1) * ‖b k‖) ≤ ε / 3 * ‖b k‖ := by
      calc |C| * (ε / 3 / (|C| + 1) * ‖b k‖) = (|C| * (ε / 3 / (|C| + 1))) * ‖b k‖ := by ring
        _ ≤ ε / 3 * ‖b k‖ := by gcongr
    nlinarith
  rw [dist_zero_right, norm_smul, norm_inv, norm_norm]
  calc ‖b k‖⁻¹ * ‖T (b k)‖ < ‖b k‖⁻¹ * (ε * ‖b k‖) := by gcongr
    _ = ε := by field_simp

variable {n : ℕ} {X : Fin (n + 2) → O}
  {x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last (n + 1)))}

/-- **Cut obstruction for V4 charts.** Let `u` be a positive configuration with output angle
`0`. Suppose there is an end-fixed admissible one-parameter family of solutions through `u`
which satisfies the premises of the family clause of `Realizes`, moves the output puncture by
at least `c t²`, and moves every puncture and every map value (in a fixed chart) by `O(t²)`.
Then no Banach operator chart realizes `u` with a Fredholm linearization. -/
theorem not_realizes_fredholm_of_cut
    (A : BanachOperatorChart D X) (u : D.Configurations X x z)
    (hcut : u.val.1.angle 0 = 0)
    (V : Set (Fin 1 → ℝ)) (hV : IsOpen V) (h0V : 0 ∈ V)
    (d : (Fin 1 → ℝ) → PolygonDomain (n + 1)) (f : (Fin 1 → ℝ) → ℂ → M)
    (hd : ContDiffOn ℝ ∞ (fun t ↦ (d t).angle) V)
    (hf : ContMDiffOn ((𝓘(ℝ, Fin 1 → ℝ)).prod 𝓘(ℝ, ℂ)) I ∞
      (fun p : (Fin 1 → ℝ) × ℂ ↦ f p.1 p.2) {p | p.1 ∈ V ∧ p.2 ∈ (d p.1).surface})
    (hadm : ∀ t ∈ V, AdmissibleMap D X x z (d t) (f t))
    (hend : ∃ R > (0 : ℝ), ∀ t ∈ V, ∀ i (s τ : ℝ),
      (s, τ) ∈ endHalfStrip (decide (i = 0)) → R ≤ |s| →
      f t (((D.polygonData (n + 1) X (d t)).endChart i).toFun (s, τ)) =
        A.chart.map 0 (((D.polygonData (n + 1) X (A.chart.domain 0)).endChart i).toFun (s, τ)))
    (hd0 : d 0 = A.chart.domain 0) (hf0 : EqOn (f 0) (A.chart.map 0) (d 0).surface)
    (hsol : ∀ t ∈ V, ∀ w ∈ openDisc, polygonResidual D (X := X) (d t) (f t) w = 0)
    (c : ℝ) (hc : 0 < c)
    (hmove0 : ∀ t ∈ V, c * (t 0) ^ 2 ≤ ‖(d t).puncture 0 - (d 0).puncture 0‖)
    (C : ℝ) (hmove : ∀ t ∈ V, ∀ i, ‖(d t).puncture i - (d 0).puncture i‖ ≤ C * (t 0) ^ 2)
    (hmap : ∀ w ∈ openDisc, ∃ Cw : ℝ, ∀ᶠ t in 𝓝 (0 : Fin 1 → ℝ),
      ‖extChartAt I (A.chart.map 0 w) (f t w) -
        extChartAt I (A.chart.map 0 w) (A.chart.map 0 w)‖ ≤ Cw * (t 0) ^ 2) :
    ¬ (OperatorChart.Realizes D A.chart u ∧ A.linearization.IsFredholm) := by
  rintro ⟨hR, hF⟩
  obtain ⟨U, hU, h0U, h0S, -, hC1, hdom0, -, hPdiff, hMdiff, hinj, hobs, -, -, hres, -,
    hlift⟩ := hR
  -- Lift the family.
  obtain ⟨b, hb0, hbC, hbev⟩ := hlift 1 d f V hV h0V hd hf hadm hend hd0 hf0
  have hbcont : Tendsto b (𝓝 0) (𝓝 0) := by
    simpa [hb0] using hbC.continuousAt.tendsto
  -- The nonlinear section vanishes at every lifted solution, and at the centre.
  have hzero : ∀ t ∈ V, ∀ β ∈ U, β ∈ A.chart.smoothParameters →
      A.chart.domain β = d t → EqOn (A.chart.map β) (f t) (d t).surface →
      A.chart.nonlinear β = 0 := by
    intro t ht β hβU hβS hdom hmapβ
    apply hobs
    rw [map_zero]
    funext w
    rw [(hres β hβU hβS).2 w, hdom,
      polygonResidual_congr_of_eqOn D w.property hmapβ, hsol t ht w.val w.property, map_zero]
    rfl
  have hN0 : A.chart.nonlinear 0 = 0 :=
    hzero 0 h0V 0 h0U h0S hd0.symm (fun w hw ↦ (hf0 hw).symm)
  have hN : HasFDerivAt A.chart.nonlinear A.linearization 0 :=
    ((hC1.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by norm_num)).hasFDerivAt
  -- A sequence of parameters tending to zero.
  set tseq : ℕ → Fin 1 → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 1) with htseq
  have htt : Tendsto tseq atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat
  have htpos : ∀ k, 0 < (tseq k 0) ^ 2 := fun k ↦ by
    simp only [htseq]
    positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1 (htt.eventually (hbev.and (hV.mem_nhds h0V)))
  set s : ℕ → Fin 1 → ℝ := fun k ↦ tseq (k + K) with hs
  have hst : Tendsto s atTop (𝓝 0) := (tendsto_add_atTop_iff_nat K).2 htt
  have hsprop : ∀ k, (b (s k) ∈ U ∩ A.chart.smoothParameters ∧
      A.chart.domain (b (s k)) = d (s k) ∧
      EqOn (A.chart.map (b (s k))) (f (s k)) (d (s k)).surface) ∧ s k ∈ V :=
    fun k ↦ hK (k + K) (Nat.le_add_left K k)
  set bs : ℕ → A.source := fun k ↦ b (s k) with hbs
  set ρ : ℕ → ℝ := fun k ↦ (s k 0) ^ 2 with hρdef
  have hρpos : ∀ k, 0 < ρ k := fun k ↦ htpos (k + K)
  have hbst : Tendsto bs atTop (𝓝 0) := hbcont.comp hst
  have hNb : ∀ k, A.chart.nonlinear (bs k) = 0 := fun k ↦
    hzero (s k) (hsprop k).2 (bs k) (hsprop k).1.1.1 (hsprop k).1.1.2 (hsprop k).1.2.1
      (hsprop k).1.2.2
  have hbne : ∀ k, bs k ≠ 0 := by
    intro k hk
    have hdom := (hsprop k).1.2.1
    rw [show b (s k) = 0 from hk, ← hd0] at hdom
    have h := hmove0 (s k) (hsprop k).2
    rw [← hdom, sub_self, norm_zero] at h
    have := mul_pos hc (hρpos k)
    linarith
  -- The output puncture is stationary, so `ρ = o(‖bs‖)`.
  have hcut' : (A.chart.domain 0).angle 0 = 0 := by
    rw [hdom0]
    exact hcut
  have hP0 := hasFDerivAt_outputPuncture_of_cut A.chart.domain hcut' hPdiff
  have hρ : ∀ ε > 0, ∀ᶠ k in atTop, ρ k ≤ ε * ‖bs k‖ := by
    intro ε hε
    have ho := (hP0.isLittleO.comp_tendsto hbst).def (by positivity : 0 < c * ε)
    filter_upwards [ho] with k hk
    simp only [comp_apply, sub_zero, zero_apply] at hk
    have h := hmove0 (s k) (hsprop k).2
    rw [← (hsprop k).1.2.1, hd0] at h
    have : c * ρ k ≤ c * (ε * ‖bs k‖) := by
      have := h.trans hk
      linarith
    exact le_of_mul_le_mul_left this hc
  -- Visibility maps.
  let dM : ∀ w : openDisc, A.source →L[ℝ] E := fun w ↦
    (tangentSpaceCastModel I (A.chart.map 0 w.val)).toContinuousLinearMap ∘L
      mfderiv 𝓘(ℝ, A.source) I (fun β ↦ A.chart.map β w.val) 0 ∘L
      (tangentSpaceCastModel 𝓘(ℝ, A.source) (0 : A.source)).symm.toContinuousLinearMap
  let Vis : Option openDisc → A.source →L[ℝ] ((Fin (n + 2) → ℂ) × E) := fun
    | none => (fderiv ℝ (fun β i ↦ (A.chart.domain β).puncture i) 0).prod 0
    | some w => (0 : A.source →L[ℝ] (Fin (n + 2) → ℂ)).prod (dM w)
  have hVis : ∀ β, (∀ i, Vis i β = 0) → β = 0 := by
    intro β hβ
    apply hinj
    simp only [map_zero]
    refine Prod.ext ?_ (funext fun w ↦ ?_)
    · have := congrArg Prod.fst (hβ none)
      simpa [Vis] using this
    · have := congrArg Prod.snd (hβ (some w))
      exact this
  -- Puncture readings are negligible.
  have hVnone : Tendsto (fun k ↦ ‖bs k‖⁻¹ • Vis none (bs k)) atTop (𝓝 0) := by
    have h := tendsto_inv_norm_smul_of_hasFDerivAt hPdiff.hasFDerivAt hbst hbne
      (fun k ↦ (hρpos k).le) C ?_ hρ
    · have h' := h.prodMk_nhds (tendsto_const_nhds (x := (0 : E)))
      rw [Prod.mk_zero_zero] at h'
      refine h'.congr fun k ↦ ?_
      simp [Vis, Prod.smul_mk]
    · refine Eventually.of_forall fun k ↦ ?_
      rw [(hsprop k).1.2.1, ← hd0]
      refine (pi_norm_le_iff_of_nonneg
        ((norm_nonneg _).trans (hmove (s k) (hsprop k).2 0))).2 fun i ↦ ?_
      simpa using hmove (s k) (hsprop k).2 i
  -- Map readings are negligible at every interior point.
  have hVsome : ∀ w : openDisc,
      Tendsto (fun k ↦ ‖bs k‖⁻¹ • Vis (some w) (bs k)) atTop (𝓝 0) := by
    intro w
    obtain ⟨Cw, hCw⟩ := hmap w.val w.property
    have hM := (hMdiff w).hasMFDerivAt
    have hg : HasFDerivAt
        (fun β ↦ extChartAt I (A.chart.map 0 w.val) (A.chart.map β w.val)) (dM w) 0 := by
      have h2 := hM.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, comp_id] at h2
      exact hasFDerivWithinAt_univ.1 h2
    have h := tendsto_inv_norm_smul_of_hasFDerivAt hg hbst hbne
      (fun k ↦ (hρpos k).le) Cw ?_ hρ
    · have h' := (tendsto_const_nhds (x := (0 : Fin (n + 2) → ℂ))).prodMk_nhds h
      rw [Prod.mk_zero_zero] at h'
      refine h'.congr fun k ↦ ?_
      simp [Vis, Prod.smul_mk]
    · filter_upwards [hst.eventually hCw] with k hk
      have he : A.chart.map (bs k) w.val = f (s k) w.val :=
        (hsprop k).1.2.2 (openDisc_subset_surface' (d (s k)) w.property)
      simp only [hbs] at he ⊢
      rw [he]
      exact hk
  refine false_of_fredholm_invisible_zeros hN hN0 hF Vis hVis bs hbne hbst hNb ?_
  rintro (_ | w)
  · exact hVnone
  · exact hVsome w

end JainFirst.Unconditional.Polygon
