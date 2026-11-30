module

public import JainFirst.Native.StripAnalysis.GeometricTailFrame
public import JainFirst.Native.StripAnalysis.StripTailModel
public import JainFirst.Native.StripAnalysis.CRCoefficient
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2ActualEndCoefficients
import all JainFirst.Native.StripAnalysis.CRCoefficient

/-! An actual smooth half-strip with an observed chart profile determines
the full-symbol tail model without any geometric data on the other end. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.StripAnalysis

open Floer
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripChartZerothOrder
  exists_stripChart_coefficients_decay_of_C1 stripClosed_mem_nhds)
open JainFirst.Floer.V4 (contDiffOn_partialChartStructure)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {E V H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

local notation "Point" => (ℝ × ℝ)
local notation "P" => 𝓘(ℝ, Point)
local notation "S" => Floer.closedStrip
local notation "T" => Icc (0 : ℝ) 1
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- The actual coordinate linearization of `w_s + J(w) w_t`, on the
unmodified value and two first derivative slots. -/
@[expose] def stripEndChartJetSymbol (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞) (u : Point → M) (q : Point) : Symbol :=
  stripCRJetCoefficient (stripEndChartPrincipal J ψ u q) (stripEndChartZerothOrder J ψ u q)

omit [CompleteSpace V] [I.Boundaryless] in
theorem stripEndChartJetSymbol_apply (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞) (u : Point → M) (q : Point)
    (a b c : V) :
    stripEndChartJetSymbol J ψ u q (a,b,c) = b +
      stripEndChartPrincipal J ψ u q c + stripEndChartZerothOrder J ψ u q a := rfl

private theorem signedTailThreshold (out : Bool) {P₀ : ℝ → Prop}
    (h : ∀ᶠ s in endFilter out, P₀ s) :
    ∃ R ≥ (0 : ℝ), ∀ q : Point, R < signedStripTailLength out q → P₀ q.1 := by
  cases out
  · obtain ⟨a,ha⟩ := eventually_atTop.mp h
    refine ⟨max 0 a,le_max_left _ _,fun q hq ↦ ha q.1 ?_⟩
    exact (le_max_right 0 a).trans (le_of_lt hq)
  · obtain ⟨a,ha⟩ := eventually_atBot.mp h
    refine ⟨max 0 (-a),le_max_left _ _,fun q hq ↦ ha q.1 ?_⟩
    have hq' : -a < -q.1 := (le_max_right 0 (-a)).trans_lt hq
    linarith

omit [I.Boundaryless] [IsManifold I ∞ M] in
private theorem eventually_closedStrip_local
    (out : Bool) (u : Point → M) (hu : ContMDiffOn P I ∞ u (endHalfStrip out)) :
    ∀ᶠ s in endFilter out, ∀ t ∈ T, MDifferentiableWithinAt P I u S (s,t) := by
  let U : Set Point := {q | 0 < signedStripTailLength out q}
  have hOpen : IsOpen U := isOpen_lt continuous_const (contDiff_signedStripTailLength out).continuous
  have hUS : U ∩ S ⊆ endHalfStrip out := by
    intro q hq
    have hl : 0 < signedStripTailLength out q := hq.1
    cases out
    · exact ⟨hl.le,hq.2⟩
    · exact ⟨neg_nonneg.mp (le_of_lt (show 0 < -q.1 from hl)),hq.2⟩
  have ht : ∀ᶠ s : ℝ in endFilter out, 0 < signedStripTailLength out (s,0) := by
    cases out
    · exact eventually_gt_atTop 0
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
      exact neg_pos.mpr hs
  filter_upwards [ht] with s hs t hT
  have hU : (s,t) ∈ U := by cases out <;> exact hs
  have hq := hUS ⟨hU,hT⟩
  have hN : endHalfStrip out ∈ 𝓝[S] (s,t) := mem_of_superset
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hOpen.mem_nhds hU)) self_mem_nhdsWithin) hUS
  exact (hu.mdifferentiableOn (by simp) _ hq).mono_of_mem_nhdsWithin hN

/-- The actual constant-plane chart of a finite-energy end gives a bounded
invertible full-strip model at the prescribed weight. The model agrees with
the original full symbol sufficiently far down this same signed end. -/
theorem exists_invertible_geometric_halfStripTailModel
    (out : Bool) (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞) (hzero : (0 : V) ∈ ψ.target)
    (u : Point → M) (hu : ContMDiffOn P I ∞ u (endHalfStrip out))
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (endFilter out) (𝓝 0)) {C : ℝ} (hC : 0 < C)
    (hProfile : ∀ᶠ s in endFilter out, ∀ t ∈ T, u (s,t) ∈ ψ.source ∧
      ‖ψ (u (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s,t)‖ ≤ C * ρ s)
    (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (planes : Bool → Submodule ℝ V)
    (hInv : (stripConstantPrincipal (J.chartPushforward ψ.toOpenPartialHomeomorph 0) δ
      (fun b _ ↦ planes b) p).IsInvertible) :
    ∃ R ≥ (1 : ℝ), ∃ model : Lp Symbol ∞ ν,
      (∀ᵐ q ∂ν, R ≤ signedStripTailLength out q → model q = stripEndChartJetSymbol J ψ u q) ∧
      (stripJetOperator δ (fun b _ ↦ planes b) p model).IsInvertible := by
  let w := ψ ∘ u
  let A := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hAs := contDiffOn_partialChartStructure J ψ
  have hA₀ : ContDiffAt ℝ 1 A 0 :=
    (hAs.of_le (by simp)).contDiffAt (ψ.open_target.mem_nhds hzero)
  have hw : ∀ᶠ s in endFilter out, ∀ t ∈ T,
      DifferentiableWithinAt ℝ w S (s,t) ∧
        ‖w (s,t)‖ + ‖fderivWithin ℝ w S (s,t)‖ ≤ C * ρ s := by
    filter_upwards [eventually_closedStrip_local out u hu,hProfile] with s hs hp t ht
    exact ⟨((ψ.mdifferentiableAt (by simp) (hp t ht).1).comp_mdifferentiableWithinAt
      (s,t) (hs t ht)).differentiableWithinAt,(hp t ht).2⟩
  obtain ⟨B,hB,hEst⟩ := exists_stripChart_coefficients_decay_of_C1 A hA₀ w ρ hρ hC hw
  have hClose : ∀ ε > (0 : ℝ), ∃ L : ℝ, ∀ q ∈ openStrip,
      L < signedStripTailLength out q →
        ‖stripEndChartJetSymbol J ψ u q - stripTailConstantSymbol (A 0)‖ ≤ ε := by
    intro ε hε
    have hSmall : ∀ᶠ s in endFilter out, B * ρ s < ε := by
      have h := hρ.const_mul B
      rw [mul_zero] at h
      exact h.eventually (gt_mem_nhds hε)
    obtain ⟨L,_,hL⟩ := signedTailThreshold out (hEst.and hSmall)
    refine ⟨L,fun q hq hl ↦ ?_⟩
    obtain ⟨h1,h2⟩ := hL q hl
    have h := h1 q.2 (Ioo_subset_Icc_self hq)
    have hSymbol := norm_stripTailSymbol_sub_constant_le (stripEndChartJetSymbol J ψ u q)
      (A (w q)) (A 0) (stripChartZerothOrder A w q) (fun v ↦ by
        rcases v with ⟨a,b,c⟩
        exact stripEndChartJetSymbol_apply J ψ u q a b c)
    exact hSymbol.trans ((by linarith [norm_nonneg (fderivWithin ℝ (A ∘ w) S q)] :
      ‖A (w q) - A 0‖ + ‖stripChartZerothOrder A w q‖ ≤ B * ρ q.1).trans h2.le)
  obtain ⟨start,hStart,hDeep⟩ := signedTailThreshold out hProfile
  let U : Set Point := {q | q ∈ openStrip ∧ start < signedStripTailLength out q}
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_lt continuous_const (contDiff_signedStripTailLength out).continuous)
  have hSource : MapsTo u U ψ.source := fun q hq ↦
    (hDeep q hq.2 q.2 (Ioo_subset_Icc_self hq.1)).1
  have hSub : U ⊆ endHalfStrip out := by
    intro q hq
    have hL : 0 < signedStripTailLength out q := hStart.trans_lt hq.2
    have ht : q.2 ∈ T := Ioo_subset_Icc_self hq.1
    cases out
    · exact ⟨hL.le,ht⟩
    · exact ⟨neg_nonneg.mp (le_of_lt (show 0 < -q.1 from hL)),ht⟩
  have hwU : ContDiffOn ℝ ∞ w U := (ψ.contMDiffOn.comp (hu.mono hSub) hSource).contDiffOn
  have hTarget : MapsTo w U ψ.target := fun q hq ↦ ψ.map_source (hSource hq)
  have hP := (hAs.comp hwU hTarget).continuousOn
  have hD : ContinuousOn (fun q ↦ fderivWithin ℝ w S q (0,1)) U := by
    have hs := (hwU.fderiv_of_isOpen (m := ∞) hU (by simp)).continuousOn
    refine (hs.clm_apply (continuousOn_const (c := ((0,1) : Point)))).congr ?_
    intro q hq
    change fderivWithin ℝ w S q (0,1) = fderiv ℝ w q (0,1)
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hq.1)]
  have hD' : ContinuousOn
      (fun q ↦ ContinuousLinearMap.apply ℝ V (fderivWithin ℝ w S q (0,1))) U :=
    (ContinuousLinearMap.apply ℝ V).continuous.comp_continuousOn hD
  have hAD : ContinuousOn (fun q ↦ fderiv ℝ A (w q)) U :=
    (hAs.fderiv_of_isOpen (m := ∞) ψ.open_target (by simp)).continuousOn.comp
      hwU.continuousOn hTarget
  have hZ : ContinuousOn (stripEndChartZerothOrder J ψ u) U := by
    unfold stripEndChartZerothOrder stripChartZerothOrder
    exact hD'.clm_comp hAD
  have hM : ContinuousOn (stripEndChartJetSymbol J ψ u) U :=
    (continuousOn_const.add (hP.clm_comp continuousOn_const)).add (hZ.clm_comp continuousOn_const)
  obtain ⟨R,hR,model,hModel,hInvM⟩ :=
    exists_invertible_literal_stripTailModel out start δ p planes (A 0) (stripEndChartJetSymbol J ψ u)
      hM hClose hInv
  refine ⟨R+1,by linarith,model,?_,hInvM⟩
  filter_upwards [hModel] with q hq hDeep
  exact hq.trans (literalStripTailSymbol_eq_actual out R (A 0) (stripEndChartJetSymbol J ψ u) hDeep)

end JainFirst.Native.StripAnalysis
