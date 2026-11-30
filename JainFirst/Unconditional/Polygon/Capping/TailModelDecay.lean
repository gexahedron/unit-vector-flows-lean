module

public import JainFirst.Native.StripAnalysis.GeometricTailFrame
public import JainFirst.Native.StripAnalysis.StripTailModel
public import JainFirst.Native.StripAnalysis.CRCoefficient
public import JainFirst.Native.StripAnalysis.GeometricHalfStripTailModel
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2ActualEndCoefficients
import all JainFirst.Native.StripAnalysis.CRCoefficient
import all JainFirst.Native.StripAnalysis.GeometricHalfStripTailModel

/-!
# The geometric half-strip tail model with its decay to the constant symbol exported

`exists_invertible_geometric_halfStripTailModel_decay`: the conclusion of
`Native.StripAnalysis.exists_invertible_geometric_halfStripTailModel` (an invertible full-strip
model equal to the chart jet symbol beyond a depth) together with the decay of that chart jet
symbol to the constant symbol `stripTailConstantSymbol (J.chartPushforward ψ 0)` deep in the end
(the internal `hClose` of the original proof). Input for Lemma 2 of package C3 (deep replacement
of the end model by the constant model with small operator norm).
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Polygon.Capping

open JainFirst.Native.StripAnalysis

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

theorem exists_invertible_geometric_halfStripTailModel_decay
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
      (stripJetOperator δ (fun b _ ↦ planes b) p model).IsInvertible ∧
      ∀ ε > (0 : ℝ), ∃ L : ℝ, ∀ q ∈ openStrip, L < signedStripTailLength out q →
        ‖stripEndChartJetSymbol J ψ u q -
          stripTailConstantSymbol (J.chartPushforward ψ.toOpenPartialHomeomorph 0)‖ ≤ ε := by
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
  refine ⟨R+1,by linarith,model,?_,hInvM,hClose⟩
  filter_upwards [hModel] with q hq hDeep
  exact hq.trans (literalStripTailSymbol_eq_actual out R (A 0) (stripEndChartJetSymbol J ψ u) hDeep)

end JainFirst.Unconditional.Polygon.Capping
