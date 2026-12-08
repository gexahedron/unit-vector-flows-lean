module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryLocalReadout
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryFixedDisc
import all JainFirst.StripCompactnessRescaling

/-! Actual local fixed-datum boundary extraction for signed escaping
windows. The prelimit maps obey the autonomous equation and label only
on the retained window; no fictitious global solution is required. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000
set_option synthInstance.maxHeartbeats 700000

variable {E H M F H' N Y V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

local notation "R2" => (ℝ × ℝ)
local notation "Ir" => 𝓘(ℝ,R2)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "Ig" => (ModelWithCorners.prod 𝓘(ℝ,R2) I)
local notation "L" => Complex.equivRealProdCLM
local notation "HP" => boundaryHalfPlane

/-- The fixed-pair half-plane normalization yields the actual positive-area
disc on its selected fixed brane, with original physical area budget. -/
theorem exists_native_fixed_boundary_disc_of_local_physical_limit
    (hω : form.IsSymplectic) {ι : M → Y} (hι : IsSmoothEmbedding I 𝓘(ℝ,Y) ∞ ι)
    {j : N → M} (hj : hω.isNondegenerate.IsLagrangianEmbedding I' j) (hCJ : IsClosed (range j))
    (top : Bool) {lo hi : Set M} (hlabel : (if top then hi else lo) = range j)
    (u : ℕ → R2 → M) (hSmooth : ∀ n, ContMDiffOn Ir I ∞ (u n) closedStrip)
    {K : Set M} (hK : IsCompact K) (hConf : ∀ n, MapsTo (u n) closedStrip K)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} {z₀ : ℂ} (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {b : ℝ} (hb : 0 ≤ b)
    (hGap : Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / ε n) atTop (𝓝 b))
    (hEq : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1, LocalContinuationEquation D (u n) (L z))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ ball z₀ 1,
      z.im = (if top then 1 else 0) → u n (L z) ∈ if top then hi else lo)
    {Γ : ℂ → R2 × M} (hΓ : ContMDiffOn Ic Ig ∞ Γ HP)
    (hCR : ∀ z ∈ HP, mfderivWithin Ic Ig Γ HP z Complex.I =
      continuationPhysicalGraphACS hω.isNondegenerate D (Γ z)
        (mfderivWithin Ic Ig Γ HP z (1 : ℂ)))
    {e : R2 × M → V} (he : IsEmbedding e)
    (hNorm : ‖fderivWithin ℝ (e ∘ Γ) HP ((b : ℂ) * Complex.I)‖ = 1)
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ fixedPhysicalGraph (u n) ∘ L ∘ boundaryAffine top (c n).re (ε n))
      (e ∘ Γ) atTop HP)
    (hJets : ∀ a, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1
        (extChartAt Ig a ∘ fixedPhysicalGraph (u n) ∘ L ∘ boundaryAffine top (c n).re (ε n)) HP)
      (iteratedFDerivWithin ℝ 1 (extChartAt Ig a ∘ Γ) HP) atTop
      (HP ∩ Γ ⁻¹' (extChartAt Ig a).source))
    (dens : ℕ → ℂ → ℝ) (hInt : ∀ n, Integrable (dens n)) (hNonneg : ∀ n z, 0 ≤ dens n z)
    (hDensity : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1,
      dens n z = localContinuationDensity D (u n) (L z))
    {U : Set ℂ} (hU : MeasurableSet U) (hNear : U ∈ 𝓝 z₀)
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ q in U, dens n q) ≤ A) :
    let p := L z₀
    let B := if top then hi else lo
    let v := Prod.snd ∘ Γ
    ∃ d : HolomorphicDisc I B (D.complexStructure.freezeSmooth p),
      d.val.Nonconstant ∧ 0 < d.val.area form ∧ d.val.area form ≤ A ∧
      (∀ z ∈ HP, d.val ((z - Complex.I) / (z + Complex.I)) = v z) ∧
      d.val.area form = ∫ z in HP, boundaryAreaDensity form v HP z ∧
      d.val 1 ∈ B ∧ Tendsto v (Bornology.cobounded ℂ ⊓ 𝓟 HP) (𝓝 (d.val 1)) ∧
      MapsTo d.val (closedBall 0 1) K := by
  let G := Diffeomorph.refl Ig (R2 × M) ∞
  let p := L z₀
  let a (n : ℕ) := boundaryAffine top (c n).re (ε n)
  let w (n : ℕ) := fixedPhysicalGraph (u n) ∘ L ∘ a n
  have hCR' : ∀ z ∈ HP, mfderivWithin Ic Ig Γ HP z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hω.isNondegenerate D)
        (Γ z) (mfderivWithin Ic Ig Γ HP z (1 : ℂ)) := by
    simpa only [G, SmoothAlmostComplexStructure.pullback_refl] using hCR
  obtain ⟨hp,hBase,hΓK,hNC,hArea,hBound⟩ := native_boundary_local_graph_readout hω.isNondegenerate G
    he u hSmooth top hK hConf hc hε hε₀ hb hGap hEq hΓ hCR' hNorm hVal hJets
    dens hInt hNonneg hDensity hU hNear hA
  obtain ⟨_,hAffine⟩ := boundaryAffine_original_attaching_point top hc hε hε₀ hGap
  have hTrace' (z : ℂ) (hz : z.im = 0) : Γ z ∈ range (Prod.map (graphBoundaryLine p.2) j) := by
    have hV : Tendsto (fun n ↦ w n z) atTop (𝓝 (Γ z)) :=
      he.isInducing.tendsto_nhds_iff.2 (hVal.tendsto_at (show z ∈ HP from hz.ge))
    have hOut := (continuous_snd.tendsto _).comp hV
    have hAt (n : ℕ) : (a n z).im = (if top then 1 else 0) := by
      cases top <;> simp [a,boundaryAffine,hz]
    have hRight : (Γ z).2 ∈ range j := by
      apply hCJ.mem_of_tendsto hOut
      filter_upwards [hTrace,(hAffine z).eventually (ball_mem_nhds _ one_pos)] with n hn hzn
      rw [← hlabel]
      have hStrip : a n z ∈ complexStrip := by
        change (a n z).im ∈ Icc (0 : ℝ) 1
        rw [hAt n]
        cases top <;> simp
      exact hn _ ⟨hStrip,hzn⟩ (hAt n)
    rw [graphProductLabel_range]
    exact ⟨congrArg Prod.snd (hBase z hz.ge),hRight⟩
  obtain ⟨d,hd,hpos,hRead,hEq,hMark,hKD⟩ := fixed_boundary_disc_of_physical_graph
    hω.isNondegenerate hω.isClosed D hι hj hCJ hlabel hK hΓ hBase hCR hTrace' hΓK hArea hNC
  exact ⟨d,hd,hpos,hEq.trans_le hBound,hRead,hEq,hMark,
    boundary_bubble_tendsto_infinity_mark d.val hRead,hKD⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_fixed_boundary_disc_of_local_physical_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_fixed_boundary_disc_of_local_physical_limit
