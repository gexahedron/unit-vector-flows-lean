module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingPlaneLimit
public import JainFirst.Unconditional.ContinuationBubbles.RescalingOpenHalfPlane
import all JainFirst.StripCompactnessRescaling

/-! The same selected normalized continuation sequence is refined once
through the source trichotomy. Exact graph data are needed only eventually
on its literal local window; a signed escaping sequence need not be a
globally autonomous strip. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- All jets of the literal plane rescaling, for one already selected
sequence and its own Hofer scales. -/
def PlaneGraphRescalingLimit (e : M → W) (J : SmoothAlmostComplexStructure I M)
    (K : Set M) (w : ℕ → ℂ → M) (c : ℕ → ℂ) (ε : ℕ → ℝ) : Prop :=
  ∃ v : ℂ → M, ContMDiff Ic I ∞ v ∧
    (∀ z, mfderiv Ic I v z Complex.I = J (v z) (mfderiv Ic I v z (1 : ℂ))) ∧
    ‖fderiv ℝ (e ∘ v) 0‖ = 1 ∧ (∀ z, v z ∈ K) ∧
    TendstoLocallyUniformly
      (fun n ↦ e ∘ w n ∘ StableExtraction.planeRescale (c n) (ε n))
      (e ∘ v) atTop ∧
    (∀ z a, Tendsto (fun n ↦
      (⟨w n (StableExtraction.planeRescale (c n) (ε n) z),
        mfderiv Ic I (w n ∘ StableExtraction.planeRescale (c n) (ε n)) z a⟩ :
        TangentBundle I M)) atTop (𝓝 ⟨v z,mfderiv Ic I v z a⟩)) ∧
    ∀ p k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (extChartAt I p ∘ w n ∘ StableExtraction.planeRescale (c n) (ε n)))
      (iteratedFDeriv ℝ k (extChartAt I p ∘ v)) atTop (v ⁻¹' (extChartAt I p).source)

/-- Closed-edge jets of the literal signed affine rescaling, with the
actual prescribed label and nonzero derivative at its indicated point. -/
def HalfPlaneGraphRescalingLimit (e : M → W) (J : SmoothAlmostComplexStructure I M)
    (K label : Set M) (upper : Bool) (b : ℝ) (w : ℕ → ℂ → M) (c : ℕ → ℂ) (ε : ℕ → ℝ) : Prop :=
  ∃ v : ℂ → M, ContMDiffOn Ic I ∞ v HP ∧
    (∀ z ∈ HP, mfderivWithin Ic I v HP z Complex.I =
      J (v z) (mfderivWithin Ic I v HP z (1 : ℂ))) ∧
    (∀ z, z.im = 0 → v z ∈ label) ∧
    ‖fderivWithin ℝ (e ∘ v) HP ((b : ℂ) * Complex.I)‖ = 1 ∧ MapsTo v HP K ∧
    TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ w n ∘ boundaryAffine upper (c n).re (ε n)) (e ∘ v) atTop HP ∧
    ∀ p k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ w n ∘ boundaryAffine upper (c n).re (ε n)) HP)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) HP) atTop
      (HP ∩ v ⁻¹' (extChartAt I p).source)

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Dispatch normalized actual graphs through the whole-plane/lower/upper
trichotomy. The output subsequence restricts the original chosen centres
and scales as well as the original selected maps, and identifies the
physical attaching edge in either finite-distance case. -/
theorem exists_rescaled_graph_case
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    {Ω : SmoothTwoForm I M} (hΩ : Ω.IsNondegenerate)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hL₀ : hΩ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hΩ.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed (range j₀)) (hC₁ : IsClosed (range j₁))
    (J : SmoothAlmostComplexStructure I M) (U : Opens M) (base : U)
    (hTame : ∀ x ∈ U, ∀ v ≠ 0, 0 < Ω.eval₂ x v (J x v))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    {w : ℕ → ℂ → M} {z₀ : ℂ}
    (hLocal : ∀ᶠ n in atTop,
      ContMDiffOn Ic I ∞ (w n) (complexStrip ∩ ball z₀ 1) ∧
      (∀ z ∈ {q : ℂ | q.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1,
        mfderiv Ic I (w n) z Complex.I = J (w n z) (mfderiv Ic I (w n) z (1 : ℂ))) ∧
      (∀ z ∈ complexStrip ∩ ball z₀ 1, z.im = 0 → w n z ∈ range j₀) ∧
      (∀ z ∈ complexStrip ∩ ball z₀ 1, z.im = 1 → w n z ∈ range j₁) ∧
      MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop) (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    (hScale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ((Tendsto (fun n ↦ (c (κ n)).im / ε (κ n)) atTop atTop ∧
        Tendsto (fun n ↦ (1-(c (κ n)).im) / ε (κ n)) atTop atTop ∧
        PlaneGraphRescalingLimit e J K (w ∘ κ) (c ∘ κ) (ε ∘ κ)) ∨
      (z₀.im = 0 ∧ ∃ b ≥ 0,
        Tendsto (fun n ↦ (c (κ n)).im / ε (κ n)) atTop (𝓝 b) ∧
        HalfPlaneGraphRescalingLimit e J K (range j₀) false b (w ∘ κ) (c ∘ κ) (ε ∘ κ)) ∨
      (z₀.im = 1 ∧ ∃ b ≥ 0,
        Tendsto (fun n ↦ (1-(c (κ n)).im) / ε (κ n)) atTop (𝓝 b) ∧
        HalfPlaneGraphRescalingLimit e J K (range j₁) true b (w ∘ κ) (c ∘ κ) (ε ∘ κ))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hLocal
  let ν (n : ℕ) := n + N
  have hν : StrictMono ν := fun _ _ h ↦ Nat.add_lt_add_right h _
  obtain ⟨τ,hτ,hCase⟩ := exists_strip_rescaling_trichotomy
    (fun n ↦ hcS (ν n)) (fun n ↦ hε (ν n)) (hε₀.comp hν.tendsto_atTop)
  let ρ := ν ∘ τ
  have hρ := hν.comp hτ
  have hLocal' (n : ℕ) := hN (ρ n) (by dsimp [ρ,ν]; omega)
  have hw (n : ℕ) := (hLocal' n).1
  have hCR (n : ℕ) := (hLocal' n).2.1
  have hTr₀ (n : ℕ) := (hLocal' n).2.2.1
  have hTr₁ (n : ℕ) := (hLocal' n).2.2.2.1
  have hConf (n : ℕ) := (hLocal' n).2.2.2.2
  have hc' := hc.comp hρ.tendsto_atTop
  have hε' (n : ℕ) := hε (ρ n)
  have hε₀' := hε₀.comp hρ.tendsto_atTop
  have hR' := hR.comp hρ.tendsto_atTop
  have hSh' := hShrink.comp hρ.tendsto_atTop
  have hScale' := hρ.tendsto_atTop.eventually hScale
  rcases hCase with ⟨hl,hr⟩ | ⟨b,hb,hbG,_⟩ | ⟨b,hb,hbG,_⟩
  · obtain ⟨σ,v,hσ,hv,hvEq,hvN,hvK,hVal,hTan,hJets⟩ :=
      exists_smooth_plane_graph_limit_of_normalized he.isEmbedding he' J hw hCR hK hConf
        hc' hl hr hε' hε₀' hR' hSh' hScale'
    exact ⟨ρ ∘ σ,hρ.comp hσ,Or.inl ⟨hl.comp hσ.tendsto_atTop,hr.comp hσ.tendsto_atTop,
      v,hv,hvEq,hvN,hvK,hVal,hTan,hJets⟩⟩
  · have hz₀ := im_eq_zero_of_finite_lower_distance hc' hε' hε₀' hbG
    obtain ⟨σ,v,hσ,hv,hvEq,hvTr,hvN,hvK,hVal,hJets⟩ :=
      exists_open_tame_halfPlane_graph_limit_of_normalized he he' hΩ hL₀ hC₀ J U base hTame
        false hw hCR hTr₀ hK hKU hConf (fun n ↦ hcS (ρ n)) hc' hε' hε₀' hR' hSh' hb hbG hScale'
    exact ⟨ρ ∘ σ,hρ.comp hσ,Or.inr (Or.inl ⟨hz₀,b,hb,hbG.comp hσ.tendsto_atTop,
      v,hv,hvEq,hvTr,hvN,hvK,hVal,hJets⟩)⟩
  · have hz₀ := im_eq_one_of_finite_upper_distance hc' hε' hε₀' hbG
    obtain ⟨σ,v,hσ,hv,hvEq,hvTr,hvN,hvK,hVal,hJets⟩ :=
      exists_open_tame_halfPlane_graph_limit_of_normalized he he' hΩ hL₁ hC₁ J U base hTame
        true hw hCR hTr₁ hK hKU hConf (fun n ↦ hcS (ρ n)) hc' hε' hε₀' hR' hSh' hb hbG hScale'
    exact ⟨ρ ∘ σ,hρ.comp hσ,Or.inr (Or.inr ⟨hz₀,b,hb,hbG.comp hσ.tendsto_atTop,
      v,hv,hvEq,hvTr,hvN,hvK,hVal,hJets⟩)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_rescaled_graph_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_rescaled_graph_case
