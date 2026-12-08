module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionRescalingCore
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryLocalReadout
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryFixedDisc
import all JainFirst.Unconditional.ContinuationBubbles.RescalingSelectedWindows

/-! The boundary readback of a genuine selected normalized half-plane.
The geometric disc closure consumes the exact frozen trace; its area
is paid by the original physical mass, not graph energy. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "Ir" => 𝓘(ℝ,R2)
local notation "HP" => boundaryHalfPlane
local notation "OpenC" => {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod Ir I

/-- A genuine physical disc and its exact original frozen trace, original
area, and marked value at the half-plane point at infinity. -/
def SelectedPhysicalDiscAt (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    (p : R2) (label K : Set M) (A : ℝ) (Γ : ℂ → R2 × M) : Prop :=
  let v := fun z ↦ (G (Γ z)).2
  ∃ d : HolomorphicDisc I label (D'.complexStructure.freezeSmooth p),
    d.val.Nonconstant ∧ 0 < d.val.area form ∧ d.val.area form ≤ A ∧
    (∀ z ∈ HP, d.val ((z - Complex.I) / (z + Complex.I)) = v z) ∧
    d.val.area form = ∫ z in HP, boundaryAreaDensity form v HP z ∧
    d.val 1 ∈ label ∧ Tendsto v (Bornology.cobounded ℂ ⊓ 𝓟 HP) (𝓝 (d.val 1)) ∧
    MapsTo d.val (closedBall 0 1) K

omit [I.Boundaryless] in
/-- The exact native mass and graph readback feed geometric terminal
disc closure. Its only geometric argument supplies the already frozen
ambient trace and the corresponding disc at the same physical point. -/
theorem selected_native_disc_of_halfPlane_graph
    (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {e : R2 × M → W} (he : IsEmbedding e)
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ a n) closedStrip K)
    (hInput : SelectedBubbleGraphInput hf D' G u σ a (closedBall q 1) K)
    (top : Bool) (T label : Set M)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {c : ℕ → ℂ} {ε : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q))) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {b : ℝ} (hb : 0 ≤ b)
    (hGap : Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / ε n) atTop (𝓝 b))
    (hLimit : HalfPlaneGraphRescalingLimit e
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D'))
      (G.symm '' (closedBall q 1 ×ˢ K)) ({x : R2 | x.2 = if top then 1 else 0} ×ˢ T)
      top b (selectedWindowGaugedComplexGraph G u σ a ∘ τ) c ε)
    {U : Set ℂ} (hU : MeasurableSet U) (hNear : U ∈ 𝓝 (LInv q))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, selectedShiftedBubbleDensity u σ a n z) ≤ A)
    (hFinish : ∀ {Γ : ℂ → R2 × M},
      (L (LInv q)).2 = (if top then 1 else 0) → ContMDiffOn Ic Ig ∞ Γ HP →
      (∀ z ∈ HP, (G (Γ z)).1 = L (LInv q)) →
      (∀ z ∈ HP, mfderivWithin Ic Ig Γ HP z Complex.I =
        SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D')
          (Γ z) (mfderivWithin Ic Ig Γ HP z (1 : ℂ))) →
      (∀ z, z.im = 0 → (Γ z).2 ∈ T) →
      MapsTo (fun z ↦ (G (Γ z)).2) HP K →
      IntegrableOn (boundaryAreaDensity form (fun z ↦ (G (Γ z)).2) HP) HP →
      (∃ x ∈ HP, ∃ y ∈ HP, Γ x ≠ Γ y) →
      ∃ d : HolomorphicDisc I label (D'.complexStructure.freezeSmooth (L (LInv q))),
        d.val.Nonconstant ∧ 0 < d.val.area form ∧
        (∀ z ∈ HP, d.val ((z - Complex.I) / (z + Complex.I)) = (G (Γ z)).2) ∧
        d.val.area form = ∫ z in HP, boundaryAreaDensity form (fun z ↦ (G (Γ z)).2) HP z ∧
        d.val 1 ∈ label ∧ MapsTo d.val (closedBall 0 1) K) :
    ∃ Γ : ℂ → R2 × M, ContMDiffOn Ic Ig ∞ Γ HP ∧
      SelectedPhysicalDiscAt D' G (L (LInv q)) label K A Γ ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ selectedWindowGaugedComplexGraph G u σ a (τ n) ∘
          boundaryAffine top (c n).re (ε n)) (e ∘ Γ) atTop HP ∧
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt Ig p ∘ selectedWindowGaugedComplexGraph G u σ a (τ n) ∘
          boundaryAffine top (c n).re (ε n)) HP)
        (iteratedFDerivWithin ℝ k (extChartAt Ig p ∘ Γ) HP) atTop
        (HP ∩ Γ ⁻¹' (extChartAt Ig p).source) := by
  obtain ⟨Γ,hΓ,hCR,hTrace,hNorm,_,hVal,hJets⟩ := hLimit
  let v (n : ℕ) := selectedBubbleWindowMap u σ a (τ n)
  let d (n : ℕ) := selectedShiftedBubbleDensity u σ a (τ n)
  have hV (n : ℕ) : ContMDiffOn Ir I ∞ (v n) closedStrip :=
    (u (σ (τ n))).compactStripShift_smooth (a (τ n))
  have hLocal : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball (LInv q) 1,
      LocalContinuationEquation D' (v n) (L z) ∧ d n z = localContinuationDensity D' (v n) (L z) := by
    filter_upwards [hτ.tendsto_atTop.eventually hInput.native] with n hn z hz
    exact hn z ⟨hz.1,ball_subset_closedBall (complexBall_subset_real_preimage q hz.2)⟩
  obtain ⟨hp,hBase,hGK,hNC,hArea,hCost⟩ := native_boundary_local_graph_readout (D := D') hf G
    he v hV top hK (fun n ↦ hConf (τ n)) hc hε hε₀ hb hGap
    (hLocal.mono fun n hn z hz ↦ (hn z hz).1)
    hΓ hCR hNorm hVal (fun p ↦ hJets p 1)
    d (fun n ↦ (selected_shifted_bubble_density_control u σ a (τ n)).1)
    (fun n ↦ (selected_shifted_bubble_density_control u σ a (τ n)).2.1)
    (hLocal.mono fun n hn z hz ↦ (hn z hz).2) hU hNear (hτ.tendsto_atTop.eventually hA)
  obtain ⟨disc,hDisc,hPos,hMap,hMass,hMark,hKD⟩ := hFinish hp hΓ hBase hCR
    (fun z hz ↦ (hTrace z hz).2) hGK hArea hNC
  exact ⟨Γ,hΓ,⟨disc,hDisc,hPos,hMass.trans_le hCost,hMap,hMass,hMark,
    boundary_bubble_tendsto_infinity_mark disc.val hMap,hKD⟩,hVal,hJets⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_native_disc_of_halfPlane_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_native_disc_of_halfPlane_graph

