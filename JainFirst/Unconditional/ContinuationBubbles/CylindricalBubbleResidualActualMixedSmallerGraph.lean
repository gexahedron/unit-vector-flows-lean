module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionRescalingCore

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionCore
public import JainFirst.Unconditional.ContinuationBubbles.RescalingSelectedWindows
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphProductLabels
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Unconditional.ContinuationBubbles.RescalingSelectedWindows

/-! The actual normalized plane/lower/upper rescalings on the selected
physical cylindrical windows, with the original Lagrangian labels in
the one real graph gauge used throughout each level. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "Ir" => 𝓘(ℝ,R2)

section General

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod Ir I

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ W] in
/-- The three local graph cases with the supplied physical centre
and width appearing literally in the canonical charts. -/
def SelectedSuppliedPhysicalGraphCases
    (e : R2 × M → W) (J : SmoothAlmostComplexStructure Ig (R2 × M))
    (K : Set (R2 × M)) (lo hi : Set M) (w : ℕ → ℂ → R2 × M) (q : R2)
    (c : ℕ → ℂ) (ε : ℕ → ℝ) : Prop :=
  (Tendsto (fun n ↦ (c n).im / ε n) atTop atTop ∧
    Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop atTop ∧ PlaneGraphRescalingLimit e J K w c ε) ∨
  ((LInv q).im = 0 ∧ ∃ b ≥ 0, Tendsto (fun n ↦ (c n).im / ε n) atTop (𝓝 b) ∧
    HalfPlaneGraphRescalingLimit e J K ({x : R2 | x.2 = 0} ×ˢ lo) false b w c ε) ∨
  ((LInv q).im = 1 ∧ ∃ b ≥ 0, Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop (𝓝 b) ∧
    HalfPlaneGraphRescalingLimit e J K ({x : R2 | x.2 = 1} ×ˢ hi) true b w c ε)

/-- Elliptic plane/lower/upper extraction on supplied Hofer centres
and widths. Keeping the input affine parameters rather than choosing
new Hofer centres preserves the smaller original gap and its anchor. -/
theorem selected_physical_graph_cases_of_supplied_normalization
    (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (a : ℕ → ℝ) {e : R2 × M → W} (he : Isometry e)
    (he' : IsImmersion Ig 𝓘(ℝ,W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hC₀ : IsClosed (range j₀))
    (hC₁ : IsClosed (range j₁)) {lo hi : Set M} (hLo : range j₀ = lo) (hHi : range j₁ = hi)
    {q : R2} (hqS : q ∈ closedStrip) {K : Set M}
    (hInput : SelectedBubbleGraphInput hf D' G u σ a (closedBall q 1) K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop) (hShrink : Tendsto (fun n ↦ ε n*R n) atTop (𝓝 0))
    (hScale : ∀ᶠ n in atTop,
      let w := e ∘ selectedWindowGaugedComplexGraph G u σ a n
      ε n * ‖fderivWithin ℝ w complexStrip (c n)‖ = 1 ∧
        ∀ z ∈ complexStrip, dist (c n) z ≤ ε n*R n →
          ε n * ‖fderivWithin ℝ w complexStrip z‖ ≤ 2)
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u σ a n z).1 = L z)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball q 1,
      (z.im = 0 → (selectedWindowGaugedComplexGraph G u σ a n z).2 ∈ lo) ∧
      (z.im = 1 → (selectedWindowGaugedComplexGraph G u σ a n z).2 ∈ hi)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ StrictMono (σ ∘ κ) ∧
      SelectedSuppliedPhysicalGraphCases e
        (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D'))
        (G.symm '' (closedBall q 1 ×ˢ K)) lo hi
        (selectedWindowGaugedComplexGraph G u σ a ∘ κ) q (c ∘ κ) (ε ∘ κ) := by
  let w := selectedWindowGaugedComplexGraph G u σ a
  let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D')
  let Kg := G.symm '' (closedBall q 1 ×ˢ K)
  obtain ⟨C,hC,U,hKU,hTame⟩ := hInput.tame_neighborhood
  have hq' : LInv q ∈ complexStrip := by
    have hq'' : (L (LInv q)).2 ∈ Icc (0 : ℝ) 1 := by rwa [ContinuousLinearEquiv.apply_symm_apply]
    exact hq''
  have hqA : LInv q ∈ L ⁻¹' closedBall q 1 := by
    change L (LInv q) ∈ closedBall q 1
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact mem_closedBall_self zero_le_one
  let base : U := ⟨w 0 (LInv q),hKU (hInput.graph_confined 0 ⟨hq',hqA⟩)⟩
  let jG₀ := Prod.map (graphBoundaryLine 0) j₀
  let jG₁ := Prod.map (graphBoundaryLine 1) j₁
  have hG₀ := graphProductLabel_isLagrangian C hC.ne' 0 hf hj₀
  have hG₁ := graphProductLabel_isLagrangian C hC.ne' 1 hf hj₁
  have hg₀ : range jG₀ = {x : R2 | x.2 = 0} ×ˢ lo := by
    change range (Prod.map (graphBoundaryLine 0) j₀) = _
    rw [graphProductLabel_range,hLo]
  have hg₁ : range jG₁ = {x : R2 | x.2 = 1} ×ˢ hi := by
    change range (Prod.map (graphBoundaryLine 1) j₁) = _
    rw [graphProductLabel_range,hHi]
  have hLocal : ∀ᶠ n in atTop,
      (∀ z ∈ {r : ℂ | r.im ∈ Ioo (0 : ℝ) 1} ∩ L ⁻¹' ball q 1,
        mfderiv Ic Ig (w n) z Complex.I = J (w n z) (mfderiv Ic Ig (w n) z (1 : ℂ))) ∧
      (∀ z ∈ complexStrip ∩ L ⁻¹' ball q 1, z.im = 0 → w n z ∈ range jG₀) ∧
      (∀ z ∈ complexStrip ∩ L ⁻¹' ball q 1, z.im = 1 → w n z ∈ range jG₁) ∧
      MapsTo (w n) (complexStrip ∩ L ⁻¹' ball q 1) Kg := by
    filter_upwards [hInput.graph_equation,hTrace] with n hn ht
    refine ⟨fun z hz ↦ hn z ⟨hz.1,ball_subset_closedBall hz.2⟩,?_,?_,fun z hz ↦
      hInput.graph_confined n ⟨hz.1,ball_subset_closedBall hz.2⟩⟩
    · intro z hz h0
      rw [hg₀]
      exact ⟨(congrArg Prod.snd (hFirst n z)).trans h0,(ht z hz).1 h0⟩
    · intro z hz h1
      rw [hg₁]
      exact ⟨(congrArg Prod.snd (hFirst n z)).trans h1,(ht z hz).2 h1⟩
  have hLocal' : ∀ᶠ n in atTop,
      ContMDiffOn Ic Ig ∞ (w n) (complexStrip ∩ ball (LInv q) 1) ∧
      (∀ z ∈ {r : ℂ | r.im ∈ Ioo (0 : ℝ) 1} ∩ ball (LInv q) 1,
        mfderiv Ic Ig (w n) z Complex.I = J (w n z) (mfderiv Ic Ig (w n) z (1 : ℂ))) ∧
      (∀ z ∈ complexStrip ∩ ball (LInv q) 1, z.im = 0 → w n z ∈ range jG₀) ∧
      (∀ z ∈ complexStrip ∩ ball (LInv q) 1, z.im = 1 → w n z ∈ range jG₁) ∧
      MapsTo (w n) (complexStrip ∩ ball (LInv q) 1) Kg := by
    filter_upwards [hLocal] with n hn
    have hsub := complexBall_subset_real_preimage q
    exact ⟨(hInput.graph_smooth n).mono inter_subset_left,
      fun z hz ↦ hn.1 z ⟨hz.1,hsub hz.2⟩,
      fun z hz ↦ hn.2.1 z ⟨hz.1,hsub hz.2⟩,
      fun z hz ↦ hn.2.2.1 z ⟨hz.1,hsub hz.2⟩,
      fun z hz ↦ hn.2.2.2 ⟨hz.1,hsub hz.2⟩⟩
  obtain ⟨κ,hκ,hCase⟩ :=
    exists_rescaled_graph_case he he' ((graphPlane_nondegenerate C hC.ne').prod hf) hG₀ hG₁
      (graphProductLabel_closed 0 hC₀) (graphProductLabel_closed 1 hC₁)
      J U base hTame hInput.graph_compact hKU hLocal' hcS hc hε hε₀ hR hShrink hScale
  refine ⟨κ,hκ,hσ.comp hκ,?_⟩
  simpa only [SelectedSuppliedPhysicalGraphCases,graphProductLabel_range,hLo,hHi,J,Kg,w,Function.comp_apply] using hCase

end General

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_physical_graph_cases_of_supplied_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_physical_graph_cases_of_supplied_normalization

