module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionCore
public import JainFirst.Unconditional.ContinuationBubbles.RescalingSelectedWindows
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphProductLabels
import all JainFirst.StripCompactnessRescaling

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ W] in
/-- Literal local limit on one refinement of the original chosen ordered
subsequence, with actual Hofer scales and either no finite edge or the one
true finite edge, its original label, and all corresponding chart jets. -/
def SelectedPhysicalGraphRescaling
    (e : R2 × M → W) (J : SmoothAlmostComplexStructure Ig (R2 × M))
    (K : Set (R2 × M)) (lo hi : Set M) (σ : ℕ → ℕ)
    (w : ℕ → ℂ → R2 × M) (q : R2) : Prop :=
  ∃ (τ : ℕ → ℕ) (c : ℕ → ℂ) (ε R : ℕ → ℝ),
    StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
    (∀ n, c n ∈ complexStrip) ∧ (∀ n, 0 < ε n) ∧
    Tendsto c atTop (𝓝 (LInv q)) ∧ Tendsto ε atTop (𝓝 0) ∧
    Tendsto R atTop atTop ∧ Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0) ∧
    ((Tendsto (fun n ↦ (c n).im / ε n) atTop atTop ∧
      Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop atTop ∧
      PlaneGraphRescalingLimit e J K (w ∘ τ) c ε) ∨
    ((LInv q).im = 0 ∧ ∃ b ≥ 0,
      Tendsto (fun n ↦ (c n).im / ε n) atTop (𝓝 b) ∧
      HalfPlaneGraphRescalingLimit e J K ({x : R2 | x.2 = 0} ×ˢ lo) false b (w ∘ τ) c ε) ∨
    ((LInv q).im = 1 ∧ ∃ b ≥ 0,
      Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop (𝓝 b) ∧
      HalfPlaneGraphRescalingLimit e J K ({x : R2 | x.2 = 1} ×ˢ hi) true b (w ∘ τ) c ε))

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Package the original native labels as product Lagrangians on the one
tame graph neighborhood. The generic C∞ rescaling now applies to the
actual confined graphs, with no new curvature or compactness premise. -/
theorem selected_physical_graph_rescaling
    (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (a : ℕ → ℝ) {e₀ : M → V} {e : R2 × M → W} (he : Isometry e)
    (he' : IsImmersion Ig 𝓘(ℝ,W) ∞ e) {F : W → V} (hF : ContDiff ℝ 1 F)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hC₀ : IsClosed (range j₀))
    (hC₁ : IsClosed (range j₁)) {lo hi : Set M} (hLo : range j₀ = lo) (hHi : range j₁ = hi)
    {q : R2} (hqS : q ∈ closedStrip) {K : Set M}
    (hInput : SelectedBubbleGraphInput hf D' G u σ a (closedBall q 1) K)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {x : ℕ → R2} (hx : ∀ n, x n ∈ openStrip)
    (hlim : Tendsto x atTop (𝓝 q))
    (hblow : Tendsto (fun n ↦ selectedBubbleWindowGradient e₀ u (σ ∘ τ) (a ∘ τ) n (x n)) atTop atTop)
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u σ a n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (F ∘ (e ∘ selectedWindowGaugedComplexGraph G u σ a n))
      ((e₀ ∘ selectedBubbleWindowMap u σ a n) ∘ L) (complexStrip ∩ L ⁻¹' ball q 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball q 1,
      (z.im = 0 → (selectedWindowGaugedComplexGraph G u σ a n z).2 ∈ lo) ∧
      (z.im = 1 → (selectedWindowGaugedComplexGraph G u σ a n z).2 ∈ hi)) :
    SelectedPhysicalGraphRescaling e
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D'))
      (G.symm '' (closedBall q 1 ×ˢ K)) lo hi σ
      (selectedWindowGaugedComplexGraph G u σ a) q := by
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
  obtain ⟨κ,c,ε,R,hκ,hσκ,hcS,hε,hc,hε₀,hR,hShrink,_,hCase⟩ :=
    exists_selected_window_graph_rescaling u hσ a hτ hx hlim hblow he he'
      ((graphPlane_nondegenerate C hC.ne').prod hf) hG₀ hG₁
      (graphProductLabel_closed 0 hC₀) (graphProductLabel_closed 1 hC₁)
      J U base hTame hInput.graph_compact hKU hInput.graph_smooth hF hRead hLocal
  refine ⟨τ ∘ κ,c,ε,R,hτ.comp hκ,hσκ,hcS,hε,hc,hε₀,hR,hShrink,?_⟩
  simpa only [graphProductLabel_range,hLo,hHi,J,comp_assoc] using hCase

end General

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_physical_graph_rescaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_physical_graph_rescaling

