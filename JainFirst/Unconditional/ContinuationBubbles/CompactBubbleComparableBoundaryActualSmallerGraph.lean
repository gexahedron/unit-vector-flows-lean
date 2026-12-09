module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionCases
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! Fixed compact graph rescaling from a *supplied* physical Hofer
normalization. A smaller-scale probe must not make an unrelated fresh
choice of chart at the same macroscopic puncture. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Y" => (Dart E → Vec3)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IG" => ModelWithCorners.prod IR I
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Actual graph branches, retaining the supplied centres and scales. -/
def CompactSuppliedGraphCases (D' : ContinuationData Ω) (L₀ L₁ : Set X)
    (g : ℕ → ℂ → R2 × X) (p : R2) (c : ℕ → ℂ) (ε : ℕ → ℝ) : Prop :=
  let e : R2 × X → R2 × Y := Prod.map id ι
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
  let K := (L '' closedBall (LInv p) 1) ×ˢ (univ : Set X)
  (Tendsto (fun n ↦ (c n).im / ε n) atTop atTop ∧
    Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop atTop ∧
    PlaneGraphRescalingLimit e J K g c ε) ∨
    (p.2 = 0 ∧ ∃ r ≥ 0, Tendsto (fun n ↦ (c n).im / ε n) atTop (𝓝 r) ∧
      HalfPlaneGraphRescalingLimit e J K ({q : R2 | q.2 = 0} ×ˢ L₀) false r g c ε) ∨
    (p.2 = 1 ∧ ∃ r ≥ 0, Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop (𝓝 r) ∧
      HalfPlaneGraphRescalingLimit e J K ({q : R2 | q.2 = 1} ×ˢ L₁) true r g c ε)

/-- Preserve exact (c/r) data from a native Hofer normalization; only
one further strict original selection is chosen. -/
theorem compact_selected_graph_cases_of_supplied_normalization
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (D' : ContinuationData Ω) (p : R2)
    (hData : CompactBubbleLocalDatum u σ a D' p)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (hcS : ∀ n, c n ∈ complexStrip)
    (hc : Tendsto c atTop (𝓝 (LInv p))) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    (hShrink : Tendsto (fun n ↦ ε n*R n) atTop (𝓝 0))
    (hScale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (Prod.map (id : R2 → R2) ι ∘ compactSelectedPhysicalGraph u σ a n)
        complexStrip (c n)‖ = 1 ∧
      ∀ z ∈ complexStrip, dist (c n) z ≤ ε n*R n →
        ε n * ‖fderivWithin ℝ (Prod.map (id : R2 → R2) ι ∘ compactSelectedPhysicalGraph u σ a n)
          complexStrip z‖ ≤ 2) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ CompactSuppliedGraphCases D' L₀ L₁
      (compactSelectedPhysicalGraph u σ a ∘ κ) p (c ∘ κ) (ε ∘ κ) := by
  obtain ⟨B₀,hM₀,hBL₀,hC₀,hLag₀,hr₀⟩ := hL
  obtain ⟨B₁,hM₁,hBL₁,hC₁,hLag₁,hr₁⟩ := hU
  let _ := hM₀
  let _ := hM₁
  let _ := hBL₀
  let _ := hBL₁
  let _ := hC₀
  let _ := hC₁
  let e : R2 × X → R2 × Y := Prod.map id ι
  let g := compactSelectedPhysicalGraph u σ a
  let hf := (hΩ).isNondegenerate
  let J := continuationPhysicalGraphACS hf D'
  let z₀ := LInv p
  let K := (L '' closedBall z₀ 1) ×ˢ (univ : Set X)
  have hK : IsCompact K := ((isCompact_closedBall _ _).image
    Complex.equivRealProdCLM.continuous).prod isCompact_univ
  have hpK : (p,stripMap (u 0).map (0,0)) ∈ K := by
    refine ⟨⟨z₀,mem_closedBall_self zero_le_one,?_⟩,mem_univ _⟩
    exact Complex.equivRealProdCLM.apply_symm_apply p
  obtain ⟨C,hC,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph Ω J
    (physicalGraph_horizontal hf D') (physicalGraph_vertical_tame hf D') hK
  let base : U := ⟨_, hKU hpK⟩
  let formG := (graphPlaneForm C hC.ne').prod Ω
  let hG : formG.IsNondegenerate := (graphPlane_nondegenerate C hC.ne').prod hf
  let j₀ := Prod.map (graphBoundaryLine 0) B₀.embedding
  let j₁ := Prod.map (graphBoundaryLine 1) B₁.embedding
  have hj₀ : hG.IsLagrangianEmbedding (𝓘(ℝ).prod B₀.model) j₀ :=
    graphProductLabel_isLagrangian C hC.ne' 0 hf hLag₀
  have hj₁ : hG.IsLagrangianEmbedding (𝓘(ℝ).prod B₁.model) j₁ :=
    graphProductLabel_isLagrangian C hC.ne' 1 hf hLag₁
  have hCL₀ : IsClosed (range B₀.embedding) :=
    (isCompact_range hLag₀.isImmersion.contMDiff.continuous).isClosed
  have hCL₁ : IsClosed (range B₁.embedding) :=
    (isCompact_range hLag₁.isImmersion.contMDiff.continuous).isClosed
  have hR₀ : range j₀ = {q : R2 | q.2 = 0} ×ˢ L₀ := (graphProductLabel_range _ _).trans
    (congrArg (fun S ↦ {q : R2 | q.2 = 0} ×ˢ S) hr₀)
  have hR₁ : range j₁ = {q : R2 | q.2 = 1} ×ˢ L₁ := (graphProductLabel_range _ _).trans
    (congrArg (fun S ↦ {q : R2 | q.2 = 1} ×ˢ S) hr₁)
  have hLocal : ∀ᶠ n in atTop,
      ContMDiffOn IC IG ∞ (g n) (complexStrip ∩ ball z₀ 1) ∧
      (∀ z ∈ OpenC ∩ ball z₀ 1, mfderiv IC IG (g n) z Complex.I =
        J (g n z) (mfderiv IC IG (g n) z (1 : ℂ))) ∧
      (∀ z ∈ complexStrip ∩ ball z₀ 1, z.im = 0 → g n z ∈ range j₀) ∧
      (∀ z ∈ complexStrip ∩ ball z₀ 1, z.im = 1 → g n z ∈ range j₁) ∧
      MapsTo (g n) (complexStrip ∩ ball z₀ 1) K := by
    filter_upwards [hData] with n hn
    refine ⟨(compact_bubble_window_graph_smooth u σ a n).mono inter_subset_left,?_,?_,?_,?_⟩
    · intro z hz
      have hOpen : L z ∈ openStrip := hz.1
      have hm := mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hOpen)
        (fun _ hz' ↦ show _ ∈ closedStrip from Ioo_subset_Icc_self hz')
      have hDiff := ((compact_bubble_window_smooth u σ a n).contMDiffAt hm).mdifferentiableAt (by simp)
      exact local_physical_graph_complex_equation hf hDiff (hn z hz).1
    · intro z _ hz
      rw [hR₀]
      exact ⟨hz,compact_bubble_window_trace u σ a n z false hz⟩
    · intro z _ hz
      rw [hR₁]
      exact ⟨hz,compact_bubble_window_trace u σ a n z true hz⟩
    · intro z hz
      exact ⟨mem_image_of_mem _ (ball_subset_closedBall hz.2),mem_univ _⟩
  have he : Isometry e := isometry_id.prodMap (sphereProductInclusion_isometry (Dart E))
  obtain ⟨κ,hκ,hCases⟩ := exists_rescaled_graph_case he
    (compact_bubble_graph_embedding (E := E)).isImmersion hG hj₀ hj₁
    (graphProductLabel_closed 0 hCL₀) (graphProductLabel_closed 1 hCL₁)
    J U base hTame hK hKU hLocal hcS hc hε hε₀ hR hShrink hScale
  refine ⟨κ,hκ,?_⟩
  have hp' : z₀.im = p.2 := congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply p)
  change CompactSuppliedGraphCases D' L₀ L₁ (g ∘ κ) p (c ∘ κ) (ε ∘ κ)
  dsimp only [CompactSuppliedGraphCases]
  rcases hCases with ⟨hl,hr,hΓ⟩ | ⟨he₀,r,hr,hGap,hΓ⟩ | ⟨he₁,r,hr,hGap,hΓ⟩
  · exact Or.inl ⟨hl,hr,hΓ⟩
  · exact Or.inr (Or.inl ⟨hp'.symm.trans he₀,r,hr,hGap,by rw [hR₀] at hΓ; exact hΓ⟩)
  · exact Or.inr (Or.inr ⟨hp'.symm.trans he₁,r,hr,hGap,by rw [hR₁] at hΓ; exact hΓ⟩)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_graph_cases_of_supplied_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_graph_cases_of_supplied_normalization
