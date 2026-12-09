module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionNormalization
public import JainFirst.Unconditional.ContinuationBubbles.InteriorLocalSphere
public import JainFirst.Unconditional.ContinuationBubbles.RescalingCases
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsNativeData
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.CompactGraphTame
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! The literal compact selected maps use an honest product of the source
line with the original fixed brane at each boundary. Both exact autonomous
ends use only their original local coefficients, as does the central window. -/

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

/-- Exact local approximant PDE and energy of the actual horizontally
selected source. Both are on the same eventual literal window. -/
def CompactBubbleLocalDatum
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (D' : ContinuationData Ω) (p : R2) : Prop :=
  ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball (LInv p) 1,
    let w := selectedBubbleWindowMap u σ a n
    LocalContinuationEquation D' w (L z) ∧
      selectedShiftedBubbleDensity u σ a n z = localContinuationDensity D' w (L z)

theorem compact_bubble_zero_shift_local
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (p : R2) :
    CompactBubbleLocalDatum u σ (fun _ ↦ 0) D p :=
  Eventually.of_forall fun n _ hz ↦ selected_bubble_central_native_data u σ n hz.1

theorem compact_bubble_signed_local
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (positive : Bool)
    (ha : Tendsto a atTop (if positive then atTop else atBot)) (p : R2) :
    CompactBubbleLocalDatum u σ a (ContinuationData.ofStripData (if positive then Ppos else Pneg)) p := by
  let z₀ := LInv p
  have hmag (z : ℂ) (hz : z ∈ ball z₀ 1) : |z.re - z₀.re| < 1 := by
    have hn : ‖z - z₀‖ < 1 := by simpa only [mem_ball,dist_eq_norm] using hz
    exact lt_of_le_of_lt (by simpa only [sub_re] using abs_re_le_norm (z-z₀)) hn
  change ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1, _
  cases positive with
  | false =>
    change Tendsto a atTop atBot at ha
    filter_upwards [ha.eventually (eventually_le_atBot (-1-z₀.re))] with n hn z hz
    exact selected_bubble_native_data_at_exact_end u σ a n (F.family.exact_negative b) hz.1
      (show z.re + a n ≤ 0 from by linarith [(abs_lt.mp (hmag z hz.2)).2])
  | true =>
    change Tendsto a atTop atTop at ha
    filter_upwards [ha.eventually (eventually_ge_atTop (2-z₀.re))] with n hn z hz
    exact selected_bubble_native_data_at_exact_end u σ a n (F.family.exact_positive b) hz.1
      (show 1 ≤ z.re + a n from by linarith [(abs_lt.mp (hmag z hz.2)).1])

/-- The same native compact family gives a whole plane or either closed
half-plane in its actual selected physical graph. The graph area used
only for local analytic estimates does not replace native bubble mass. -/
theorem compact_selected_graph_cases
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {Z : Finset R2} {v : R2 → X}
    (h : NativeSelectedBubbleWindows u σ a δ univ Z v) {p : R2} (hp : p ∈ Z)
    (D' : ContinuationData Ω) (hData : CompactBubbleLocalDatum u σ a D' p) :
    let e : R2 × X → R2 × Y := Prod.map id ι
    let g := compactSelectedPhysicalGraph u σ a
    let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
    let K := (L '' closedBall (LInv p) 1) ×ˢ (univ : Set X)
    ∃ (τ : ℕ → ℕ) (c : ℕ → ℂ) (ε : ℕ → ℝ),
      StrictMono τ ∧ (∀ n, 0 < ε n) ∧ Tendsto c atTop (𝓝 (LInv p)) ∧
      Tendsto ε atTop (𝓝 0) ∧
      ((Tendsto (fun n ↦ (c n).im / ε n) atTop atTop ∧
        Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop atTop ∧
        PlaneGraphRescalingLimit e J K (g ∘ τ) c ε) ∨
        (p.2 = 0 ∧ ∃ r ≥ 0, Tendsto (fun n ↦ (c n).im / ε n) atTop (𝓝 r) ∧
          HalfPlaneGraphRescalingLimit e J K ({q : R2 | q.2 = 0} ×ˢ L₀) false r (g ∘ τ) c ε) ∨
        (p.2 = 1 ∧ ∃ r ≥ 0, Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop (𝓝 r) ∧
          HalfPlaneGraphRescalingLimit e J K ({q : R2 | q.2 = 1} ×ˢ L₁) true r (g ∘ τ) c ε)) := by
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
  obtain ⟨θ,c,ε,R,hθ,hcS,hε,hc,hε₀,hR,hShrink,hScale⟩ :=
    exists_compact_selected_normalized_scales F b u h hp
  have hLocal : ∀ᶠ n in atTop,
      ContMDiffOn IC IG ∞ ((g ∘ θ) n) (complexStrip ∩ ball z₀ 1) ∧
      (∀ z ∈ OpenC ∩ ball z₀ 1, mfderiv IC IG ((g ∘ θ) n) z Complex.I =
        J ((g ∘ θ) n z) (mfderiv IC IG ((g ∘ θ) n) z (1 : ℂ))) ∧
      (∀ z ∈ complexStrip ∩ ball z₀ 1, z.im = 0 → (g ∘ θ) n z ∈ range j₀) ∧
      (∀ z ∈ complexStrip ∩ ball z₀ 1, z.im = 1 → (g ∘ θ) n z ∈ range j₁) ∧
      MapsTo ((g ∘ θ) n) (complexStrip ∩ ball z₀ 1) K := by
    filter_upwards [hθ.tendsto_atTop.eventually hData] with n hn
    refine ⟨(compact_bubble_window_graph_smooth u σ a (θ n)).mono inter_subset_left,?_,?_,?_,?_⟩
    · intro z hz
      have hOpen : L z ∈ openStrip := hz.1
      have hm := mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hOpen)
        (fun _ hz' ↦ show _ ∈ closedStrip from Ioo_subset_Icc_self hz')
      have hDiff := ((compact_bubble_window_smooth u σ a (θ n)).contMDiffAt hm).mdifferentiableAt (by simp)
      exact local_physical_graph_complex_equation hf hDiff (hn z hz).1
    · intro z _ hz
      rw [hR₀]
      exact ⟨hz,compact_bubble_window_trace u σ a (θ n) z false hz⟩
    · intro z _ hz
      rw [hR₁]
      exact ⟨hz,compact_bubble_window_trace u σ a (θ n) z true hz⟩
    · intro z hz
      exact ⟨mem_image_of_mem _ (ball_subset_closedBall hz.2),mem_univ _⟩
  have he : Isometry e := isometry_id.prodMap (sphereProductInclusion_isometry (Dart E))
  obtain ⟨κ,hκ,hCases⟩ := exists_rescaled_graph_case he
    (compact_bubble_graph_embedding (E := E)).isImmersion hG hj₀ hj₁
    (graphProductLabel_closed 0 hCL₀) (graphProductLabel_closed 1 hCL₁)
    J U base hTame hK hKU hLocal hcS hc hε hε₀ hR hShrink hScale
  refine ⟨θ ∘ κ,c ∘ κ,ε ∘ κ,hθ.comp hκ,fun n ↦ hε (κ n),
    hc.comp hκ.tendsto_atTop,hε₀.comp hκ.tendsto_atTop,?_⟩
  have hp' : z₀.im = p.2 := congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply p)
  rcases hCases with ⟨hl,hr,hΓ⟩ | ⟨he₀,r,hr,hGap,hΓ⟩ | ⟨he₁,r,hr,hGap,hΓ⟩
  · exact Or.inl ⟨hl,hr,hΓ⟩
  · exact Or.inr (Or.inl ⟨hp'.symm.trans he₀,r,hr,hGap,by rw [hR₀,Function.comp_assoc] at hΓ; exact hΓ⟩)
  · exact Or.inr (Or.inr ⟨hp'.symm.trans he₁,r,hr,hGap,by rw [hR₁,Function.comp_assoc] at hΓ; exact hΓ⟩)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_bubble_zero_shift_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_bubble_zero_shift_local

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_bubble_signed_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_bubble_signed_local

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_graph_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_graph_cases
