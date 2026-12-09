module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionPhysicalCore
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingDisc
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingSphere
public import JainFirst.Unconditional.ContinuationBubbles.RescalingRefinements

/-! One genuine physical bubble at a retained point, with the exact
refinement, original affine rescalings, area and marked graph readback.
This is a first-bubble theorem, not a finite-tree or attachment theorem. -/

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
set_option maxHeartbeats 11500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "Ir" => 𝓘(ℝ,R2)
local notation "HP" => boundaryHalfPlane

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod Ir I

/-- A terminal bubble on the given refined sequence, with the complete
literal graph jets, genuine compact confinement and original area. -/
def SelectedNativePhysicalPackingRootOn (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M)) (e : R2 × M → W)
    (K : Set M) (B : Bool → Set M)
    (w : ℕ → ℂ → R2 × M) (p : R2) (A : ℝ) : Prop :=
  ∃ (c : ℕ → ℂ) (ε : ℕ → ℝ),
    (∀ n, 0 < ε n) ∧ Tendsto c atTop (𝓝 (LInv p)) ∧ Tendsto ε atTop (𝓝 0) ∧
    ((Tendsto (fun n ↦ (c n).im / ε n) atTop atTop ∧
      Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop atTop ∧
      ∃ (Γ : ℂ → R2 × M) (s : HolomorphicSphere (D'.complexStructure.freezeSmooth (L (LInv p)))),
        ContMDiff Ic Ig ∞ Γ ∧
        (∀ z, mfderiv Ic Ig Γ z Complex.I =
          SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D')
            (Γ z) (mfderiv Ic Ig Γ z (1 : ℂ))) ∧
        (∀ z, (G (Γ z)).1 = L (LInv p)) ∧
        IntegrableOn (boundaryAreaDensity form (fun z ↦ (G (Γ z)).2) univ) univ ∧
        s.area form = ∫ z in (univ : Set ℂ), boundaryAreaDensity form (fun z ↦ (G (Γ z)).2) univ z ∧
        (∃ x y, s.val x ≠ s.val y) ∧
        0 < s.area form ∧ s.area form ≤ A ∧
        (∀ z : ℂ, s.val (z : OnePoint ℂ) = (G (Γ z)).2) ∧
        Tendsto (fun z ↦ (G (Γ z)).2) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
        (∀ x, s.val x ∈ K) ∧
        TendstoLocallyUniformly (fun n ↦ e ∘ w n ∘
          StableExtraction.planeRescale (c n) (ε n)) (e ∘ Γ) atTop ∧
        ∀ x k, TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k (extChartAt Ig x ∘ w n ∘
            StableExtraction.planeRescale (c n) (ε n)))
          (iteratedFDeriv ℝ k (extChartAt Ig x ∘ Γ)) atTop (Γ ⁻¹' (extChartAt Ig x).source)) ∨
      ∃ top : Bool, (LInv p).im = (if top then 1 else 0) ∧
        ∃ b ≥ 0, Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / ε n) atTop (𝓝 b) ∧
        ∃ Γ : ℂ → R2 × M, ContMDiffOn Ic Ig ∞ Γ HP ∧
          (∀ z ∈ HP, mfderivWithin Ic Ig Γ HP z Complex.I =
            SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D')
              (Γ z) (mfderivWithin Ic Ig Γ HP z (1 : ℂ))) ∧
          (∀ z ∈ HP, (G (Γ z)).1 = L (LInv p)) ∧
          IntegrableOn (boundaryAreaDensity form (fun z ↦ (G (Γ z)).2) HP) HP ∧
          SelectedPhysicalDiscAt D' G (L (LInv p)) (B top) K A Γ ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ w n ∘ boundaryAffine top (c n).re (ε n)) (e ∘ Γ) atTop HP ∧
          ∀ x k, TendstoLocallyUniformlyOn
            (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt Ig x ∘ w n ∘
              boundaryAffine top (c n).re (ε n)) HP)
            (iteratedFDerivWithin ℝ k (extChartAt Ig x ∘ Γ) HP) atTop
            (HP ∩ Γ ⁻¹' (extChartAt Ig x).source))

/-- Terminal physical readback of the three exact graph cases, preserving
their common originally chosen further subsequence and all native jets. -/
theorem selected_native_packing_root_from_graph_rescaling
    (hf : form.IsSymplectic) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {i : M → V} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,V) ∞ i)
    {e : R2 × M → W} (he : IsEmbedding e)
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ a n) closedStrip K)
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate D' G u σ a (closedBall q 1) K)
    (lo hiLabel : Set M) (B : Bool → Set M)
    (hRes : SelectedPhysicalGraphRescaling e
        (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf.isNondegenerate D'))
        (G.symm '' (closedBall q 1 ×ˢ K)) lo hiLabel σ
        (selectedWindowGaugedComplexGraph G u σ a) q)
    {U : Set ℂ} (hU : MeasurableSet U) (hNear : U ∈ 𝓝 (LInv q))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, selectedShiftedBubbleDensity u σ a n z) ≤ A)
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate D' G (L (LInv q)) K
      top (if top then hiLabel else lo) (B top)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      SelectedNativePhysicalPackingRootOn hf.isNondegenerate D' G e K B
        (selectedWindowGaugedComplexGraph G u σ a ∘ τ) q A := by
  obtain ⟨τ,c,ε,_,hτ,hστ,_,hε,hc,hε₀,_,_,hCase⟩ := hRes
  refine ⟨τ,hτ,hστ,c,ε,hε,hc,hε₀,?_⟩
  rcases hCase with ⟨hL,hR,hPlane⟩ | ⟨hL,b,hb,hGap,hHalf⟩ | ⟨hR,b,hb,hGap,hHalf⟩
  · exact Or.inl ⟨hL,hR,selected_native_packing_sphere_of_plane_graph hf D' G hi hiS e he u σ a hK hInput
      hτ hc hε hε₀ hL hR hPlane hU hNear hA⟩
  · exact Or.inr ⟨false,hL,b,hb,hGap,selected_native_packing_disc_of_halfPlane_graph hf.isNondegenerate D' G he
      u σ a hK hConf hInput false lo (B false) hτ hc hε hε₀ hb hGap hHalf hU hNear hA (hFinish false)⟩
  · exact Or.inr ⟨true,hR,b,hb,hGap,selected_native_packing_disc_of_halfPlane_graph hf.isNondegenerate D' G he
      u σ a hK hConf hInput true hiLabel (B true) hτ hc hε hε₀ hb hGap hHalf hU hNear hA (hFinish true)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_native_packing_root_from_graph_rescaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_native_packing_root_from_graph_rescaling

