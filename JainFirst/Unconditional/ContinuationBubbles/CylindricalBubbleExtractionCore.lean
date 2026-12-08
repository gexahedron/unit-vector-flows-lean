module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsNativeData
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.CompactGraphTame
public import JainFirst.Unconditional.ContinuationRemovable.InteriorNative
import all JainFirst.StripCompactnessRescaling

/-! The exact selected source window expressed as a graph. Gauging changes
neither the selected shifts nor the physical map; the homogeneous
coefficient is the pullback of the exact native local coefficient. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "SO" => {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "IG" => ModelWithCorners.prod IR I

theorem selectedWindow_real_mem_closed {z : ℂ} (hz : z ∈ complexStrip) : L z ∈ closedStrip := by
  change (L z).2 ∈ Icc (0 : ℝ) 1
  exact hz

def selectedWindowGaugedComplexGraph
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) : ℂ → R2 × M :=
  G.symm ∘ fixedPhysicalGraph (selectedBubbleWindowMap u σ a n) ∘ L

theorem selectedWindowGaugedComplexGraph_recover
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    G (selectedWindowGaugedComplexGraph G u σ a n z) =
      (L z, stripMap (u (σ n)).map (L z + (a n,0))) := by
  rw [show G (selectedWindowGaugedComplexGraph G u σ a n z) =
    (L z, selectedBubbleWindowMap u σ a n (L z)) from G.apply_symm_apply _,
    selectedBubbleWindowMap_eq]

theorem selectedWindowGaugedComplexGraph_smooth
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) :
    ContMDiffOn IC IG ∞ (selectedWindowGaugedComplexGraph G u σ a n) complexStrip := by
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hM : ContMDiffOn IR I ∞ (selectedBubbleWindowMap u σ a n) closedStrip :=
    (u (σ n)).compactStripShift_smooth (a n)
  exact G.symm.contMDiff.comp_contMDiffOn
    ((contMDiff_id.contMDiffOn.prodMk hM).comp hL.contMDiffOn (fun _ hz ↦ selectedWindow_real_mem_closed hz))

section Eq
variable [FiniteDimensional ℝ E]

/-- A local native equation is converted to the exact gauged graph
equation without assuming that the original shifted strip is globally
a solution of the replacement data. -/
theorem selectedWindowGaugedComplexGraph_equation
    (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ SO)
    (hEq : LocalContinuationEquation D' (selectedBubbleWindowMap u σ a n) (L z)) :
    let w := selectedWindowGaugedComplexGraph G u σ a n
    mfderiv IC IG w z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D')
        (w z) (mfderiv IC IG w z (1 : ℂ)) := by
  let f := selectedBubbleWindowMap u σ a n
  let g := fixedPhysicalGraph f ∘ L
  let w := selectedWindowGaugedComplexGraph G u σ a n
  have hO : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hO' : IsOpen SO := isOpen_Ioo.preimage continuous_im
  have hf' : MDifferentiableAt IR I f (L z) := by
    have hS : ContMDiffOn IR I ∞ f closedStrip := (u (σ n)).compactStripShift_smooth (a n)
    exact ((hS.mono (fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
      (hO.mem_nhds hz)).mdifferentiableAt (by simp)
  have hw : MDifferentiableAt IC IG w z :=
    (((selectedWindowGaugedComplexGraph_smooth G u σ a n).mono
      (fun x h ↦ show x.im ∈ Icc (0 : ℝ) 1 from Ioo_subset_Icc_self h)).contMDiffAt (hO'.mem_nhds hz)).mdifferentiableAt (by simp)
  have hG := mfderiv_comp z (G.contMDiff.mdifferentiableAt (by simp)) hw
  have hGid : G ∘ w = g := funext fun _ ↦ G.apply_symm_apply _
  rw [hGid] at hG
  have hInject : Injective (mfderiv IG IG G (w z)) := by
    rw [← G.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (G.mfderivToContinuousLinearEquiv (by simp) (w z)).injective
  change mfderiv IC IG w z Complex.I =
    SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D')
      (w z) (mfderiv IC IG w z (1 : ℂ))
  apply hInject
  rw [SmoothAlmostComplexStructure.mfderiv_pullback_apply G,
    show G (w z) = g z from congrFun hGid z]
  exact (DFunLike.congr_fun hG Complex.I).symm.trans
    ((local_physical_graph_complex_equation hf hf' hEq).trans
      (congrArg (continuationPhysicalGraphACS hf D' (g z))
        (DFunLike.congr_fun hG (1 : ℂ))))

/-- Fixed local graph and vertical physical energy data on a prescribed
compact source window. The graph compact set is the exact image of the
original confined values under the chosen genuine graph gauge. -/
structure SelectedBubbleGraphInput
    (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (A : Set R2) (K : Set M) : Prop where
  graph_compact : IsCompact (G.symm '' (A ×ˢ K))
  graph_smooth : ∀ n, ContMDiffOn IC IG ∞ (selectedWindowGaugedComplexGraph G u σ a n) complexStrip
  graph_confined : ∀ n, MapsTo (selectedWindowGaugedComplexGraph G u σ a n)
    (complexStrip ∩ L ⁻¹' A) (G.symm '' (A ×ˢ K))
  native : ∀ᶠ n in atTop, ∀ z ∈ SO ∩ L ⁻¹' A,
    LocalContinuationEquation D' (selectedBubbleWindowMap u σ a n) (L z) ∧
      selectedShiftedBubbleDensity u σ a n z =
        localContinuationDensity D' (selectedBubbleWindowMap u σ a n) (L z)
  graph_equation : ∀ᶠ n in atTop, ∀ z ∈ SO ∩ L ⁻¹' A,
    let w := selectedWindowGaugedComplexGraph G u σ a n
    mfderiv IC IG w z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D')
        (w z) (mfderiv IC IG w z (1 : ℂ))
  tame_neighborhood :
    ∃ (C : ℝ) (hC : 0 < C) (U : TopologicalSpace.Opens (R2 × M)), G.symm '' (A ×ˢ K) ⊆ U ∧
      ∀ p ∈ U, ∀ v : TangentSpace IG p, v ≠ 0 →
        0 < ((graphPlaneForm C hC.ne').prod form).eval₂ p v
          (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D') p v)

/-- Common real graph input from the literal local equation and the
original shift. Only vertical taming and the exact source projection are
needed to obtain a tame neighborhood of the actual compact confinement. -/
theorem selected_bubble_graph_input
    (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ a n) closedStrip K)
    (hNative : ∀ᶠ n in atTop, ∀ z ∈ SO ∩ L ⁻¹' A,
      LocalContinuationEquation D' (selectedBubbleWindowMap u σ a n) (L z) ∧
        selectedShiftedBubbleDensity u σ a n z =
          localContinuationDensity D' (selectedBubbleWindowMap u σ a n) (L z))
    (hHor : ∀ p (v : TangentSpace IG p),
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D') p v).1 =
        (-v.1.2,v.1.1))
    (hVert : ∀ p (v : TangentSpace I p.2), v ≠ 0 →
      0 < form.eval₂ p.2 v
        (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D') p (0,v)).2) :
    SelectedBubbleGraphInput hf D' G u σ a A K := by
  have hCompact := (hA.prod hK).image G.symm.contMDiff.continuous
  refine ⟨hCompact,selectedWindowGaugedComplexGraph_smooth G u σ a,?_,hNative,
    hNative.mono fun n hn z hz ↦
      selectedWindowGaugedComplexGraph_equation hf D' G u σ a n hz.1 (hn z hz).1,?_⟩
  · intro n z hz
    exact mem_image_of_mem _ ⟨hz.2,hConf n (selectedWindow_real_mem_closed hz.1)⟩
  · exact exists_tame_open_neighborhood_of_confined_graph form _ hHor hVert hCompact

end Eq

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selectedWindowGaugedComplexGraph_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selectedWindowGaugedComplexGraph_recover

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selectedWindowGaugedComplexGraph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selectedWindowGaugedComplexGraph_equation

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_bubble_graph_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_bubble_graph_input

