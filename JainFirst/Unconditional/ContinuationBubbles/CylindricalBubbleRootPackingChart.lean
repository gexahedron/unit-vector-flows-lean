module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingWitnessCore
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPackingGeometry
public import JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMassBranches
import all JainFirst.Unconditional.ContinuationBubbles.RescalingSelectedWindows

/-! Literal original physical coordinates of a terminal selected bubble.
Every compact test integral is evaluated on that literal affine chart of
its own original continuation map, with signed dilation at the upper edge. -/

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
set_option maxHeartbeats 9500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane
local notation "OpenC" => {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ,R2) I

/-- The exact root chart needed for physical packing. The signed scale,
physical anchor and area density all refer to the very same original
sphere/disc and original selected subsequence. -/
structure NativePhysicalRootChart
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (q : R2) (A : ℝ) where
  edge : Option Bool
  center : ℕ → ℂ
  dilation : ℕ → ℝ
  center_limit : Tendsto center atTop (𝓝 (LInv q))
  dilation_pos : ∀ n, 0 < dilation n
  dilation_zero : Tendsto dilation atTop (𝓝 0)
  edge_correct : ∀ t, edge = some t → q.2 = if t then 1 else 0
  domain : Set ℂ
  domain_native : domain = univ ∨ domain = HP
  map : ℂ → M
  area_integrable : IntegrableOn (boundaryAreaDensity form map domain) domain
  area_pos : 0 < ∫ z in domain, boundaryAreaDensity form map domain z
  area_cap : (∫ z in domain, boundaryAreaDensity form map domain z) ≤ A
  exact_test : NativeCompactFootprintReadback u σ
    (fun n ↦ compactRootPhysicalCenter edge (a n) (center n))
    (fun n ↦ compactRootSignedScale edge (dilation n)) map domain

variable [FiniteDimensional ℝ E]

/-- The prescribed literal root scales yield all compact physical test
integrals, including those that touch the original closed edge. -/
theorem native_physical_root_chart_of_selected
    (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {e : R2 × M → W} (he : IsEmbedding e)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) {q : R2} {K : Set M} {A : ℝ} {B : Bool → Set M}
    (hInput : SelectedBubbleGraphInput hf D' G u σ a (closedBall q 1) K)
    (h : SelectedNativePhysicalPackingRootOn hf D' G e K B
      (selectedWindowGaugedComplexGraph G u σ a) q A) :
    Nonempty (NativePhysicalRootChart u σ a q A) := by
  obtain ⟨c,ε,hε,hc,hε₀,hCase⟩ := h
  have hNative : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball (LInv q) 1,
      LocalContinuationEquation D' (selectedBubbleWindowMap u σ a n) (L z) ∧
        selectedShiftedBubbleDensity u σ a n z =
          localContinuationDensity D' (selectedBubbleWindowMap u σ a n) (L z) := by
    filter_upwards [hInput.native] with n hn z hz
    exact hn z ⟨hz.1,ball_subset_closedBall (complexBall_subset_real_preimage q hz.2)⟩
  rcases hCase with ⟨hLeft,hRight,Γ,s,hΓ,hCR,_,hInt,hArea,_,hPos,hA,_,_,_,hVal,hJets⟩ |
    ⟨top,hEdge,b,_,hGap,Γ,hΓ,hCR,_,hInt,hDisc,hVal,hJets⟩
  · have hTest := native_plane_rescaling_compact_footprints G hf D' u σ a hc hε hε₀ hLeft hRight
      hNative hΓ hCR he hVal (fun p ↦ hJets p 1)
    refine ⟨⟨none,c,ε,hc,hε,hε₀,?_,univ,Or.inl rfl,
      fun z ↦ (G (Γ z)).2,hInt,?_,?_,?_⟩⟩
    · intro t ht
      cases ht
    · rwa [← hArea]
    · rwa [← hArea]
    · simpa only [compactRootPhysicalCenter,compactRootLocalAnchor,compactRootSignedScale,
        reduceCtorEq,ite_false] using hTest
  · obtain ⟨d,_,hPos,hA,_,hArea,_,_,_⟩ := hDisc
    have hTest := native_boundary_rescaling_compact_footprints G hf D' u σ a top hc hε hε₀
      hGap hNative hΓ hCR he hVal (fun p ↦ hJets p 1)
    have hp' : q.2 = if top then 1 else 0 := by
      simpa only [Complex.equivRealProdCLM_symm_apply_im] using hEdge
    refine ⟨⟨some top,c,ε,hc,hε,hε₀,?_,HP,Or.inr rfl,
      fun z ↦ (G (Γ z)).2,hInt,hArea ▸ hPos,hArea ▸ hA,?_⟩⟩
    · intro t ht
      cases Option.some.inj ht
      exact hp'
    · cases top <;> simpa only [compactRootPhysicalCenter,compactRootLocalAnchor,
        descendantBoundaryAnchor,compactRootSignedScale,Option.some.injEq,Bool.false_eq_true,
        ite_false,ite_true,add_zero] using hTest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_physical_root_chart_of_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_physical_root_chart_of_selected

