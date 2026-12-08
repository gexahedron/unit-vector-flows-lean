module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingChart
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPacking
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebase
import all JainFirst.Unconditional.ContinuationBubbles.RescalingSelectedWindows

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalSelected

/-! An actual cylindrical terminal root exposes its payload and original
marked value at precisely the same charged physical chart. -/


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

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The prescribed literal root scales yield all compact physical test
integrals, including those that touch the original closed edge. -/
theorem native_physical_root_actual_map_payload_chart_of_selected
    (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {e : R2 × M → W} (he : IsEmbedding e)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) {q : R2} {K : Set M} {A : ℝ} {lo hi : Set M}
    (hInput : SelectedBubbleGraphInput hf D' G u σ a (closedBall q 1) K)
    (h : SelectedNativePhysicalPackingRootOn hf D' G e K (fun top ↦ if top then hi else lo)
      (selectedWindowGaugedComplexGraph G u σ a) q A) :
    ∃ C : NativePhysicalRootChart u σ a q A,
      C.domain = compactRootDomain C.edge ∧ Nonempty (FrozenPayloadOnChart D' q lo hi K C.map C.domain) ∧
      NativePhysicalAffineMapReadback u σ (fun n ↦ compactRootPhysicalCenter C.edge (a n) (C.center n))
        (fun n ↦ compactRootSignedScale C.edge (C.dilation n)) C.map C.domain ∅ := by
  obtain ⟨c,ε,hε,hc,hε₀,hCase⟩ := h
  have hNative : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball (LInv q) 1,
      LocalContinuationEquation D' (selectedBubbleWindowMap u σ a n) (L z) ∧
        selectedShiftedBubbleDensity u σ a n z =
          localContinuationDensity D' (selectedBubbleWindowMap u σ a n) (L z) := by
    filter_upwards [hInput.native] with n hn z hz
    exact hn z ⟨hz.1,ball_subset_closedBall (complexBall_subset_real_preimage q hz.2)⟩
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hCase
  rcases hCase with ⟨hLeft,hRight,Γ,s,hΓ,hCR,_,hInt,hArea,hNC,hPos,hA,hRead,hMark,hK,hVal,hJets⟩ |
    ⟨top,hEdge,b,_,hGap,Γ,hΓ,hCR,_,hInt,hDisc,hVal,hJets⟩
  · have hTest := native_plane_rescaling_compact_footprints G hf D' u σ a hc hε hε₀ hLeft hRight
      hNative hΓ hCR he hVal (fun p ↦ hJets p 1)
    let C : NativePhysicalRootChart u σ a q A :=
      ⟨none,c,ε,hc,hε,hε₀,(fun _ ht ↦ by cases ht),univ,Or.inl rfl,
        fun z ↦ (G (Γ z)).2,hInt,hArea ▸ hPos,hArea ▸ hA,by
          simpa only [compactRootPhysicalCenter,compactRootLocalAnchor,compactRootSignedScale,
            reduceCtorEq,ite_false] using hTest⟩
    refine ⟨C,rfl,⟨⟨.sphere s hNC hPos,hK,rfl,fun z _ ↦ hRead z,hArea,hMark⟩⟩,?_⟩
    apply native_selected_chart_actual_map_readback G he u σ a c ε none ∅ (Γ := Γ)
      (NativeTrimmedFootprintReadback.of_full C.exact_test)
    · exact hΓ.contMDiffOn
    · simpa only [compactRootDomain,compactRootLocalAnchor,compactRootSignedScale,reduceCtorEq,ite_false,Finset.coe_empty,sdiff_empty] using hVal.tendstoLocallyUniformlyOn
    · intro q k
      simpa only [compactRootDomain,compactRootLocalAnchor,compactRootSignedScale,reduceCtorEq,ite_false,Finset.coe_empty,sdiff_empty,univ_inter,iteratedFDerivWithin_univ]
        using hJets q k
  · obtain ⟨d,hNC,hPos,hA,hRead,hArea,_,hMark,hK⟩ := hDisc
    have hTest := native_boundary_rescaling_compact_footprints G hf D' u σ a top hc hε hε₀
      hGap hNative hΓ hCR he hVal (fun p ↦ hJets p 1)
    have hp' : q.2 = if top then 1 else 0 := by
      simpa only [Complex.equivRealProdCLM_symm_apply_im] using hEdge
    let C : NativePhysicalRootChart u σ a q A :=
      ⟨some top,c,ε,hc,hε,hε₀,(fun t ht ↦ by cases Option.some.inj ht; exact hp'),
        HP,Or.inr rfl,fun z ↦ (G (Γ z)).2,hInt,hArea ▸ hPos,hArea ▸ hA,by
          cases top <;> simpa only [compactRootPhysicalCenter,compactRootLocalAnchor,
            descendantBoundaryAnchor,compactRootSignedScale,Option.some.injEq,Bool.false_eq_true,
            ite_false,ite_true,add_zero] using hTest⟩
    refine ⟨C,rfl,⟨⟨.disc top hp' d hNC hPos,hK,rfl,hRead,hArea,hMark⟩⟩,?_⟩
    have hA' (n : ℕ) : boundaryAffine top (c n).re (ε n) =
        StableExtraction.planeRescale (compactRootLocalAnchor (some top) (c n))
          (compactRootSignedScale (some top) (ε n)) := by
      cases top <;> simp [boundaryAffine_eq_signed_planeRescale,compactRootLocalAnchor,
        descendantBoundaryAnchor,compactRootSignedScale]
    apply native_selected_chart_actual_map_readback G he u σ a c ε (some top) ∅ (Γ := Γ)
      (NativeTrimmedFootprintReadback.of_full C.exact_test)
    · exact hΓ.mono sdiff_subset
    · simpa only [compactRootDomain,Finset.coe_empty,sdiff_empty,hA'] using hVal
    · intro q k
      simpa only [compactRootDomain,Finset.coe_empty,sdiff_empty,hA'] using hJets q k

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_physical_root_actual_map_payload_chart_of_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_physical_root_actual_map_payload_chart_of_selected
