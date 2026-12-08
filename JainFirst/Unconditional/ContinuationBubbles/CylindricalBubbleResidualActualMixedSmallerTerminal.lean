module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedSmallerGraph
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingWitnessCore
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalSelected
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximalResidualFenceSeeds
public import JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMassBranches
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNativeReadoutGeometry
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Unconditional.ContinuationBubbles.RescalingSelectedWindows

/-! The exact sphere or signed disc terminal in the supplied smaller lens retains its genuine physical affine chart, all original jets, and the original attachment value. -/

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
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ,R2) I

variable [FiniteDimensional ℝ E]

/-- Original terminal and jets for the prescribed smaller chart.
A signed disc projects its Hofer centre to the true edge; the
projection moves it by at most a fixed multiple of its own width.
This last estimate preserves its exact finite position in the
larger, old-clean lens. -/
theorem selected_native_trimmed_chart_of_supplied_graph_cases
    (hf : form.IsSymplectic) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : M → V} (hj : IsEmbedding j) (hjS : ContMDiff I 𝓘(ℝ,V) ∞ j)
    {e : R2 × M → W} (he : IsEmbedding e)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) {q : R2} {K lo hi loGauge hiGauge : Set M}
    (hK : IsCompact K) (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ a n) closedStrip K)
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate D' G u σ a (closedBall q 1) K)
    {c : ℕ → ℂ} {ε : ℕ → ℝ}
    (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hCases : SelectedSuppliedPhysicalGraphCases e
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf.isNondegenerate D'))
      (G.symm '' (closedBall q 1 ×ˢ K)) loGauge hiGauge
      (selectedWindowGaugedComplexGraph G u σ a) q c ε)
    {U : Set ℂ} (hU : MeasurableSet U) (hNear : U ∈ 𝓝 (LInv q))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, selectedShiftedBubbleDensity u σ a n z) ≤ A)
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate D' G (L (LInv q)) K
      top (if top then hiGauge else loGauge) (if top then hi else lo)) :
    ∃ C : NativeTrimmedPayloadChart u σ D' q lo hi K,
      C.exceptional = ∅ ∧ NativeAffineSourceFence C.center C.scale C.domain ∧
      Nonempty (NativePhysicalChartShape C.center C.scale C.domain) ∧
      NativePhysicalAffineMapReadback u σ C.center C.scale C.map C.domain C.exceptional ∧
      NativeAffineRootAnchor a C.center C.scale q ∧
      ∃ M₀ ≥ 0, ∀ᶠ n in atTop,
        ‖C.center n-((a n:ℂ)+c n)‖ ≤ M₀*ε n ∧ |C.scale n| = ε n := by
  classical
  have hNative : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball (LInv q) 1,
      LocalContinuationEquation D' (selectedBubbleWindowMap u σ a n) (L z) ∧
        selectedShiftedBubbleDensity u σ a n z =
          localContinuationDensity D' (selectedBubbleWindowMap u σ a n) (L z) := by
    filter_upwards [hInput.native] with n hn z hz
    exact hn z ⟨hz.1,ball_subset_closedBall (complexBall_subset_real_preimage q hz.2)⟩
  rcases hCases with ⟨hLeft,hRight,hPlane⟩ | hBoundary
  · have hPlane' : PlaneGraphRescalingLimit e
        (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf.isNondegenerate D'))
        (G.symm '' (closedBall q 1 ×ˢ K)) (selectedWindowGaugedComplexGraph G u σ a ∘ id) c ε := hPlane
    have hPacked := selected_native_packing_sphere_of_plane_graph hf D' G hj hjS e he u σ a hK hInput
      strictMono_id hc hε hε₀ hLeft hRight hPlane' hU hNear hA
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hPacked
    obtain ⟨Γ,S,hΓ,hCR,_hSrc,hInt,hArea,hNC,hPos,_hA,hRead,hMark,hSK,hVal,hJets⟩ := hPacked
    let cp (n : ℕ) := (a n:ℂ)+c n
    let v := Prod.snd ∘ G ∘ Γ
    have hFull := native_plane_rescaling_compact_footprints G hf.isNondegenerate D' u σ a hc hε hε₀
      hLeft hRight hNative hΓ hCR he hVal (fun p ↦ hJets p 1)
    have hTest : NativeTrimmedFootprintReadback u σ cp ε v univ ∅ :=
      NativeTrimmedFootprintReadback.of_full hFull
    have hNZ : ∀ᶠ n in atTop, ε n ≠ 0 := Eventually.of_forall fun n ↦ (hε n).ne'
    have hTerm : FrozenPayloadOnChart D' q lo hi K v univ :=
      ⟨.sphere S hNC hPos,hSK,rfl,fun z _ ↦ hRead z,hArea,hMark⟩
    let C : NativeTrimmedPayloadChart u σ D' q lo hi K :=
      ⟨cp,ε,univ,∅,v,Or.inl rfl,hNZ,hInt,hTerm,hTest⟩
    have hRaw : NativePhysicalAffineMapReadback u σ cp ε v univ ∅ := by
      refine native_selected_chart_actual_map_readback G he u σ a c ε none ∅ (Γ := Γ) ?_ ?_ ?_ ?_
      · exact hTest
      · simpa only [compactRootDomain,Finset.coe_empty,sdiff_empty] using hΓ.contMDiffOn
      · simpa only [compactRootDomain,Finset.coe_empty,sdiff_empty,tendstoLocallyUniformlyOn_univ,
          compactRootLocalAnchor,compactRootSignedScale,reduceCtorEq,ite_false,id_eq] using hVal
      · intro p k
        simpa only [compactRootDomain,Finset.coe_empty,sdiff_empty,univ_inter,iteratedFDerivWithin_univ,
          compactRootLocalAnchor,compactRootSignedScale,reduceCtorEq,ite_false,id_eq] using hJets p k
    exact ⟨C,rfl,native_signed_root_source_fence none hε,⟨hTest.planeShape hNZ⟩,hRaw,
      native_signed_root_anchor none hc hε₀ (fun _ h ↦ by cases h),0,le_rfl,
      Eventually.of_forall fun n ↦ by simp [C,cp,abs_of_pos (hε n)]⟩
  have hB : ∃ top : Bool, (LInv q).im = (if top then 1 else 0) ∧ ∃ b ≥ 0,
      Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im)/ε n) atTop (𝓝 b) ∧
      HalfPlaneGraphRescalingLimit e
        (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf.isNondegenerate D'))
        (G.symm '' (closedBall q 1 ×ˢ K)) ({x : R2 | x.2 = if top then 1 else 0} ×ˢ
          (if top then hiGauge else loGauge)) top b (selectedWindowGaugedComplexGraph G u σ a ∘ id) c ε := by
    rcases hBoundary with ⟨hEdge,b,hb,hGap,hHalf⟩ | ⟨hEdge,b,hb,hGap,hHalf⟩
    · exact ⟨false,hEdge,b,hb,hGap,hHalf⟩
    · exact ⟨true,hEdge,b,hb,hGap,hHalf⟩
  obtain ⟨top,hEdge,b,hb,hGap,hHalf⟩ := hB
  obtain ⟨Γ,hΓ,hCR,_hSrc,hInt,hDisc,hVal,hJets⟩ :=
    selected_native_packing_disc_of_halfPlane_graph hf.isNondegenerate D' G he u σ a
      hK hConf hInput top (if top then hiGauge else loGauge) (if top then hi else lo)
      strictMono_id hc hε hε₀ hb hGap hHalf hU hNear hA (hFinish top)
  have heq : q.2 = if top then 1 else 0 := by
    simpa only [Complex.equivRealProdCLM_symm_apply_im] using hEdge
  have hh := hDisc
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hh
  obtain ⟨disc,hNC,hPos,_hA,hRead,hArea,_hLab,hMark,hDK⟩ := hh
  let cp (n : ℕ) := compactRootPhysicalCenter (some top) (a n) (c n)
  let r (n : ℕ) := compactRootSignedScale (some top) (ε n)
  let v := fun z ↦ (G (Γ z)).2
  have hFull := native_boundary_rescaling_compact_footprints G hf.isNondegenerate D' u σ a top hc hε hε₀
    hGap hNative hΓ hCR he hVal (fun p ↦ hJets p 1)
  have hTest : NativeTrimmedFootprintReadback u σ cp r v HP ∅ :=
    NativeTrimmedFootprintReadback.of_full (by
      cases top <;> simpa only [cp,r,v,compactRootPhysicalCenter,compactRootLocalAnchor,descendantBoundaryAnchor,
        compactRootSignedScale,Option.some.injEq,Bool.false_eq_true,ite_false,ite_true,add_zero] using hFull)
  have hNZ : ∀ᶠ n in atTop, r n ≠ 0 := Eventually.of_forall fun n ↦ by
    cases top <;> simpa [r,compactRootSignedScale] using (hε n).ne'
  let C : NativeTrimmedPayloadChart u σ D' q lo hi K :=
    ⟨cp,r,HP,∅,v,Or.inr rfl,hNZ,hInt,⟨.disc top heq disc hNC hPos,hDK,rfl,hRead,hArea,hMark⟩,hTest⟩
  have hA' (n : ℕ) : boundaryAffine top (c n).re (ε n) =
      StableExtraction.planeRescale (compactRootLocalAnchor (some top) (c n))
        (compactRootSignedScale (some top) (ε n)) := by
    cases top <;> simp [boundaryAffine_eq_signed_planeRescale,compactRootLocalAnchor,
      descendantBoundaryAnchor,compactRootSignedScale]
  have hRaw : NativePhysicalAffineMapReadback u σ cp r v HP ∅ := by
    refine native_selected_chart_actual_map_readback G he u σ a c ε (some top) ∅ (Γ := Γ) ?_ ?_ ?_ ?_
    · exact hTest
    · exact hΓ.mono sdiff_subset
    · simpa only [compactRootDomain,Finset.coe_empty,sdiff_empty,hA',id_eq] using hVal
    · intro p k
      simpa only [compactRootDomain,Finset.coe_empty,sdiff_empty,hA',id_eq] using hJets p k
  refine ⟨C,rfl,native_signed_root_source_fence (some top) hε,⟨native_fixed_signed_edge_shape top hε⟩,
    hRaw,native_signed_root_anchor (some top) hc hε₀ (fun t h ↦ by cases Option.some.inj h; exact heq),
    b+1,by linarith,?_⟩
  filter_upwards [hGap.eventually (Iio_mem_nhds (show b < b+1 by linarith))] with n hn
  change (if top then 1-(c n).im else (c n).im)/ε n < b+1 at hn
  have hSI : (c n).im ∈ Icc (0:ℝ) 1 := hcS n
  have hDiff : cp n-((a n:ℂ)+c n) =
      ((if top then 1-(c n).im else -(c n).im : ℝ):ℂ)*Complex.I := by
    cases top <;> apply Complex.ext <;>
      simp [cp,compactRootPhysicalCenter,compactRootLocalAnchor,descendantBoundaryAnchor,
        Complex.mul_re,Complex.mul_im]
  change ‖cp n-((a n:ℂ)+c n)‖ ≤ (b+1)*ε n ∧ |r n| = ε n
  refine ⟨?_,?_⟩
  · rw [hDiff,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have h := (div_lt_iff₀ (hε n)).1 hn
    cases top
    · simpa [abs_of_nonneg hSI.1] using h.le
    · simpa [abs_of_nonneg (sub_nonneg.2 hSI.2)] using h.le
  · cases top <;> simp [r,compactRootSignedScale,abs_of_pos (hε n)]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_native_trimmed_chart_of_supplied_graph_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_native_trimmed_chart_of_supplied_graph_cases
