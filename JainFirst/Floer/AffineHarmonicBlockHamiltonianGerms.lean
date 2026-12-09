module

public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
public import JainFirst.Floer.ConsecutiveBlockTreeReadback
public import JainFirst.Floer.SignedProjectiveBlockCovectorModels
public import JainFirst.Floer.AffineHarmonicBlockPositivePullback
public import JainFirst.NativeInterface.V2.AffineCenteredFibreSource
public import JainFirst.NativeInterface.V2.AffineCenteredFixedBodyApproach
public import JainFirst.Floer.SewingPatchCompactRegions
import all JainFirst.NativeInterface.V2.AffineCenteredFibreSource
import all JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineHarmonicSignedCornerReadback
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.Data

/-! The actual selected block Hamiltonian has smooth local signed germs on the native harmonic patch. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (T : DomainTree O) (hT : T.Valid) (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "Source" => SewingParameters T.edges T.bodyCount × ℂ
local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "Q" => T.affineHarmonicBodyCompressedParameters hT
local notation "C" => T.affineNormalizedCenteredSewingPatch hT
local notation "D" => blockFloerGeometry P J hJ degree
local notation "X" => T.affineParentLabels hT T.bodyCount
local notation "positiveQ" => T.affineBodyCompressedParametersWith_positive hT R

set_option maxHeartbeats 3500000 in
/-- One genuine signed local smooth extension reads back the selected positive
Hamiltonian on the literal native patch. The center may be any mixed corner. -/
theorem affineHarmonicBlockHamiltonian_local_germ
    (v : Fin (T.edges+1)) (p : SewingParameters T.edges T.bodyCount) (z : ℂ)
    (hp : ∀ e, 0 ≤ p.1 e) (hz : (p,z) ∈ (C v).region) :
    ∃ (V : Set Source) (K : Source → M → ℝ × ℝ), IsOpen V ∧ (p,z) ∈ V ∧
      ContMDiffOn (𝓘(ℝ,Source).prod I) 𝓘(ℝ,ℝ × ℝ) ∞
        (fun q : Source × M ↦ K q.1 q.2) ((V ∩ (C v).region) ×ˢ univ) ∧
      ∀ q ∈ V ∩ (C v).region, SewingPositive q.1 → ∀ x : M,
        K q x = (sewingPullback (D) (C v) q.1 q.2 1 x,sewingPullback (D) (C v) q.1 q.2 Complex.I x) := by
  let q₀ := (p,z)
  let U := T.withComponentDomains (T.bodyDomains hT (Q p).2)
  let hU := withComponentDomains_valid hT (T.bodyDomains hT (Q p).2)
  let hp' : ∀ e, 0 ≤ (Q p).1 e :=
    fun e ↦ (T.affineBodyCompressedParametersWith_nonneg_iff hT R p e).mpr (hp e)
  let A := U.affineContract hU (Q p) hp'
  let W := A.contraction.tree
  let w := A.contraction.vertex v
  let d := W.domain w
  let z₀ := (A.gauge v).toFun z
  obtain ⟨seq,hseq,hpos,_,_⟩ := T.affineNormalizedCenteredSewingPatchWith_fixedBody_positive_sequence hT R
    ((harmonicCenteredRadiiProfile O).regular T hT) v p z hp hz
  have hTree := T.affineHarmonicNormalizedCornerGauge_conformalLimit hT p hp seq hpos hseq
  obtain ⟨e,u₀,hMarks,hFirst,_,_,hGuards,hDiscard⟩ :=
    exists_projectiveBlockLayout_of_componentArity (hTree.1.1 w) (hTree.2.2.1 w)
  obtain ⟨U₁,u,hU₁,hpU,hu,hMark⟩ := T.affineHarmonicCornerMarkVector_exists_signedSmoothOn hT p hp w
  obtain ⟨V₁,F,hV₁,hPV,hF,hZ,hSigned⟩ := T.affineHarmonicCornerSourceCoordinate_exists_signedSmoothOn hT p hp v hz
  have huC := (hu p hpU).contDiffAt (hU₁.mem_nhds hpU)
  have hFC := (hF q₀ hPV).contDiffAt (hV₁.mem_nhds hPV)
  have hTrueU : u p = u₀ := by
    funext j
    exact tendsto_nhds_unique (((continuous_apply j).continuousAt.comp huC.continuousAt).tendsto.comp hseq)
      ((hMarks j).congr fun k ↦ (hMark (seq k) (hpos k) j).symm)
  have hz₀ : z₀ ∈ d.surface :=
    T.affineNormalizedCenteredSewingPatchWith_mapsTo_fibreSurface hT R v p hp z hz
  have hzSrc : z ∈ ((C v).componentDomain p).surface :=
    T.affineNormalizedCenteredSewingPatchWith_subset_source hT R v hz
  have hF₀ : F q₀ = outputHalfPlaneCoordinate d z₀ := hZ z hzSrc
  have hIm : 0 ≤ (F q₀).im := by
    rw [hF₀]
    exact outputHalfPlaneCoordinate_im_nonneg d hz₀
  have hNe₀ (i : Fin (W.arity w)) : F q₀ ≠ (finiteCoordinate d i : ℂ) := by
    rw [hF₀]
    exact outputHalfPlaneCoordinate_ne_mark d hz₀ i
  have hReg (B : ConsecutiveMarkBlock (W.arity w)) : SignedProjectiveBlockRegular u F (e B) q₀ := by
    have hFirst' : u p (e B).first = realBoundaryPoint (finiteCoordinate d B.first) := by rw [hTrueU,hFirst B]
    obtain ⟨hRad,hLast,hNear⟩ := hGuards B (F q₀) (hNe₀ B.first)
    refine ⟨fun h ↦ realBoundaryPoint_ne_one _ (hFirst'.symm.trans h),?_,?_,?_,?_⟩
    · simpa only [q₀,hTrueU] using hLast
    · simpa only [q₀,hTrueU] using hRad
    · simpa only [q₀,hTrueU] using hNear
    · rw [show projectiveBlockCenter (u q₀.1) (e B) = finiteCoordinate d B.first from
        projectiveBlockCenter_of_first hFirst']
      exact rotated_mem_slitPlane (by simpa only [sub_im,ofReal_im,sub_zero] using hIm)
        (sub_ne_zero.mpr (hNe₀ B.first))
  obtain ⟨V₂,hV₂,hqV₂,hSub₂,hU₂,hSmooth⟩ := signedProjectiveBlockCovectorSum_exists_open_smooth
    (fun B ↦ blockPairData P X (e B)) e hV₁ hU₁ hF hu hPV hpU hReg
  let pair (q : Source) := (u q.1,F q)
  have hRead : ContinuousAt (u ∘ (Prod.fst : Source → Param)) q₀ :=
    huC.continuousAt.comp continuousAt_fst
  have hPair : ContinuousAt pair q₀ := hRead.prodMk hFC.continuousAt
  have hLocalDiscard (B : ConsecutiveMarkBlock T.sewnArity) :
      ∀ᶠ q in 𝓝 q₀, B ∉ range e →
        ∀ y : Fin T.sewnArity → ℝ, StrictMono y → (∀ j, u q.1 j = realBoundaryPoint (y j)) →
          F q ≠ (y B.first : ℂ) → blockMask y B (F q) = 0 := by
    by_cases hB : B ∈ range e
    · exact Eventually.of_forall fun _ h ↦ (h hB).elim
    have h0 := hDiscard B hB (F q₀) hNe₀
    rw [← hTrueU] at h0
    exact (hPair.eventually h0).mono fun _ h _ ↦ h
  obtain ⟨V₃,hV₃sub,hV₃,hqV₃⟩ := mem_nhds_iff.mp (eventually_all.2 hLocalDiscard)
  let V := V₂ ∩ V₃
  let cov (q : Source) (x : M) : ℂ →L[ℝ] ℝ := ∑ B, signedProjectiveBlockCovector (blockPairData P X (e B)) (e B) u F q x
  let K (q : Source) (x : M) := (cov q x 1,cov q x Complex.I)
  refine ⟨V,K,hV₂.inter hV₃,⟨hqV₂,hqV₃⟩,?_,?_⟩
  · exact ((hSmooth 1).prodMk_space (hSmooth Complex.I)).mono
      (fun _ h ↦ ⟨h.1.1.1,h.2⟩)
  rintro ⟨r,y⟩ ⟨hrV,hrC⟩ hr x
  let coords := T.affineHarmonicCornerPulledCoordinate hT p hp w r hr
  have hArg := (hu r (hU₂ hrV.1)).contDiffAt (hU₁.mem_nhds (hU₂ hrV.1))
  have hFun := (hF (r,y) (hSub₂ hrV.1)).contDiffAt (hV₁.mem_nhds (hSub₂ hrV.1))
  have hReal (i : Fin T.sewnArity) : u r i = realBoundaryPoint (coords i) :=
    (hMark r hr i).trans (T.affineHarmonicNormalizedCornerGauge_framed_parentMark hT p hp w r hr i)
  have hOrd : StrictMono coords := T.affineHarmonicCornerPulledCoordinate_strictMono hT p hp w r hr
  have hVan (B : ConsecutiveMarkBlock T.sewnArity) (hB : B ∉ range e)
      (hNe : F (r,y) ≠ (coords B.first : ℂ)) : blockMask coords B (F (r,y)) = 0 :=
    hV₃sub hrV.2 B hB coords hOrd hReal hNe
  have he (v' : ℂ) : sewingPullback (D) (C v) r y v' x = cov (r,y) x v' :=
    T.affineHarmonicBlockCovector_positive_readback hT P J hJ degree p hp e v w r hr hrC hFun hArg
      (hSigned r hr) (hMark r hr) hVan x v'
  exact Prod.ext (he 1).symm (he Complex.I).symm

end JainFirst.NativeInterface.V2.DomainTree
