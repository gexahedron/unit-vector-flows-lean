module

public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
public import JainFirst.Floer.ConsecutiveBlockTreeReadback
public import JainFirst.Floer.SignedProjectiveBlockStructures
public import JainFirst.Floer.AffineHarmonicCornerPositiveCoordinates
public import JainFirst.NativeInterface.V2.SignedSewingPositiveReadback
public import JainFirst.NativeInterface.V2.AffineCenteredFibreSource
public import JainFirst.NativeInterface.V2.AffineCenteredFixedBodyApproach
import all JainFirst.NativeInterface.V2.SignedSewingPositiveReadback
import all JainFirst.NativeInterface.V2.SignedCompatibleStructureExtension
import all JainFirst.NativeInterface.V2.AffineCenteredFibreSource
import all JainFirst.NativeInterface.V2.AffineHarmonicSignedCornerReadback
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedMovingCornerLimits
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.Floer.Disc
import all JainFirst.Floer.StableStripEdges
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.AffineSourceNeckCovectors
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.Data

/-! Smooth compatible structure germs of the actual selected perturbation on the native harmonic patches. -/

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

set_option maxHeartbeats 3500000 in
/-- Each nonnegative parameter of the actual harmonic patch admits a compatible signed germ
agreeing with the selected positive field and reading back the chosen structure at the nodal center. -/
theorem affineHarmonicBlockStructure_signed_germ
    (v : Fin (T.edges+1)) (p : SewingParameters T.edges T.bodyCount) (z : ℂ)
    (hp : ∀ e, 0 ≤ p.1 e) (hz : (p,z) ∈ (C v).region) :
    ∃ (V : Set Source) (G : Source → SmoothAlmostComplexStructure I M),
      IsOpen V ∧ (p,z) ∈ V ∧
      ((∀ a ∈ V ∩ (C v).region, form.Compatible (G a)) ∧
        SignedSourcePartition.SmoothSignedStructures G (V ∩ (C v).region)) ∧
      EqOn G (sewingPositiveStructure D (C v))
        (V ∩ ((C v).region ∩ {a : Source | SewingPositive a.1})) ∧
      (SewingNodal p → G (p,z) = sewingNodalStructure D (C v) (p,z)) := by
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
  obtain ⟨e,u₀,hMarks,hFirst,hLabels,hMaskEq,hGuards,hDiscard⟩ :=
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
  have hFirst' (B : ConsecutiveMarkBlock (W.arity w)) :
      u p (e B).first = realBoundaryPoint (finiteCoordinate d B.first) := by
    rw [hTrueU,hFirst B]
  have hReg (B : ConsecutiveMarkBlock (W.arity w)) : SignedProjectiveBlockRegular u F (e B) q₀ := by
    obtain ⟨hRad,hLast,hNear⟩ := hGuards B (F q₀) (hNe₀ B.first)
    refine ⟨fun h ↦ realBoundaryPoint_ne_one _ ((hFirst' B).symm.trans h),?_,?_,?_,?_⟩
    · simpa only [q₀,hTrueU] using hLast
    · simpa only [q₀,hTrueU] using hRad
    · simpa only [q₀,hTrueU] using hNear
    · rw [show projectiveBlockCenter (u q₀.1) (e B) = finiteCoordinate d B.first from
        projectiveBlockCenter_of_first (hFirst' B)]
      exact rotated_mem_slitPlane (by simpa only [sub_im,ofReal_im,sub_zero] using hIm)
        (sub_ne_zero.mpr (hNe₀ B.first))
  let pairData (B : ConsecutiveMarkBlock (W.arity w)) := blockPairData P X (e B)
  let G := signedProjectiveBlockStructure hJ pairData e u F
  obtain ⟨V₂,hV₂,hqV₂,_,_,hSmooth⟩ := signedProjectiveBlockStructure_exists_open_smooth
    hJ pairData e u F hV₁ hU₁ hF hu hPV hpU hReg
  let pair (q : Source) := (u q.1,F q)
  have hPair : ContinuousAt pair q₀ := (huC.continuousAt.comp continuousAt_fst).prodMk hFC.continuousAt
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
  refine ⟨V,G,hV₂.inter hV₃,⟨hqV₂,hqV₃⟩,⟨?_,?_⟩,?_,?_⟩
  · intro a _
    exact signedProjectiveBlockStructure_compatible hJ pairData e u F a
  · exact hSmooth.mono (fun _ h ↦ ⟨h.1.1.1,h.2⟩)
  · rintro ⟨r,y⟩ ⟨hrV,hrC,hr⟩
    let f := T.affineHarmonicNormalizedCornerGauge hT p hp w r hr
    let a := T.affineHarmonicCornerForwardAffine hT p hp w r hr
    let coords := T.affineHarmonicCornerPulledCoordinate hT p hp w r hr
    let parent := (C v).parentDomain r
    let b := (C v).embed r y
    have hGeom := T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v r hr
    have hb : b ∈ parent.surface := hGeom.2.2.2 hrC
    have hFrame : outputHalfPlaneCoordinate parent b = (a.scale : ℂ) * F (r,y) + (a.offset : ℂ) := by
      have ht := T.affineHarmonicNormalizedCornerGauge_inverse_coordinate hT p hp w r hr hb
      change outputHalfPlaneCoordinate parent b =
        (a.scale : ℂ) * outputHalfPlaneCoordinate d (f.invFun ((C v).embed r y)) + (a.offset : ℂ) at ht
      rwa [← hSigned r hr y hrC] at ht
    have hReal (i : Fin T.sewnArity) : u r i = realBoundaryPoint (coords i) :=
      (hMark r hr i).trans (T.affineHarmonicNormalizedCornerGauge_framed_parentMark hT p hp w r hr i)
    have hCenter (i : Fin T.sewnArity) : finiteCoordinate parent i = a.scale * coords i + a.offset :=
      T.affineHarmonicCornerForwardAffine_coordinate hT p hp w r hr i
    have hOrd : StrictMono coords := T.affineHarmonicCornerPulledCoordinate_strictMono hT p hp w r hr
    have hVan (B : ConsecutiveMarkBlock T.sewnArity) (hB : B ∉ range e) :
        blockMask coords B (F (r,y)) = 0 := by
      apply hV₃sub hrV.2 B hB coords hOrd hReal
      intro hnz
      apply outputHalfPlaneCoordinate_ne_mark parent hb B.first
      rw [hFrame,hnz,hCenter B.first]
      push_cast
      rfl
    have hExact := signedProjectiveBlockStructure_eq_positive hJ pairData e u F P X parent hb
      (r,y) e (fun _ ↦ rfl) (fun _ ↦ rfl) coords hOrd hReal a.scale_pos hFrame hCenter hVan
    change G (r,y) = ((D).polygonData T.sewnArity X parent).complexStructure b
    exact hExact.trans (blockFloerGeometry_structure parent (T.sewnArity_stable hT) P X J hJ degree hb).symm
  · intro hp₀
    have hCorner : G q₀ = blockStructure P (W.labels w) hJ d z₀ := by
      refine signedProjectiveBlockStructure_eq_of_readback hJ pairData e u F P (W.labels w) d hz₀
        q₀ (Function.Embedding.refl _) ?_ ?_ ?_
      · intro B
        change projectiveBlockMask (u p) (e B) (F q₀) =
          blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z₀)
        rw [hTrueU,← hF₀]
        exact hMaskEq B (F q₀) (hNe₀ B.first)
      · intro B
        have hPairData : pairData B = blockPairData P (W.labels w) B :=
          congrArg (fun ab : O × O ↦ P ab.1 ab.2) (hLabels B)
        change (pairData B).complexStructure.freezeSmooth (affineSourceTime F
          (fun a ↦ projectiveBlockCenter (u a) (e B)) q₀) =
          (blockPairData P (W.labels w) B).complexStructure.freezeSmooth (affineNeckTime d B.first z₀)
        rw [hPairData,affineSourceTime,projectiveBlockCenter_of_first (hFirst' B),hF₀,affineNeckTime_coordinate]
      · intro B hB
        exact (hB ⟨B,rfl⟩).elim
    have h0 (i : Fin T.edges) : (Q p).1 i = 0 :=
      (T.affineBodyCompressedParametersWith_zero_iff hT R p i).mpr (hp₀ i)
    have hA : A = affineIdentity U hU {i | (Q p).1 i = 0} h0 :=
      affineBounded_identity_of_allZero T.edges U hU (Q p).1 hp' le_rfl h0
    change G q₀ = blockStructure P (A.contraction.tree.labels (A.contraction.vertex v)) hJ
      (A.contraction.tree.domain (A.contraction.vertex v)) ((A.gauge v).toFun z) at hCorner
    rw [hA] at hCorner
    change G q₀ = blockStructure P (T.labels v) hJ (T.bodyDomains hT (Q p).2 v) z at hCorner
    rw [T.affineBodyCompressedParametersWith_body hT R p] at hCorner
    change G q₀ = ((D).polygonData (T.arity v) (T.labels v) (T.bodyDomains hT p.2 v)).complexStructure z
    exact hCorner.trans (blockFloerGeometry_structure _ (hT.1 v) P (T.labels v) J hJ degree hzSrc).symm

end JainFirst.NativeInterface.V2.DomainTree

