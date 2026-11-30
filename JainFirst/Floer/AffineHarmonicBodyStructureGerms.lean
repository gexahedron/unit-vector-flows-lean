module

public import JainFirst.Floer.SignedProjectiveBodyComponents
public import JainFirst.Floer.SignedProjectiveBodyReadback
public import JainFirst.NativeInterface.V2.SignedSewingPositiveReadback
public import JainFirst.NativeInterface.V2.AffineCenteredFibreSource
public import JainFirst.NativeInterface.V2.AffineCenteredFixedBodyApproach
public import JainFirst.NativeInterface.V2.AffineHarmonicSignedCornerReadback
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
import all JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.Data

/-! The actual compatible body profile extends through all signed harmonic sewing patches. -/

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  {J₀ : SmoothAlmostComplexStructure I M} (T : DomainTree O) (hT : T.Valid)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "Source" => SewingParameters T.edges T.bodyCount × ℂ
local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "Q" => T.affineHarmonicBodyCompressedParameters hT
local notation "C" => T.affineNormalizedCenteredSewingPatch hT
local notation "X" => T.affineParentLabels hT T.bodyCount

set_option maxHeartbeats 3500000 in
/-- The same compatible body field is smooth in signed native coordinates and has exact
positive and all-zero values. Jets and values use the original source component and actual embed. -/
theorem affineHarmonicBodyStructure_signed_germ
    (D : Geometry (form := form) L) (P : O → O → StripData form) (h₀ : form.Compatible J₀)
    (J : ℂ → SmoothAlmostComplexStructure I M) (hJ : ∀ q, form.Compatible (J q))
    (hJs : ContMDiff (𝓘(ℝ,ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun p : ℂ × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 ((J p.1).toEndomorphism p.2)))
    (hD : ∀ n (_hn : 2 ≤ n) (Y : Fin (n+1) → O) (d : PolygonDomain n),
      EqOn ((D.polygonData n Y d).complexStructure) (blockBodyStructure P Y h₀ J hJ d) d.surface)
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
  obtain ⟨ℒ,hFirst,hLabels⟩ :=
    exists_projectiveBlockCoreLayout_withLabels_of_componentArity (hTree.1.1 w) (hTree.2.2.1 w)
  obtain ⟨U₁,u,hU₁,hpU,hu,hMark⟩ := T.affineHarmonicCornerMarkVector_exists_signedSmoothOn hT p hp w
  obtain ⟨V₁,F,hV₁,hPV,hF,hZ,hSigned⟩ := T.affineHarmonicCornerSourceCoordinate_exists_signedSmoothOn hT p hp v hz
  have huC := (hu p hpU).contDiffAt (hU₁.mem_nhds hpU)
  have hFC := (hF q₀ hPV).contDiffAt (hV₁.mem_nhds hPV)
  have hTrueU : u p = ℒ.marks := by
    funext j
    exact tendsto_nhds_unique (((continuous_apply j).continuousAt.comp huC.continuousAt).tendsto.comp hseq)
      ((ℒ.marks_tendsto j).congr fun k ↦ (hMark (seq k) (hpos k) j).symm)
  have hz₀ : z₀ ∈ d.surface :=
    T.affineNormalizedCenteredSewingPatchWith_mapsTo_fibreSurface hT R v p hp z hz
  have hzSrc : z ∈ ((C v).componentDomain p).surface :=
    T.affineNormalizedCenteredSewingPatchWith_subset_source hT R v hz
  have hF₀ : F q₀ = outputHalfPlaneCoordinate d z₀ := hZ z hzSrc
  have hNe₀ (i : Fin (W.arity w)) : F q₀ ≠ (finiteCoordinate d i : ℂ) := by
    rw [hF₀]
    exact outputHalfPlaneCoordinate_ne_mark d hz₀ i
  have hReg := signedBodyStructure_componentGuards ℒ u F q₀ hz₀ hTrueU hF₀ hFirst
  let pairs (B : ConsecutiveMarkBlock (W.arity w)) := blockPairData P X (ℒ.block B)
  let G := signedBodyStructure h₀ pairs ℒ.block ℒ.bodyBlock J hJ u F
  obtain ⟨V₂,hV₂,hqV₂,_,_,hSmooth⟩ := signedBodyStructure_exists_open_smooth
    h₀ pairs ℒ.block ℒ.bodyBlock J hJ u F hJs hU₁ hV₁ hu hF hpU hPV hReg
  let pair (q : Source) := (u q.1,F q)
  have hPair : ContinuousAt pair q₀ := (huC.continuousAt.comp continuousAt_fst).prodMk hFC.continuousAt
  have hAngular (B : ConsecutiveMarkBlock T.sewnArity) :
      ∀ᶠ q in 𝓝 q₀, B ∉ range ℒ.block →
        ∀ y : Fin T.sewnArity → ℝ, StrictMono y → (∀ j, u q.1 j = realBoundaryPoint (y j)) →
          F q ≠ (y B.first : ℂ) → blockMask y B (F q) = 0 := by
    by_cases hB : B ∈ range ℒ.block
    · exact Eventually.of_forall fun _ h ↦ (h hB).elim
    have h := ℒ.angular_discard B hB (F q₀) hNe₀
    rw [← hTrueU] at h
    exact (hPair.eventually h).mono fun _ h' _ ↦ h'
  have hBody (B : ConsecutiveMarkBlock T.sewnArity) :
      ∀ᶠ q in 𝓝 q₀, B ∉ range ℒ.bodyBlock →
        ∀ y : Fin T.sewnArity → ℝ, StrictMono y → (∀ j, u q.1 j = realBoundaryPoint (y j)) →
          blockBodyWeight y B (F q) = 0 := by
    by_cases hB : B ∈ range ℒ.bodyBlock
    · exact Eventually.of_forall fun _ h ↦ (h hB).elim
    have h := ℒ.body_discard_of_not_mem_range hB (F q₀) hNe₀
    rw [← hTrueU] at h
    exact (hPair.eventually h).mono fun _ h' _ ↦ h'
  obtain ⟨V₃,hV₃sub,hV₃,hqV₃⟩ := mem_nhds_iff.mp ((eventually_all.2 hAngular).and (eventually_all.2 hBody))
  let V := V₂ ∩ V₃
  refine ⟨V,G,hV₂.inter hV₃,⟨hqV₂,hqV₃⟩,⟨?_,?_⟩,?_,?_⟩
  · intro q _
    exact signedBodyStructure_compatible h₀ pairs ℒ.block ℒ.bodyBlock J hJ u F q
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
    have hVan (B : ConsecutiveMarkBlock T.sewnArity) (hB : B ∉ range ℒ.block) :
        blockMask coords B (F (r,y)) = 0 := by
      apply (hV₃sub hrV.2).1 B hB coords hOrd hReal
      intro hnz
      apply outputHalfPlaneCoordinate_ne_mark parent hb B.first
      rw [hFrame,hnz,hCenter B.first]
      push_cast
      rfl
    have hExact := signedBodyStructure_eq_positive h₀ J hJ P X parent hb ℒ.block ℒ.bodyBlock u F (r,y)
      coords hOrd hReal a.scale_pos hFrame hCenter hVan
      (fun B hB ↦ (hV₃sub hrV.2).2 B hB coords hOrd hReal)
    change G (r,y) = (D.polygonData T.sewnArity X parent).complexStructure b
    exact hExact.trans (hD _ (T.sewnArity_stable hT) X parent hb).symm
  · intro hp₀
    have hCorner : G q₀ = blockBodyStructure P (W.labels w) h₀ J hJ d z₀ :=
      signedBodyStructure_eq_component ℒ u F q₀ hz₀ hTrueU hF₀ hFirst P X (W.labels w) h₀ J hJ hLabels
    have h0 (i : Fin T.edges) : (Q p).1 i = 0 :=
      (T.affineBodyCompressedParametersWith_zero_iff hT R p i).mpr (hp₀ i)
    have hA : A = affineIdentity U hU {i | (Q p).1 i = 0} h0 :=
      affineBounded_identity_of_allZero T.edges U hU (Q p).1 hp' le_rfl h0
    change G q₀ = blockBodyStructure P (A.contraction.tree.labels (A.contraction.vertex v)) h₀ J hJ
      (A.contraction.tree.domain (A.contraction.vertex v)) ((A.gauge v).toFun z) at hCorner
    rw [hA] at hCorner
    change G q₀ = blockBodyStructure P (T.labels v) h₀ J hJ (T.bodyDomains hT (Q p).2 v) z at hCorner
    rw [T.affineBodyCompressedParametersWith_body hT R p] at hCorner
    change G q₀ = (D.polygonData (T.arity v) (T.labels v) (T.bodyDomains hT p.2 v)).complexStructure z
    exact hCorner.trans (hD _ (hT.1 v) (T.labels v) _ hzSrc).symm

end JainFirst.NativeInterface.V2.DomainTree

