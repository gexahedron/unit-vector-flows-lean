module

public import JainFirst.Floer.AffineHarmonicBlockSeedPositivePullback
public import JainFirst.Floer.ConsecutiveBlockSeedLayout
public import JainFirst.NativeInterface.V2.AffineCenteredFixedBodyApproach
public import JainFirst.NativeInterface.V2.AffineCenteredFibreSource
import all JainFirst.NativeInterface.V2.AffineHarmonicSignedCornerReadback
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineCenteredFibreSource

/-! Open smooth signed germs of the interior Hamiltonian on the realized atlas. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {M O : Type} (T : DomainTree O) (hT : T.Valid) (seed : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "Source" => SewingParameters T.edges T.bodyCount × ℂ
local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "Q" => T.affineHarmonicBodyCompressedParameters hT
local notation "C" => T.affineNormalizedCenteredSewingPatch hT

/-- The actual positive interior covector coefficients on one retained sewn cut. -/
def affineHarmonicBlockSeedPositiveCoefficients (v : Fin (T.edges+1)) (q : Source) (x : M) : ℝ × ℝ :=
  let K := blockSeedHamiltonian seed η ((C v).parentDomain q.1) ((C v).embed q.1 q.2) x
  let f := fderivWithin ℝ ((C v).embed q.1) ((C v).componentDomain q.1).surface q.2
  (K (f 1),K (f Complex.I))

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  (hη : ∀ w, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 w))

include hη in
set_option maxHeartbeats 3700000 in
/-- The interior variation itself has the literal signed smooth local positive extension. -/
theorem affineHarmonicBlockSeedHamiltonian_local_germ
    (v : Fin (T.edges+1)) (p : Param) (z : ℂ) (hp : ∀ e, 0 ≤ p.1 e) (hz : (p,z) ∈ (C v).region) :
    ∃ (V : Set Source) (K : Source → M → ℝ × ℝ), IsOpen V ∧ (p,z) ∈ V ∧
      ContMDiffOn (𝓘(ℝ,Source).prod I) 𝓘(ℝ,ℝ × ℝ) ∞
        (fun q : Source × M ↦ K q.1 q.2) ((V ∩ (C v).region) ×ˢ univ) ∧
      ∀ q ∈ V ∩ (C v).region, SewingPositive q.1 → K q = T.affineHarmonicBlockSeedPositiveCoefficients hT seed η v q := by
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
  obtain ⟨L,hSeed,_⟩ := exists_projectiveSeedLayout_of_componentArity seed (hTree.1.1 w) (hTree.2.2.1 w)
  obtain ⟨U₁,u,hU₁,hpU,hu,hMark⟩ := T.affineHarmonicCornerMarkVector_exists_signedSmoothOn hT p hp w
  obtain ⟨V₁,F,hV₁,hPV,hF,hZ,hSigned⟩ := T.affineHarmonicCornerSourceCoordinate_exists_signedSmoothOn hT p hp v hz
  have huC := (hu p hpU).contDiffAt (hU₁.mem_nhds hpU)
  have hFC := (hF q₀ hPV).contDiffAt (hV₁.mem_nhds hPV)
  have hU₀ : u p = L.marks := by
    funext j
    exact tendsto_nhds_unique (((continuous_apply j).continuousAt.comp huC.continuousAt).tendsto.comp hseq)
      ((L.marks_tendsto j).congr fun k ↦ (hMark (seq k) (hpos k) j).symm)
  have hz₀ : z₀ ∈ d.surface :=
    T.affineNormalizedCenteredSewingPatchWith_mapsTo_fibreSurface hT R v p hp z hz
  have hzSrc : z ∈ ((C v).componentDomain p).surface := T.affineNormalizedCenteredSewingPatchWith_subset_source hT R v hz
  have hF₀ : F q₀ = outputHalfPlaneCoordinate d z₀ := hZ z hzSrc
  have hNe (i : Fin (W.arity w)) : F q₀ ≠ (finiteCoordinate d i : ℂ) := by
    rw [hF₀]
    exact outputHalfPlaneCoordinate_ne_mark d hz₀ i
  have hReg : BlockCoreProjectiveRegular L.block u F q₀ := by
    have h := L.regular (F q₀) hNe
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [q₀,hU₀] using h.radial_ne
    · simpa only [q₀,hU₀] using h.last_ne_output
    · simpa only [q₀,hU₀] using h.neighbor_ne
    · simpa only [q₀,hU₀] using h.width_ne
  have hSeed' (B : ConsecutiveMarkBlock (W.arity w)) (hB : B.first ≠ B.last) :
      BlockSeedProjectiveRegular (L.block B) (u p) := by
    rw [hU₀]
    exact hSeed B hB
  obtain ⟨V₂,hV₂,hqV₂,hSub₂,_,hSmooth⟩ := projectiveBlockSeedCovector_exists_open_smooth seed η hη L.block
    hV₁ hU₁ hF hu hPV hpU hReg hSeed'
  let read (q : Source) := (u q.1,F q)
  have hRead : ContinuousAt (u ∘ (Prod.fst : Source → Param)) q₀ := huC.continuousAt.comp continuousAt_fst
  have hPair : ContinuousAt read q₀ := hRead.prodMk hFC.continuousAt
  have hAngular (B : ConsecutiveMarkBlock T.sewnArity) : ∀ᶠ q in 𝓝 q₀, B ∉ range L.block →
      ∀ x : Fin T.sewnArity → ℝ, StrictMono x → (∀ i, u q.1 i = realBoundaryPoint (x i)) →
        F q ≠ (x B.first : ℂ) → blockMask x B (F q) = 0 := by
    by_cases hB : B ∈ range L.block
    · exact Eventually.of_forall fun _ h ↦ (h hB).elim
    · have hh := L.angular_discard B hB (F q₀) hNe
      rw [← hU₀] at hh
      exact (hPair.eventually hh).mono fun _ h _ ↦ h
  let kept := (Finset.univ.filter (fun B : ConsecutiveMarkBlock (W.arity w) ↦ B.first ≠ B.last)).map L.block
  have hBody (B : ConsecutiveMarkBlock T.sewnArity) : ∀ᶠ q in 𝓝 q₀, B ∉ kept →
      ∀ x : Fin T.sewnArity → ℝ, StrictMono x → (∀ i, u q.1 i = realBoundaryPoint (x i)) →
        blockBodyWeight x B (F q) = 0 := by
    by_cases hB : B ∈ kept
    · exact Eventually.of_forall fun _ h ↦ (h hB).elim
    · have hh := L.body_discard B hB (F q₀) hNe
      rw [← hU₀] at hh
      exact (hPair.eventually hh).mono fun _ h _ ↦ h
  obtain ⟨V₃,hV₃sub,hV₃,hqV₃⟩ := mem_nhds_iff.mp ((eventually_all.2 hAngular).and (eventually_all.2 hBody))
  let V := V₂ ∩ V₃
  let K (q : Source) (x : M) :=
    (projectiveBlockSeedCovector seed η L.block u F q x 1,projectiveBlockSeedCovector seed η L.block u F q x Complex.I)
  refine ⟨V,K,hV₂.inter hV₃,⟨hqV₂,hqV₃⟩,?_,?_⟩
  · exact ((hSmooth 1).prodMk_space (hSmooth Complex.I)).mono (fun _ h ↦ ⟨h.1.1.1,h.2⟩)
  rintro ⟨r,y⟩ ⟨hrV,hrC⟩ hr
  funext x
  let coords := T.affineHarmonicCornerPulledCoordinate hT p hp w r hr
  have hFun := (hF (r,y) (hSub₂ hrV.1)).contDiffAt (hV₁.mem_nhds (hSub₂ hrV.1))
  have hReal (i : Fin T.sewnArity) : u r i = realBoundaryPoint (coords i) :=
    (hMark r hr i).trans (T.affineHarmonicNormalizedCornerGauge_framed_parentMark hT p hp w r hr i)
  have hOrd : StrictMono coords := T.affineHarmonicCornerPulledCoordinate_strictMono hT p hp w r hr
  have hVan₁ (B : ConsecutiveMarkBlock T.sewnArity) (hB : B ∉ range L.block)
      (hAvoid : F (r,y) ≠ (coords B.first : ℂ)) : blockMask coords B (F (r,y)) = 0 :=
    (hV₃sub hrV.2).1 B hB coords hOrd hReal hAvoid
  have hVan₂ (B : ConsecutiveMarkBlock T.sewnArity) (hB : B ∉ kept) : blockBodyWeight coords B (F (r,y)) = 0 :=
    (hV₃sub hrV.2).2 B hB coords hOrd hReal
  have he := T.affineHarmonicBlockSeedCovector_positive_readback hT p hp seed η L.block v w r hr hrC hFun
    (hSigned r hr) (hMark r hr) hVan₁ hVan₂ x
  exact Prod.ext (congrArg (fun f : ℂ →L[ℝ] ℝ ↦ f 1) he).symm
    (congrArg (fun f : ℂ →L[ℝ] ℝ ↦ f Complex.I) he).symm

end JainFirst.NativeInterface.V2.DomainTree
