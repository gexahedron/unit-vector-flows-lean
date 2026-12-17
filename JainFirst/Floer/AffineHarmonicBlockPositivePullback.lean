module

public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
public import JainFirst.Floer.SignedProjectiveBlockCovectors
public import JainFirst.Floer.AffineHarmonicCornerPositiveCoordinates
public import JainFirst.Floer.SewingPatchCompactRegions
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.Data

/-! Exact positive pullback in the signed coordinate models of the harmonic chart. -/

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

private theorem centeredRegion_eventually_mem {v : Fin (T.edges+1)} {a : Param} {z : ℂ}
    (hz : z ∈ ((C v).componentDomain a).surface) (hC : (a,z) ∈ (C v).region) :
    ∀ᶠ w in 𝓝[((C v).componentDomain a).surface] z, (a,w) ∈ (C v).region := by
  let S := ((C v).componentDomain a).surface
  let e (w : S) : T.affineBodySource hT v := ⟨(a,w.val),w.property⟩
  have he : Continuous e := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hopen := T.affineNormalizedCenteredSewingPatchWith_region_open hT R
    ((harmonicCenteredRadiiProfile O).regular T hT) v
  obtain ⟨U,hU,hUe⟩ := isOpen_induced_iff.mp (hopen.preimage he)
  have hzU : z ∈ U := (Set.ext_iff.mp hUe (⟨z,hz⟩ : S)).mpr hC
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)] with w hw hwU
  exact (Set.ext_iff.mp hUe (⟨w,hw⟩ : S)).mp hwU

variable (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)

local notation "pPhys" => Q p
local notation "hPhys" => (fun e ↦ Iff.mpr (T.affineBodyCompressedParametersWith_nonneg_iff hT R p e) (hp e))
local notation "U" => T.withComponentDomains (T.bodyDomains hT (Prod.snd pPhys))
local notation "hU" => withComponentDomains_valid hT (T.bodyDomains hT (Prod.snd pPhys))
local notation "A" => affineContract U hU pPhys hPhys
local notation "W" => EdgeSetContraction.tree (AffineContraction.contraction A)

set_option maxHeartbeats 2200000 in
/-- On an actual retained positive cut, the smooth projective model has the
literal native source derivative and exactly the selected Hamiltonian value. -/
theorem affineHarmonicBlockCovector_positive_readback {ι : Type} [Fintype ι]
    (e : ι ↪ ConsecutiveMarkBlock T.sewnArity)
    (v : Fin (T.edges+1)) (w : Fin ((W).edges+1))
    (r : SewingParameters T.edges T.bodyCount) (hr : SewingPositive r) {z : ℂ}
    (hz : (r,z) ∈ (C v).region) {F : Source → ℂ} {u : Param → Fin T.sewnArity → ℂ}
    (hF : ContDiffAt ℝ ∞ F (r,z)) (hu : ContDiffAt ℝ ∞ u r)
    (hSigned : ∀ t, (r,t) ∈ (C v).region → F (r,t) = outputHalfPlaneCoordinate ((W).domain w)
      ((T.affineHarmonicNormalizedCornerGauge hT p hp w r hr).invFun ((C v).embed r t)))
    (hMark : ∀ i, u r i = (outputFrame ((W).domain w)).toFun
      ((T.affineHarmonicNormalizedCornerGauge hT p hp w r hr).invFun
        (((C (0 : Fin (T.edges+1))).parentDomain r).puncture i.succ)))
    (hVan : ∀ B : ConsecutiveMarkBlock T.sewnArity, B ∉ range e →
      F (r,z) ≠ (T.affineHarmonicCornerPulledCoordinate hT p hp w r hr B.first : ℂ) →
        blockMask (T.affineHarmonicCornerPulledCoordinate hT p hp w r hr) B (F (r,z)) = 0)
    (x : M) (v' : ℂ) :
    sewingPullback (D) (C v) r z v' x =
      (∑ i : ι, signedProjectiveBlockCovector (blockPairData P X (e i)) (e i) u F (r,z) x) v' := by
  let G := T.affineHarmonicNormalizedCornerGauge hT p hp w r hr
  let g := T.affineNormalizedBodyGauge hT v (Q r) (positiveQ r hr)
  let a := T.affineHarmonicCornerForwardAffine hT p hp w r hr
  let coords := T.affineHarmonicCornerPulledCoordinate hT p hp w r hr
  let parent := (C v).parentDomain r
  let body := (C v).componentDomain r
  have hGeom := T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v r hr
  have hzS := hGeom.2.2.1 hz
  have hpY := hGeom.2.2.2 hz
  have hEmbed := T.affineNormalizedCenteredSewingPatchWith_eq_actual hT R v r hr
  have hloc : ∀ᶠ t in 𝓝[body.surface] z, (r,t) ∈ (C v).region :=
    T.centeredRegion_eventually_mem hT hzS hz
  have hW : ∀ᶠ t in 𝓝[body.surface] z, outputHalfPlaneCoordinate parent (g.toFun t) =
      (a.scale : ℂ) * F (r,t) + (a.offset : ℂ) := by
    filter_upwards [hloc] with t ht
    have hb : (C v).embed r t ∈ parent.surface := hGeom.2.2.2 ht
    have hCoord := T.affineHarmonicNormalizedCornerGauge_inverse_coordinate hT p hp w r hr hb
    change outputHalfPlaneCoordinate parent ((C v).embed r t) =
      (a.scale : ℂ) * outputHalfPlaneCoordinate ((W).domain w) (G.invFun ((C v).embed r t)) + (a.offset : ℂ) at hCoord
    rw [← hSigned t ht,hEmbed ht] at hCoord
    exact hCoord
  have hReal (i : Fin T.sewnArity) : u r i = realBoundaryPoint (coords i) :=
    (hMark i).trans (T.affineHarmonicNormalizedCornerGauge_framed_parentMark hT p hp w r hr i)
  have hCenter (i : Fin T.sewnArity) : finiteCoordinate parent i = a.scale * coords i + a.offset :=
    T.affineHarmonicCornerForwardAffine_coordinate hT p hp w r hr i
  have hOrd : StrictMono coords := T.affineHarmonicCornerPulledCoordinate_strictMono hT p hp w r hr
  have hgP : g.toFun z ∈ parent.surface := hEmbed hz ▸ hpY
  have hVanish (B : ConsecutiveMarkBlock T.sewnArity) (hB : B ∉ range e) :
      blockMask coords B (F (r,z)) = 0 := by
    apply hVan B hB
    intro hnz
    have hEq : outputHalfPlaneCoordinate parent (g.toFun z) =
        (a.scale : ℂ) * F (r,z) + (a.offset : ℂ) := mem_of_mem_nhdsWithin hzS hW
    rw [hnz] at hEq
    apply outputHalfPlaneCoordinate_ne_mark parent hgP B.first
    rw [hEq,hCenter B.first]
    push_cast
    rfl
  have hExact := signedProjectiveBlockCovectorSum_eq_pullback P X e body parent g hu hF hzS hgP
    coords hOrd hReal a.scale_pos hW hCenter hVanish x
  have hopen := T.affineNormalizedCenteredSewingPatchWith_region_open hT R
    ((harmonicCenteredRadiiProfile O).regular T hT) v
  have hDeriv := (C v).embed_fderivWithin_eq_of_gauge hopen r hzS hz g hEmbed
  rw [sewingPullback,oneForm,← PolygonData.hamiltonianForm_apply,hEmbed hz,hDeriv]
  change ((D).polygonData T.sewnArity X parent).hamiltonianForm (g.toFun z) x
    (fderivWithin ℝ g.toFun closedDisc z v') = _
  rw [blockFloerGeometry_form parent (T.sewnArity_stable hT) P X J hJ degree hgP x]
  exact congrArg (fun K' : ℂ →L[ℝ] ℝ ↦ K' v') hExact

end JainFirst.NativeInterface.V2.DomainTree
