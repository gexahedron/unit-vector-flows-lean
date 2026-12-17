module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedFrame
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-!
# Retain the original compact transport before constructing the section

The original bounded-frame construction already produces a certified
finite rotation transport. Here its public retaining variant supplies
that transport alongside the one chosen ambient frame. The original
compact length, feature, readout and clock formulas are also retained.

The given-reference section constructor is then called once on this same
inherited C. No certificate is inferred for a previously erased arbitrary
reference, no independent frame is identified, and no fixed-cap Fredholm
operator is substituted for the actual relative-section operator.

The retained certificate concerns the original geometric frame tails.
It is not a spectral, Fredholm, closed-range or index conclusion.
This source is uncompiled and outside the active implementation manifest.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "R³" => Fin 3 → ℝ
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

section Reference

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Fibre" => D → R²
local notation "A" => D → Vec3
local notation "Feature" => CompactReadoutFeature D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The same richer compact reference together with the construction-time
transport and literal readout formulas needed for its actual end analysis. -/
structure CertifiedFixedSphereProductReadout
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    {form : SmoothTwoForm I Target} {K : ContinuationData form}
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    (δ R : ℝ) extends RetainedFixedSphereProductReadout j₀ j₁ u δ R where
  transport : StripProductTransport u.map
  transport_certified : ∀ k,
    SphereStripCertifiedTails (stripSphereCoordinate u.map k) (transport.coords k).matrix
  frame_eq_transport : ambientFrame =
    continuationRetainedCertFrameSphereProduct u.map transport
  compactLength : C(ChordInterval, ℝ)
  compactLength_eq : ∀ s,
    compactLength (stripParameter s) = continuationBoundedLength R s
  compactFeature_eq : compactFeature =
    (⟨compactLength ∘ Prod.fst, compactLength.continuous.comp continuous_fst⟩ :
      C(Square, ℝ)).prodMk
        (cobordismFixedBoundaryFeature (cobordismFixedBoundary_sphereProductInclusion D)
          u.map ambientFrame.matrix)
  readout_eq_compact : readout =
    fun x : Feature × Fibre ↦ physicalCompactTube.smoothReadout (x.1.2, x.2)
  clock_eq_projection : clock = fun x : Feature ↦ (x.1, x.2.1)

/-- Use the original stronger bounded-frame supplier, then retain every
witness while carrying out the unchanged compact readout construction. -/
theorem exists_certifiedFixedSphereProductReadout
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    {form : SmoothTwoForm I Target} {K : ContinuationData form}
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ)
    (R : ℝ) (hR : 0 ≤ R) :
    Nonempty (CertifiedFixedSphereProductReadout j₀ j₁ u δ R) := by
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  let c (d : D) (x : Target) : R³ := ofLp (x d : Vec3)
  have hc₀ (d : D) : ContMDiff I 𝓘(ℝ, R³) ∞ (c d) :=
    contMDiff_unitSphere_raw.comp (contMDiff_apply (i := d))
  have hRaw (d : D) : ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w ↦ ofLp (stripMap u.map w d : Vec3)) Floer.closedStrip z‖ ≤ B :=
    by simpa only [c, Function.comp_def] using
      global_firstJet_bound_of_continuationStripFullEndJets hEnd (c d) (hc₀ d)
  obtain ⟨F, ⟨BF, hBF, hFrame⟩, Ft, hCert, hF⟩ :=
    exists_nativeContinuation_productSphereFrameBounded_withTransport u.map u.smooth hRaw
  obtain ⟨T⟩ := exists_cobordismFixedBoundary_compactNativeTube incl j₀ j₁ u.map
    F.matrix F.frame F.matrix_eq u.atLower u.atUpper
  obtain ⟨l, hl, _, _⟩ := exists_continuationBoundedLength_compactification hR
  let ℓ : C(Square, ℝ) := ⟨l ∘ Prod.fst, l.continuous.comp continuous_fst⟩
  let t : C(Square, ℝ) := ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let p : C(Square, A) := ⟨incl ∘ u.map, incl.contMDiff.continuous.comp u.map.continuous⟩
  let compactFeature : C(Square, Feature) :=
    ℓ.prodMk (cobordismFixedBoundaryFeature incl u.map F.matrix)
  let χ := stripMap compactFeature
  let q (x : Feature × Fibre) := T.smoothReadout (x.1.2, x.2)
  let clock (x : Feature) : Point := (x.1, x.2.1)
  have hq : ContDiff ℝ ∞ q := T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hclock : ContDiff ℝ ∞ clock := contDiff_fst.prodMk contDiff_snd.fst
  have pSmooth : ContDiffOn ℝ ∞ (stripMap p) Floer.closedStrip :=
    (incl.contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have tSmooth : ContDiffOn ℝ ∞ (stripMap t) Floer.closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hℓ : stripMap ℓ = fun z : Point ↦ continuationBoundedLength R z.1 :=
    funext fun z ↦ hl z.1
  have ℓSmooth : ContDiffOn ℝ ∞ (stripMap ℓ) Floer.closedStrip := by
    rw [hℓ]
    exact ((contDiff_continuationBoundedLength R).comp contDiff_fst).contDiffOn
  have hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip :=
    ℓSmooth.prodMk (contDiffOn_cobordismFixedBoundary_physicalFeatures incl u.map F u.smooth)
  obtain ⟨BP, hBP, hP⟩ := global_firstJet_bound_of_continuationStripFullEndJets hEnd incl incl.contMDiff
  obtain ⟨BL, hBL, hL⟩ := exists_continuationBoundedLength_firstJetBound_at R hR
  have ht (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (stripMap t) Floer.closedStrip z‖ ≤ ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
    let L := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hD : HasFDerivWithinAt (stripMap t) L Floer.closedStrip z :=
      (L.hasFDerivAt.hasFDerivWithinAt).congr
        (fun w hw ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hw))
        (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
    rw [hD.fderivWithin (uniqueDiffOn_closedStrip z hz)]
  obtain ⟨Bpf, hBpf, hpf⟩ := exists_nativeContinuation_prodMk_firstJetBound p F.matrix
    pSmooth F.matrix_smooth hBP hBF hP hFrame
  obtain ⟨Bb, hBb, hB⟩ := exists_nativeContinuation_prodMk_firstJetBound t (p.prodMk F.matrix)
    tSmooth (pSmooth.prodMk F.matrix_smooth) (norm_nonneg _) hBpf ht hpf
  have hBase : t.prodMk (p.prodMk F.matrix) =
      cobordismFixedBoundaryFeature incl u.map F.matrix := rfl
  rw [hBase] at hB
  obtain ⟨Bχ, _, hBχ⟩ := exists_nativeContinuation_prodMk_firstJetBound ℓ
    (cobordismFixedBoundaryFeature incl u.map F.matrix) ℓSmooth
    (tSmooth.prodMk (pSmooth.prodMk F.matrix_smooth)) hBL hBb (by rwa [hℓ]) hB
  let _ : Nonempty Target := ⟨u.map (chordStart, chordStart)⟩
  obtain ⟨Oa, hOa, hiO, _, ρ, hρ, hleft⟩ :=
    (cobordismFixedBoundary_sphereProductInclusion D).exists_contMDiffOn_retraction
      isOpen_univ (subset_univ _)
  have hCenter (a : Square) :
      Injective (vertical q (compactFeature a, 0)) ∧ q (compactFeature a, 0) ∈ Oa := by
    let f := cobordismFixedBoundaryFeature incl u.map F.matrix a
    have hV : vertical q (compactFeature a, 0) = fiberDerivative T.smoothReadout (f, 0) := by
      have hQ := hasFDerivAt_fiberDerivative q (hq.differentiable (by simp) (compactFeature a, 0))
      have hT := hasFDerivAt_fiberDerivative T.smoothReadout
        (T.readout_smooth.differentiable (by simp) (f, 0))
      simpa only [vertical, fiberDerivative] using hQ.unique hT
    refine ⟨hV.symm ▸ T.readout_deriv_injective a 0 (mem_ball_self T.radius_pos), ?_⟩
    change T.smoothReadout (f, 0) ∈ Oa
    rw [← T.exact_readout a 0 (mem_ball_self T.radius_pos)]
    exact hiO (mem_range_self _)
  obtain ⟨bg, U, r, hU, hr, hrT, hbg, hBg, hDomain⟩ :=
    exists_nativeContinuationCoefficientRadius compactFeature hχ hBχ q hq hOa T.radius_pos hCenter
  obtain ⟨S, hCompact, hRad, hMap, hOriginFrame, hEnds, hSides⟩ :=
    exists_nativeContinuationWeightedTube_retainingCompact incl j₀ j₁ u.map F.matrix F.frame
      F.matrix_eq u.atLower u.atUpper u.smooth F.matrix_smooth T r hr hrT δ hδ
  let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
  have hDom : U ×ˢ ball (0 : Fibre) S.radius ⊆ domain q Oa := hRad.symm ▸ hDomain
  have hRead (z : Point) (_ : z ∈ Floer.closedStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      q (χ z, x) = incl (S.tube (z, x)) := by
    let a := (stripParameter z.1, chordParameter z.2)
    change T.smoothReadout (cobordismFixedBoundaryFeature incl u.map F.matrix a, x) = _
    rw [← T.exact_readout a x (ball_subset_ball (hRad.trans_le hrT) hx), ← hCompact,
      S.compactTube_pullback]
  have hClock (z : Point) (hz : z ∈ Floer.closedStrip) :
      clock (χ z) = (continuationBoundedLength R z.1, z.2) :=
    Prod.ext (hl z.1) (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
  have hSideTang := cobordismFixedBoundary_originalWeightedTube_sideTangents F T
    u.atLower u.atUpper hδ S hCompact (le_min le_rfl (hRad.trans_le hrT))
  have hBall (b) (hb : b ∈ S.core) : S.fullBoundedValue b ∈ ball 0 S.radius := by
    have hb' := S.core_subset_region hb
    rwa [S.region_eq_fullBoundedValue_preimage] at hb'
  exact ⟨{
    planes := planes
    tube := S
    map_zero := hMap
    ends := fun b t ↦ ⟨(hEnds b t).1.trans (u.atOutput t),
      (hEnds b t).2.trans (u.atInput t)⟩
    sides := hSides
    lower_tangent := fun b hb s v ↦ hSideTang.1 b hb (hBall b hb) s v
    upper_tangent := fun b hb s v ↦ hSideTang.2 b hb (hBall b hb) s v
    feature := χ
    feature_smooth := hχ
    readout := q
    readout_smooth := hq
    clock := clock
    clock_smooth := hclock
    clock_eq := hClock
    readout_eq := hRead
    ambientDomain := Oa
    ambientDomain_open := hOa
    normalize := ρ
    normalize_smooth := hρ
    inclusion_mem := fun p _ ↦ hiO (mem_range_self p)
    normalize_leftInverse := hleft
    background := bg
    backgroundDomain := U
    backgroundDomain_open := hU
    background_mem := hBg
    background_jet := hbg
    coefficientDomain := hDom
    compactFeature := compactFeature
    feature_eq_stripMap := rfl
    ambientFrame := F
    physicalCompactTube := T
    planes_eq_original := rfl
    physicalFeature_firstJetBound := ⟨Bb, hBb, hB⟩
    tube_compact_eq := hCompact
    tube_radius_le_compact := hRad.trans_le hrT
    tube_frame_zero := hOriginFrame
    transport := Ft
    transport_certified := hCert
    frame_eq_transport := hF
    compactLength := l
    compactLength_eq := hl
    compactFeature_eq := rfl
    readout_eq_compact := rfl
    clock_eq_projection := rfl }⟩

end Reference

section Packet

open NativeRelativeContinuation

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

/-- Choose the transport-retaining reference first and feed that exact
inherited C to the given-reference section constructor once. The reference
equality is constructed in the result, with all certificates still on C. -/
theorem exists_retainedCompactSectionConstruction_with_certifiedGeometry
    (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ C : CertifiedFixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2),
      ∃ P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ,
        P.reference =
          C.toRetainedFixedSphereProductReadout.toFixedSphereProductReadout ∧
        Nonempty (FixedSphereProductReadoutGeometry P.reference) := by
  obtain ⟨C⟩ := exists_certifiedFixedSphereProductReadout
    j₀ j₁ u hδ hEnd (|p₀.1| + 2) (by positivity)
  obtain ⟨P, hP, hGeometry⟩ := exists_retainedCompactSectionConstruction_at_geometry
    (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) (p₀ := p₀) (u := u)
    C.toRetainedFixedSphereProductReadout
  exact ⟨C, P, hP, hGeometry⟩

end Packet
end JainFirst.Pairwise.NativeRelativeContinuationSection
