module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedFrame
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBackground
public import JainFirst.Pairwise.NativeSelectedContinuationSectionNativeZero
public import JainFirst.Pairwise.NativeSelectedContinuationSectionClockBound
public import JainFirst.Unconditional.ContinuationEndJets.ConsumerFit
public import JainFirst.Pairwise.NativeSelectedContinuationSectionFrameConstruct
public import JainFirst.Pairwise.NativeSelectedContinuationSectionRetainTube
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! The full native continuation section on the compact finite sphere product
with exact fixed branes. This covers the compact families, including prescribed
ordinary stages and the original ordinary-to-cylindrical compact end pairs.
Neither the two endpoint data nor their actual complete chords are changed. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)

open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "R³" => Fin 3 → ℝ
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "I" => sphereProductModel D
local notation "Fibre" => (D → R²)
local notation "A" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => (ℝ × Base)
local notation "Y" => StripLp (E := Fibre) 4
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))

set_option synthInstance.maxHeartbeats 160000 in
local instance continuationFredholmFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

set_option maxHeartbeats 9000000 in
/-- At each original compact-product continuation solution, construct its
native weighted chart for both true fixed branes, and the full section of the
unchanged admissible Hilbert family, not a sector-specific trine model. -/
theorem exists_fixedSphereProduct_nativeContinuationSection_withGeometry
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    {form : SmoothTwoForm I Target} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : Λ) {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
      (Ψ : StripW1p δ planes 4 × Λ → Y)
      (L : StripW1p δ planes 4 →L[ℝ] Y) (B : Λ →L[ℝ] Y),
      S.map 0 = u.map ∧
      (∀ b t, S.map b (chordStart, t) = output t ∧ S.map b (chordFinish, t) = input t) ∧
      (∀ b ∈ S.region, ∀ s,
        S.map b (stripParameter s, chordStart) ∈ range j₀ ∧
        S.map b (stripParameter s, chordFinish) ∈ range j₁) ∧
      (∀ b ∈ S.core, ∀ s v, S.frame b (s,0) v ∈ planes false s ↔
        (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (stripMap (S.map b) (s,0)) v) ∧
      (∀ b ∈ S.core, ∀ s v, S.frame b (s,1) v ∈ planes true s ↔
        (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (stripMap (S.map b) (s,1)) v) ∧
      ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Λ)) ∧ Ψ (0, a₀) = 0 ∧
      HasFDerivAt (fun b ↦ Ψ (b, a₀)) L 0 ∧ HasFDerivAt Ψ (L.coprod B) (0, a₀) ∧
      (∀ b : StripW1p δ planes 4, L b =ᵐ[ν] fun z ↦
        (b.val z).2.1 + S.continuationPrincipalInFrame (family.data a₀) z 0 (b.val z).2.2 +
          fderiv ℝ (S.continuationZerothResidualInFrame (family.data a₀) z) 0 (b.val z).1) ∧
      (∀ a : Λ, B a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun a' ↦ S.frame 0 z
          (continuationNativeResidual (family.data a') (S.map 0) z)) a₀ a) ∧
      (∀ b ∈ S.core, ∀ a : Λ,
        ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) Floer.closedStrip ∧
          Ψ (b, a) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
            S.frame b z (continuationNativeResidual (family.data a) (S.map b) z)) ∧
      (∀ b ∈ S.core, ∀ a : Λ, Ψ (b, a) = 0 ↔
        ∀ z ∈ Floer.openStrip, continuationNativeResidual (family.data a) (S.map b) z = 0) ∧
      ∃ (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) u.map)
        (T : CobordismFixedBoundaryCompactTube (cobordismFixedBoundary_sphereProductInclusion D)
          j₀ j₁ u.map F.matrix)
        (l : C(ChordInterval, ℝ))
        (Cav : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L),
      let incl := cobordismFixedBoundary_sphereProductInclusion D
      let ℓ : C(Square, ℝ) := ⟨l ∘ Prod.fst, l.continuous.comp continuous_fst⟩
      let χ := stripMap (ℓ.prodMk (cobordismFixedBoundaryFeature incl u.map F.matrix))
      planes = cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper ∧
      S.compactTube = T.tube ∧ S.radius ≤ T.radius ∧
      (∀ w a (h0 : (0 : Fibre) ∈ ball 0 S.radius),
        ((S.tube_frame w 0 h0).symm a : Fibre) = (F.frame (stripParameter w.1, chordParameter w.2) a : Fibre)) ∧
      (∀ s, l (stripParameter s) = continuationBoundedLength 1 s) ∧
      (∀ z ∈ Floer.closedStrip, Cav.background z = (χ z, fderivWithin ℝ χ Floer.closedStrip z)) ∧
      (∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
        T.smoothReadout ((χ z).2, x) = incl (S.tube (z, x))) ∧
      (∃ Ft : StripProductTransport u.map,
        (∀ k, SphereStripCertifiedTails (stripSphereCoordinate u.map k) (Ft.coords k).matrix) ∧
        F = continuationRetainedCertFrameSphereProduct u.map Ft) := by
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  let c (d : D) (x : Target) : R³ := ofLp (x d : Vec3)
  have hc₀ (d : D) : ContMDiff I 𝓘(ℝ, R³) ∞ (c d) :=
    contMDiff_unitSphere_raw.comp (contMDiff_apply (i := d))
  have hRaw (d : D) : ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w ↦ ofLp (stripMap u.map w d : Vec3)) Floer.closedStrip z‖ ≤ B :=
    by simpa only [c, Function.comp_def] using
      global_firstJet_bound_of_continuationStripFullEndJets hEnd (c d) (hc₀ d)
  obtain ⟨F, ⟨BF, hBF, hFrame⟩, hRotation⟩ :=
    exists_nativeContinuation_productSphereFrameBounded_withTransport u.map u.smooth hRaw
  obtain ⟨T⟩ :=
    exists_cobordismFixedBoundary_compactNativeTube incl j₀ j₁ u.map F.matrix F.frame
      F.matrix_eq u.atLower u.atUpper
  obtain ⟨l, hl, _, _⟩ := exists_continuationBoundedLength_compactification (R := 1) zero_le_one
  let ℓ : C(Square, ℝ) := ⟨l ∘ Prod.fst, l.continuous.comp continuous_fst⟩
  let t : C(Square, ℝ) := ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let p : C(Square, A) := ⟨incl ∘ u.map, incl.contMDiff.continuous.comp u.map.continuous⟩
  let compactFeature : C(Square, Feature) := ℓ.prodMk (cobordismFixedBoundaryFeature incl u.map F.matrix)
  let χ := stripMap compactFeature
  let q (x : Feature × Fibre) := T.smoothReadout (x.1.2, x.2)
  let clock (x : Feature) : Point := (x.1, x.2.1)
  have hq : ContDiff ℝ ∞ q := T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hclock : ContDiff ℝ ∞ clock := contDiff_fst.prodMk contDiff_snd.fst
  have pSmooth : ContDiffOn ℝ ∞ (stripMap p) Floer.closedStrip :=
    (incl.contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have tSmooth : ContDiffOn ℝ ∞ (stripMap t) Floer.closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hℓ : stripMap ℓ = fun z : Point ↦ continuationBoundedLength 1 z.1 := funext fun z ↦ hl z.1
  have ℓSmooth : ContDiffOn ℝ ∞ (stripMap ℓ) Floer.closedStrip := by
    rw [hℓ]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip :=
    ℓSmooth.prodMk (contDiffOn_cobordismFixedBoundary_physicalFeatures incl u.map F u.smooth)
  obtain ⟨BP, hBP, hP⟩ := global_firstJet_bound_of_continuationStripFullEndJets hEnd incl incl.contMDiff
  obtain ⟨BL, hBL, hL⟩ := exists_continuationBoundedLength_firstJetBound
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
  have hBase : t.prodMk (p.prodMk F.matrix) = cobordismFixedBoundaryFeature incl u.map F.matrix := rfl
  rw [hBase] at hB
  obtain ⟨Bχ, _, hBχ⟩ := exists_nativeContinuation_prodMk_firstJetBound ℓ
    (cobordismFixedBoundaryFeature incl u.map F.matrix) ℓSmooth
    (tSmooth.prodMk (pSmooth.prodMk F.matrix_smooth)) hBL hBb (by rwa [hℓ]) hB
  let _ : Nonempty Target := ⟨u.map (chordStart, chordStart)⟩
  obtain ⟨Oa, hOa, hiO, _, ρ, hρ, hleft⟩ :=
    (cobordismFixedBoundary_sphereProductInclusion D).exists_contMDiffOn_retraction
      isOpen_univ (subset_univ _)
  have hCenter (a : Square) : Injective (vertical q (compactFeature a, 0)) ∧ q (compactFeature a, 0) ∈ Oa := by
    let f := cobordismFixedBoundaryFeature incl u.map F.matrix a
    have hV : vertical q (compactFeature a, 0) = fiberDerivative T.smoothReadout (f, 0) := by
      have hQ := hasFDerivAt_fiberDerivative q (hq.differentiable (by simp) (compactFeature a, 0))
      have hT := hasFDerivAt_fiberDerivative T.smoothReadout (T.readout_smooth.differentiable (by simp) (f, 0))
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
  let J := continuationSpatialAmbientStructure incl ρ D₀.complexStructure
  let XH := selectedContinuationAmbientHamiltonian incl ρ family
  let G := principal q clock J
  let H := zeroth q clock J XH
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ Oa) :=
    contDiffOn_continuationSpatialAmbientStructure incl ρ D₀.complexStructure hOa incl.contMDiff hρ
  have hXH : ContDiffOn ℝ ∞ XH (univ ×ˢ Oa) :=
    contDiffOn_selectedContinuationAmbientHamiltonian incl ρ family hω incl.contMDiff hρ
  have hDom : U ×ˢ ball (0 : Fibre) S.radius ⊆ domain q Oa := hRad.symm ▸ hDomain
  obtain ⟨hG₀, hH₀⟩ := contDiffOn_coefficients q clock hq hclock hJ hXH
  have hG := hG₀.mono (prod_mono (subset_rfl : (univ : Set Λ) ⊆ univ) hDom)
  have hH := hH₀.mono (prod_mono (subset_rfl : (univ : Set Λ) ⊆ univ) hDom)
  have hRead (z : Point) (_ : z ∈ Floer.closedStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      q (χ z, x) = incl (S.tube (z, x)) := by
    let a := (stripParameter z.1, chordParameter z.2)
    change T.smoothReadout (cobordismFixedBoundaryFeature incl u.map F.matrix a, x) = _
    rw [← T.exact_readout a x (ball_subset_ball (hRad.trans_le hrT) hx), ← hCompact,
      S.compactTube_pullback]
  have hClock (z : Point) (hz : z ∈ Floer.closedStrip) :
      clock (χ z) = (continuationBoundedLength 1 z.1, z.2) :=
    Prod.ext (hl z.1) (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
  have hCoeffs (a : Λ) (z : Point) (hz : z ∈ Floer.openStrip) (x : Fibre)
      (hx : x ∈ ball (0 : Fibre) S.radius) :
      G (a, bg z, x) = S.continuationPrincipalInFrame (family.data a) z x ∧
      H (a, bg z, x) = S.continuationZerothResidualInFrame (family.data a) z x := by
    have hcZ := Ioo_subset_Icc_self hz
    have hI : Injective (vertical q (χ z, x)) := by
      have hzU : bg z ∈ U := hBg (subset_closure (mem_range_self z))
      have hp : (bg z, x) ∈ domain q Oa := hDom (Set.mem_prod.2 ⟨hzU, hx⟩)
      have hInjective : Injective (vertical q ((bg z).1, x)) := hp.1
      rw [hbg z hcZ] at hInjective
      exact hInjective
    rw [hbg z hcZ]
    exact coefficients_match_native q clock S incl ρ hOa incl.contMDiff hρ
      (fun p _ ↦ hiO (mem_range_self p)) hleft family χ hχ hq hClock hRead a (z := z) hz (x := x) hx hI
  let Ψ := S.spatialRelativeSection bg U hU a₀ G H hG hH 1
  let L := S.spatialLinearization bg U hU (fun x ↦ G (a₀, x)) (fun x ↦ H (a₀, x))
    (contDiffOn_coeff_freeze a₀ hG) (contDiffOn_coeff_freeze a₀ hH)
  have hG' := fun a z hz x hx ↦ (hCoeffs a z hz x hx).1
  have hH' := fun a z hz x hx ↦ (hCoeffs a z hz x hx).2
  obtain ⟨hSmooth, hL, hCore, hState, _⟩ :=
    S.nativeContinuation_relativeSection_realizes family a₀ u hMap bg U hU G H hG hH hBg hG' hH'
  obtain ⟨hZ, B, hTotal, hParam⟩ :=
    S.nativeContinuation_relativeSection_jointAtCenter family a₀ u hMap bg U hU G H hG hH hBg hG' hH'
  have hSideTang := cobordismFixedBoundary_originalWeightedTube_sideTangents F T
    u.atLower u.atUpper hδ S hCompact (le_min le_rfl (hRad.trans_le hrT))
  have hBall (b) (hb : b ∈ S.core) : S.fullBoundedValue b ∈ ball 0 S.radius := by
    have hb' := S.core_subset_region hb
    rwa [S.region_eq_fullBoundedValue_preimage] at hb'
  have hLiteralState (b : StripW1p δ planes 4) : L b =ᵐ[ν] fun z ↦
      (b.val z).2.1 + S.continuationPrincipalInFrame (family.data a₀) z 0 (b.val z).2.2 +
        fderiv ℝ (S.continuationZerothResidualInFrame (family.data a₀) z) 0 (b.val z).1 := by
    filter_upwards [hState b, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hFormula hz
    have hFnear : (fun x ↦ H (a₀, bg z, x)) =ᶠ[𝓝 (0 : Fibre)]
        S.continuationZerothResidualInFrame (family.data a₀) z := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self S.radius_pos : (0 : Fibre) ∈ ball 0 S.radius)]
        with x hx
      exact hH' a₀ z hz x hx
    rwa [hG' a₀ z hz 0 (mem_ball_self S.radius_pos), hFnear.fderiv_eq] at hFormula
  have hBgSmooth : ContDiffOn ℝ ∞ (fun z ↦ bg z) Floer.closedStrip :=
    (hχ.prodMk (hχ.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp))).congr hbg
  let Meta : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L :=
    { background := bg
      domain := U
      domain_open := hU
      background_mem := hBg
      background_smooth := hBgSmooth
      principal := G
      zeroth := H
      principal_smooth := hG
      zeroth_smooth := hH
      principal_native := hG'
      zeroth_native := hH'
      section_eq := rfl
      linearization_eq := rfl }
  refine ⟨planes, S, Ψ, L, B, hMap, ?_, hSides, ?_, ?_, hSmooth, hZ, hL, hTotal, hLiteralState, hParam, hCore, ?_, ?_⟩
  · intro b t
    exact ⟨(hEnds b t).1.trans (u.atOutput t), (hEnds b t).2.trans (u.atInput t)⟩
  · exact fun b hb s v ↦ hSideTang.1 b hb (hBall b hb) s v
  · exact fun b hb s v ↦ hSideTang.2 b hb (hBall b hb) s v
  · exact fun _ hb a ↦ S.nativeContinuation_core_zero_iff_nativeEquation
      family a₀ u hMap bg U hU G H hG hH hBg hG' hH' hb a
  · exact ⟨F, T, l, Meta, rfl, hCompact, hRad.trans_le hrT, hOriginFrame, hl, hbg, hRead, hRotation⟩

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationSection.exists_fixedSphereProduct_nativeContinuationSection_withGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_fixedSphereProduct_nativeContinuationSection_withGeometry

end JainFirst.Pairwise.NativeSelectedContinuationSection
