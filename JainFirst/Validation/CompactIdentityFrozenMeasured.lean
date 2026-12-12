module

public import JainFirst.Validation.CompactIdentityStationaryNormalized
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianFirstJet
public import JainFirst.Native.StripAnalysis.CRCoefficientCore
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenFeatureJetSmooth
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! The measured frozen time symbol of the original stationary compact
identity row. The real-valued capped longitudinal clock is not substituted
for the constant frozen clock: ordinary identity data are exactly independent
of the longitudinal variable, and the same horizontal jet is read on both
sides. Definitional original measure and all three raw slots. Uncompiled. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactIdentityFace

open JainFirst.Pairwise Floer Floer.V4 NativeInterface.V2 Analysis
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.RelativeIdentityRegularity
  NativeSelectedContinuationSection NativeSelectedContinuationFredholm
  JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

local instance compactIdentityMeasuredFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {Edge : Type} [Fintype Edge]
local notation "D" => Dart Edge
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Form" => sphereProductForm D
local notation "Fibre" => D → R²
local notation "Ambient" => D → Vec3
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData Form}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br c : HilbertParameters}
  {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
  {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}



variable (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u δ)
  (K : FixedSphereProductReadoutGeometry P.reference)
  (hMap : ∀ q : Square, u.map q = input.val q.2)

local notation "G" => compactIdentity_clockFrozenFrame P K hMap
local notation "T" => compactIdentity_clockFrozenCompactTube P K hMap

local notation "Feature" => CompactReadoutFeature D
local notation "Width" => Icc (0 : ℝ) 1
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Trace" =>
  cobordismFixedBoundaryTracePlanes j₀ j₁ u.map G.frame u.atLower u.atUpper

local notation "Data" => selectedCompactRelativeData Qf Qr bf br 0 c
local notation "qRead" => (fun p : Feature × Fibre ↦ T.smoothReadout (p.1.2,p.2))
local notation "clock" => (fun p : Feature ↦ (p.1,p.2.1))
local notation "χTime" => compactContinuationFrozenFeatureAt 0 incl u.map G.matrix false
local notation "J" => continuationSpatialAmbientStructure incl P.reference.normalize Data.complexStructure
local notation "H" => (fun p : (HilbertParameters × Point) × Ambient ↦
  continuationSpatialAmbientHamiltonian (form := Form) incl P.reference.normalize Data.hamiltonian
    (p.1.2,p.2))
local notation "β" => closedFrozenFeatureJet χTime
local notation "Jf" => (fun t ↦ principal qRead clock J (c, frozenFeatureJet χTime t, (0 : Fibre)))
local notation "Zf" => (fun t ↦ fderiv ℝ (fun x : Fibre ↦
  zeroth qRead clock J H (c, frozenFeatureJet χTime t,x)) 0)

private theorem frozenFeature_width : ContDiffOn ℝ ∞ χTime Width := by
  let F := K.ambientFrame
  have hf : ContDiffOn ℝ ∞ (fun t ↦ cobordismFixedBoundaryFeature incl u.map F.matrix
      (stripParameter 0,chordParameter t)) Width :=
    (contDiffOn_cobordismFixedBoundary_physicalFeatures incl u.map F u.smooth).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht ↦ ht)
  refine (contDiffOn_const.prodMk hf).congr ?_
  intro t ht
  change ((0 : ℝ)+1, ((chordParameter t : ℝ), incl (u.map (chordFinish,chordParameter t)),
      F.matrix (stripParameter 0,chordParameter t))) =
    ((0 : ℝ)+1, ((chordParameter t : ℝ), incl (u.map (stripParameter 0,chordParameter t)),
      F.matrix (stripParameter 0,chordParameter t)))
  rw [hMap (chordFinish,chordParameter t), hMap (stripParameter 0,chordParameter t)]

/-- Literal compact readout of the frozen strip and its full first jet.
No longitudinal derivative of the clock itself is used by the coefficients:
the horizontal columns both differentiate the same displaced physical map. -/
theorem compactIdentity_frozenCoefficients_match_native
    (S' : SpatialStripTube Model (M := Target) δ Trace)
    (hT' : S'.compactTube = T.tube) (hR : S'.radius = T.radius)
    {z : Point} (hz : z ∈ openStrip) {x : Fibre} (hx : x ∈ ball 0 S'.radius) :
    principal qRead clock J (c, frozenFeatureJet χTime z.2,x) =
        S'.continuationPrincipalInFrame Data z x ∧
      zeroth qRead clock J H (c, frozenFeatureJet χTime z.2,x) =
        S'.continuationZerothResidualInFrame Data z x := by
  let χ (w : Point) := χTime w.2
  have hχ : ContDiffOn ℝ ∞ χ closedStrip :=
    (frozenFeature_width P K hMap).comp contDiff_snd.contDiffOn (fun _ ht ↦ ht)
  obtain ⟨hq,_⟩ := compactFrozenReadoutGeometry_at 0 incl j₀ j₁ u.map G T false
  have hRead : ∀ w ∈ closedStrip, ∀ v ∈ ball (0 : Fibre) S'.radius,
      qRead (χ w,v) = incl (S'.tube (w,v)) := by
    intro w _ v hv
    rw [hR] at hv
    rw [← S'.compactTube_pullback,hT']
    exact (T.exact_readout (chordFinish,chordParameter w.2) v hv).symm
  have hI : Injective (vertical qRead (χ z,x)) := by
    let f := cobordismFixedBoundaryFeature incl u.map G.matrix (chordFinish,chordParameter z.2)
    have hv : vertical qRead (χ z,x) = fiberDerivative T.smoothReadout (f,x) := by
      have hq' := hasFDerivAt_fiberDerivative qRead
        (hq.differentiable (by simp) (χ z,x))
      have hT := hasFDerivAt_fiberDerivative T.smoothReadout
        (T.readout_smooth.differentiable (by simp) (f,x))
      change fiberDerivative qRead (χ z,x) = _
      exact hq'.unique hT
    rw [hv]
    exact T.readout_deriv_injective (chordFinish,chordParameter z.2) x (hR ▸ hx)
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hχ2 := ((frozenFeature_width P K hMap).differentiableOn (by simp) z.2 hzC).differentiableAt
    (Icc_mem_nhds hz.1 hz.2)
  have hN : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hjet : (χ z, fderivWithin ℝ χ closedStrip z) = frozenFeatureJet χTime z.2 := by
    refine Prod.ext rfl ?_
    rw [fderivWithin_of_mem_nhds hN]
    exact (hχ2.hasFDerivAt.comp z hasFDerivAt_snd).fderiv
  rw [← hjet]
  let y := S'.tube (z,x)
  let e := S'.tube_frame z x hx
  let di := mfderiv Model 𝓘(ℝ, Ambient) incl y
  let zf : Point := (1,z.2)
  let Jy := Data.complexStructure.tangentEndomorphism (z,y)
  let Xy := Form.hamiltonianVectorField (fun p ↦ Data.hamiltonian (z,p)) y
  let jet := ((χ z, fderivWithin ℝ χ closedStrip z),x)
  have hsrc : sourceAmbient qRead clock jet = (zf,incl y) := by
    change (clock (χ z),qRead (χ z,x)) = _
    rw [hRead z hzC x hx]
    exact Prod.ext (Prod.ext (by norm_num [χ, compactContinuationFrozenFeatureAt, zf])
      (congrArg Subtype.val (projIcc_of_mem zero_le_one hzC))) rfl
  have hJ (v : TangentSpace Model y) : J (zf,incl y) (di v) = di (Jy v) := by
    calc
      _ = di (Data.complexStructure.tangentEndomorphism (zf,y) v) :=
        continuationSpatialAmbientStructure_apply_inclusion incl P.reference.normalize
          Data.complexStructure P.reference.ambientDomain_open incl.contMDiff
          P.reference.normalize_smooth P.reference.inclusion_mem P.reference.normalize_leftInverse zf y v
      _ = _ := by
        simp only [Jy, selectedCompactRelativeData_identity, identity_complexStructure, zf]
  have hH : H ((c,zf),incl y) = di Xy := by
    calc
      _ = di (Form.hamiltonianVectorField (fun p ↦ Data.hamiltonian (zf,p)) y) :=
        continuationSpatialAmbientHamiltonian_apply_inclusion incl P.reference.normalize
          Data.hamiltonian P.reference.normalize_leftInverse zf y
      _ = _ := by simp only [Xy, selectedCompactRelativeData_identity] <;> rfl
  have hV (v : Fibre) : vertical qRead (χ z,x) v = di (e.symm v) :=
    vertical_matches_frame qRead S' incl incl.contMDiff χ hq hRead hzC hx v
  have hInv (v : TangentSpace Model y) :
      cobordismFixedBoundary_smoothLeftInverse (vertical qRead (χ z,x)) (di v) = e v :=
    inverse_matches_frame qRead S' incl incl.contMDiff χ hq hRead hzC hx hI v
  have hHor (v : Point) :
      horizontal qRead jet v =
        di (mfderiv 𝓘(ℝ, Point) Model (fun w ↦ S'.tube (w,x)) z v) :=
    horizontal_matches_frame qRead S' incl incl.contMDiff χ hχ hq hRead hz hx v
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    simp only [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left hx]
    change cobordismFixedBoundary_smoothLeftInverse (vertical qRead (χ z,x))
      (J (sourceAmbient qRead clock jet) (vertical qRead (χ z,x) v)) = e (Jy (e.symm v))
    rw [hsrc,hV,hJ,hInv]
  · simp only [SpatialStripTube.continuationZerothResidualInFrame,dite_eq_left hx]
    let ds := mfderiv 𝓘(ℝ, Point) Model (fun w ↦ S'.tube (w,x)) z (1,0)
    let dt := mfderiv 𝓘(ℝ, Point) Model (fun w ↦ S'.tube (w,x)) z (0,1)
    change cobordismFixedBoundary_smoothLeftInverse (vertical qRead (χ z,x))
      (horizontal qRead jet (1,0) + J (sourceAmbient qRead clock jet)
        (horizontal qRead jet (0,1) -
          H ((c,(sourceAmbient qRead clock jet).1),(sourceAmbient qRead clock jet).2))) =
      e (ds + Jy (dt - Xy))
    rw [hsrc,hHor,hHor,hH,← map_sub,hJ,← map_add,hInv]

/-- Reading the zeroth coefficient on a fibre germ is essential here.
Equality of the physical residual value at zero would not determine it. -/
theorem compactIdentity_frozenFirstJet_eq_timeSymbol
    (S' : SpatialStripTube Model (M := Target) δ Trace)
    (hT' : S'.compactTube = T.tube) (hR : S'.radius = T.radius)
    {z : Point} (hz : z ∈ openStrip) (j : Fibre × Fibre × Fibre) :
    S'.shiftedPairFirstJet A (fun _ ↦ (0 : Fibre)) z j =
      j.2.1 + Jf z.2 j.2.2 + Zf z.2 j.1 := by
  have hJ : Jf z.2 = S'.pairPrincipalInFrame A z 0 := by
    refine (compactIdentity_frozenCoefficients_match_native P K hMap S' hT' hR hz
      (mem_ball_self S'.radius_pos)).1.trans ?_
    rw [selectedCompactRelativeData_identity, identity_principal]
  have hZ : (fun x : Fibre ↦ zeroth qRead clock J H (c, frozenFeatureJet χTime z.2,x)) =ᶠ[𝓝 0]
      S'.shiftedPairResidual (fun _ ↦ (0 : Fibre)) A z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self S'.radius_pos)] with x hx
    refine (compactIdentity_frozenCoefficients_match_native P K hMap S' hT' hR hz hx).2.trans ?_
    rw [selectedCompactRelativeData_identity,identity_zeroth]
    simp only [SpatialStripTube.shiftedPairResidual,fderivWithin_const,
      ContinuousLinearMap.zero_apply,map_zero,zero_add,add_zero]
  unfold SpatialStripTube.shiftedPairFirstJet
  rw [← hJ,← hZ.fderiv_eq]

/-- There are actual bounded measured coefficients for the literal open
strip. The potential uses the within-jet at the closed-width endpoints
to prove the compact bound, not a two-sided derivative of time clamping.
The principal does not depend on the feature derivative. -/
theorem compactIdentity_frozenTimeSymbol_measured :
    ContDiffOn ℝ ∞ Jf Width ∧
      ∃ M : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
        ∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre,
          M z j = j.2.1 + Jf z.2 j.2.2 + Zf z.2 j.1 := by
  let U := P.reference.ambientDomain
  let V := NativeSelectedContinuationSection.domain qRead U
  let Jc := fun t ↦ principal qRead clock J (c,β t,(0 : Fibre))
  let Kc := fun p ↦ zeroth qRead clock J H (c,p)
  let Zc := fun t ↦ fderiv ℝ (fun x : Fibre ↦ Kc (β t,x)) 0
  let f := fun t ↦ (β t,(0 : Fibre))
  obtain ⟨hq,hGeom⟩ := compactFrozenReadoutGeometry_at 0 incl j₀ j₁ u.map G T false
  have hχ := frozenFeature_width P K hMap
  have hc : ContDiff ℝ ∞ clock := contDiff_fst.prodMk contDiff_snd.fst
  have hβ := closedFrozenFeatureJet_contDiffOn χTime
    (hχ.comp contDiff_snd.contDiffOn (fun (_ : Point) ht ↦ ht))
  have hf : ContDiffOn ℝ ∞ f Width := hβ.prodMk contDiffOn_const
  have hInto : MapsTo f Width V := by
    intro t ht
    exact ⟨(hGeom t).2.2, (hGeom t).1.symm ▸ P.reference.inclusion_mem (mem_univ _)⟩
  have hV : IsOpen V :=
    isOpen_domain qRead hq P.reference.ambientDomain_open
  have hJ := contDiffOn_continuationSpatialAmbientStructure incl P.reference.normalize Data.complexStructure
    P.reference.ambientDomain_open incl.contMDiff P.reference.normalize_smooth
  have hH := contDiffOn_continuationSpatialAmbientHamiltonian (form := Form) incl P.reference.normalize
    (sphereProductForm_isSymplectic D).isNondegenerate incl.contMDiff
    P.reference.normalize_smooth Data.hamiltonian
  have hH' : ContDiffOn ℝ ∞ H (univ ×ˢ U) :=
    hH.comp (contDiffOn_fst.snd.prodMk contDiffOn_snd) (fun _ h ↦ ⟨mem_univ _,h.2⟩)
  obtain ⟨hP,hK⟩ := contDiffOn_coefficients qRead clock hq hc hJ hH'
  have hW : ContDiffOn ℝ ∞ Kc V :=
    hK.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht ↦ ⟨mem_univ _,ht⟩)
  have hJC : ContDiffOn ℝ ∞ Jc Width :=
    hP.comp (contDiffOn_const.prodMk hf) (fun t ht ↦ ⟨mem_univ _,hInto ht⟩)
  have hZread (t : ℝ) (ht : t ∈ Width) :
      Zc t = (fderiv ℝ Kc (f t)).comp (ContinuousLinearMap.inr ℝ
        (Feature × (Point →L[ℝ] Feature)) Fibre) := by
    have hd := ((hW.differentiableOn (by simp) _ (hInto ht)).differentiableAt
      (hV.mem_nhds (hInto ht))).hasFDerivAt
    have hx : HasFDerivAt (fun x : Fibre ↦ (β t,x)) (ContinuousLinearMap.inr ℝ
        (Feature × (Point →L[ℝ] Feature)) Fibre) 0 :=
      (hasFDerivAt_const (β t) 0).prodMk (hasFDerivAt_id 0)
    exact (hd.comp 0 hx).fderiv
  have hZC : ContDiffOn ℝ ∞ Zc Width :=
    (((hW.fderiv_of_isOpen (m := ∞) hV (by simp)).comp hf hInto).clm_comp
      contDiffOn_const).congr hZread
  have hJdef (t : ℝ) : Jf t = Jc t := rfl
  refine ⟨hJC.congr (fun t _ ↦ hJdef t),?_⟩
  obtain ⟨BJ,hBJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJC.continuousOn
  obtain ⟨BZ,hBZ⟩ := isCompact_Icc.exists_bound_of_continuousOn hZC.continuousOn
  have hWidth : MapsTo (Prod.snd : Point → ℝ) openStrip Width := fun _ h ↦ Ioo_subset_Icc_self h
  obtain ⟨M,hM⟩ := exists_stripCRJetCoefficient_lp (Jc ∘ Prod.snd) (Zc ∘ Prod.snd)
    (hJC.continuousOn.comp continuous_snd.continuousOn hWidth)
    (hZC.continuousOn.comp continuous_snd.continuousOn hWidth)
    (fun w hw ↦ hBJ w.2 (hWidth hw)) (fun w hw ↦ hBZ w.2 (hWidth hw))
  refine ⟨M,?_⟩
  filter_upwards [hM,openStrip_ae] with w hw hwO j
  have he := closedFrozenFeatureJet_eq_interior χTime hwO
    (((hχ.differentiableOn (by simp)) _ (hWidth hwO)).differentiableAt
      (Icc_mem_nhds hwO.1 hwO.2))
  exact (hw j).trans (by dsimp only [Function.comp_apply,Jc,Zc,Kc]; rw [he])

end JainFirst.Unconditional.CompactIdentityFace
