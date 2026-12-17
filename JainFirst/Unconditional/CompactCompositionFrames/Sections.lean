module

public import JainFirst.Unconditional.CompactCompositionFrames.Readout
public import JainFirst.Unconditional.CompactCompositionFrames.ClockJets
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! UniformSections for the original compact round trip. The background contains
the bounded longitudinal argument and the actual relative scale. The coefficient
maps are fixed before the choice of neck or centre. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactFrameSectionFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => (((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactComposeDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactComposeDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactComposeJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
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

/-- A fixed compact set of frames, compact boundary images and two jet bounds
give one common tube and one pair of smooth physical coefficients. -/
theorem uniform_compact_sections (R : RoundTrip E)
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    [Nonempty N₀] [Nonempty N₁]
    {δ : ℝ} (hδ : 0 ≤ δ)
    {KF : Set Base} (hKF : IsCompact KF)
    (hKFact : ∀ f ∈ KF, ActualFrameFeature (cobordismFixedBoundary_sphereProductInclusion D) f)
    {Λ' : ℝ} (hΛ : ∀ f ∈ KF, ‖f.2.2‖ ≤ Λ')
    {K₀ K₁ : Set Amb} (hK₀ : IsCompact K₀)
    (hK₀i : K₀ ⊆ range (cobordismFixedBoundary_sphereProductInclusion D ∘ j₀))
    (hK₁ : IsCompact K₁) (hK₁i : K₁ ⊆ range (cobordismFixedBoundary_sphereProductInclusion D ∘ j₁))
    (Bp Bf : ℝ) :
    ∃ A : FixedCoefficients (cobordismFixedBoundary_sphereProductInclusion D) Feature,
      (∀ f, A.frameFeature f = f.2) ∧ (∀ f ∈ A.featureSet, f.2 ∈ KF) ∧
      (∀ f ∈ A.featureSet, A.readout (f, 0) = f.2.2.1 ∧
        (fderiv ℝ A.readout (f, 0)).comp (ContinuousLinearMap.inr ℝ Feature Fibre) = f.2.2.2) ∧
      ∀ (τ : ℝ), 4 ≤ τ → ∀ ℓ : C(Square, ℝ × ℝ),
      stripMap ℓ = clocks τ → (∀ q, ℓ q ∈ Times) →
      ∀ (P : C(Square, D → UnitSphere))
      (_hP : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap P) Floer.closedStrip)
      (_h₀ : ∀ s, P (s, chordStart) ∈ range j₀) (_h₁ : ∀ s, P (s, chordFinish) ∈ range j₁)
      (Fr : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) P),
      (∀ q, cobordismFixedBoundaryFeature (cobordismFixedBoundary_sphereProductInclusion D) P
        Fr.matrix q ∈ KF) →
      (∀ s, cobordismFixedBoundary_sphereProductInclusion D (P (s, chordStart)) ∈ K₀) →
      (∀ s, cobordismFixedBoundary_sphereProductInclusion D (P (s, chordFinish)) ∈ K₁) →
      (∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (cobordismFixedBoundary_sphereProductInclusion D ∘
        stripMap P) Floer.closedStrip z‖ ≤ Bp) →
      (∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap Fr.matrix) Floer.closedStrip z‖ ≤ Bf) →
      ∀ (input output : C(ChordInterval, D → UnitSphere)),
      (∀ t, P (chordStart, t) = output t ∧ P (chordFinish, t) = input t) →
      ∀ a b : ℝ, (∀ z ∈ Floer.openStrip, z.1 ∉ Icc a b →
        continuationNativeResidual (R.datum τ) P z = 0) →
      ∃ W : FramedSectionAt (R.datum τ) δ (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) input output A P,
        W.features = ℓ.prodMk (cobordismFixedBoundaryFeature
          (cobordismFixedBoundary_sphereProductInclusion D) P Fr.matrix) := by
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  -- the uniform compact tube
  obtain ⟨rT, readout, hrT, hro, hroKF, hTube⟩ :=
    exists_uniformCompactNativeTube incl j₀ j₁ hKF hKFact hΛ hK₀ hK₀i hK₁ hK₁i
  obtain ⟨BL, _, hBL⟩ := clocks_bound
  let tC : C(Square, ℝ) := ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  have tSmooth : ContDiffOn ℝ ∞ (stripMap tC) Floer.closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have htB (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (stripMap tC) Floer.closedStrip z‖ ≤ 1 := by
    let L := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hD : HasFDerivWithinAt (stripMap tC) L Floer.closedStrip z :=
      (L.hasFDerivAt.hasFDerivWithinAt).congr
        (fun w hw ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hw))
        (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
    rw [hD.fderivWithin (uniqueDiffOn_closedStrip_sections z hz)]
    exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  let Bχ : ℝ := max BL (max 1 (max Bp Bf))
  -- readout, clock and the ambient retraction
  let q (x : Feature × Fibre) := readout (x.1.2, x.2)
  let clock (x : Feature) : Point := (x.1.1, x.2.1)
  have hq : ContDiff ℝ ∞ q := hro.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hclock : ContDiff ℝ ∞ clock := contDiff_fst.fst.prodMk contDiff_snd.fst
  obtain ⟨Oa, hOa, hiO, _, ρ, hρ, hleft⟩ := incl.exists_contMDiffOn_retraction isOpen_univ
    (subset_univ _)
  -- the fixed compact jet set and the uniform coefficient domain
  let KJ : Set Jet := (Times ×ˢ KF) ×ˢ closedBall (0 : Point →L[ℝ] Feature) Bχ
  have hKJ : IsCompact KJ :=
    ((isCompact_Icc.prod isCompact_Icc).prod hKF).prod (isCompact_closedBall _ _)
  have hCenter : ∀ x ∈ KJ, Injective (vertical q (x.1, 0)) ∧ q (x.1, 0) ∈ Oa := by
    intro x hx
    obtain ⟨⟨-, hf⟩, -⟩ := hx
    have hV : vertical q (x.1, 0) = fiberDerivative readout (x.1.2, 0) := by
      have hQ := hasFDerivAt_fiberDerivative q (hq.differentiable (by simp) (x.1, 0))
      have hT := hasFDerivAt_fiberDerivative readout (hro.differentiable (by simp) (x.1.2, 0))
      simpa only [vertical, fiberDerivative] using hQ.unique hT
    rw [hV, (hroKF _ hf).1]
    refine ⟨?_, ?_⟩
    · obtain ⟨y, -, e, he⟩ := hKFact _ hf
      intro v w hvw
      apply e.injective
      apply incl.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
      rwa [← he, ← he]
    · change readout (x.1.2, 0) ∈ Oa
      rw [(hroKF _ hf).2]
      obtain ⟨y, hy, -⟩ := hKFact _ hf
      rw [← hy]
      exact hiO (mem_range_self y)
  obtain ⟨U, r, hU, hKJU, hr, hrle, hDom⟩ := exists_uniformCoefficientDomain q hq hOa hKJ hCenter hrT
  -- Read both functions as one smooth function of the jet, including the scale.
  let G := parameterPrincipal q clock (parameterAmbientStructure incl ρ (equation R))
  let H := parameterZeroth q clock (parameterAmbientStructure incl ρ (equation R))
    (parameterAmbientHamiltonian incl ρ (equation R))
  have hJ := contDiffOn_parameterAmbientStructure incl ρ (equation R) hOa incl.contMDiff hρ
    (selectedCompactRelativeData_jointSmooth_structure R.forward R.reverse R.bf R.br)
  have hXH := contDiffOn_parameterAmbientHamiltonian incl ρ (equation R)
    (sphereProductForm_isSymplectic D).isNondegenerate incl.contMDiff hρ
    (selectedCompactRelativeData_jointSmooth_hamiltonian R.forward R.reverse R.bf R.br)
  obtain ⟨hG₀,hH₀⟩ := contDiffOn_parameterCoefficients q clock hq hclock hJ hXH
  let param (v : Jet × Fibre) := clockParameter R v.1.1.1.2
  have hp : ContDiff ℝ ∞ param :=
    contDiff_const.prodMk ((contDiff_fst.fst.fst.snd.div_const _).smul contDiff_const)
  have hs : ContDiff ℝ ∞ (fun v ↦ (param v,v)) := hp.prodMk contDiff_id
  have hd : MapsTo (fun v ↦ (param v,v)) (U ×ˢ ball (0 : Fibre) r)
      (univ ×ˢ domain q Oa) := fun _ hv ↦ ⟨mem_univ _,hDom hv⟩
  have hBχ0 : (0 : ℝ) ≤ Bχ := (zero_le_one.trans (le_max_left _ _)).trans (le_max_right _ _)
  have hVert (f : Feature) (hf : f.2 ∈ KF) :
      (fderiv ℝ q (f, 0)).comp (ContinuousLinearMap.inr ℝ Feature Fibre) = f.2.2.2 := by
    have hQ := hasFDerivAt_fiberDerivative q (hq.differentiable (by simp) (f, 0))
    have hT := hasFDerivAt_fiberDerivative readout (hro.differentiable (by simp) (f.2, 0))
    have hV : fiberDerivative q (f, 0) = fiberDerivative readout (f.2, 0) := hQ.unique hT
    rw [← (hroKF _ hf).1, ← hV]
    rfl
  let A : FixedCoefficients (cobordismFixedBoundary_sphereProductInclusion D) Feature :=
    { radius := r
      radius_pos := hr
      domain := U
      domain_open := hU
      principal := fun p ↦ G (param p, p)
      zeroth := fun p ↦ H (param p, p)
      principal_smooth := hG₀.comp hs.contDiffOn hd
      zeroth_smooth := hH₀.comp hs.contDiffOn hd
      readout := q
      readout_smooth := hq
      featureSet := Times ×ˢ KF
      featureSet_compact := (isCompact_Icc.prod isCompact_Icc).prod hKF
      frameFeature := ⟨Prod.snd, continuous_snd⟩
      frameNormBound := Λ'
      featureSet_actual := fun f hf ↦ hKFact f.2 hf.2
      featureSet_frameNorm := fun f hf ↦ hΛ f.2 hf.2
      readout_injective := fun f hf ↦
        (hCenter (f, 0) ⟨hf, mem_closedBall_self hBχ0⟩).1
      jetBound := Bχ
      backgroundSet := KJ
      backgroundSet_eq := rfl
      backgroundSet_compact := hKJ
      backgroundSet_subset := hKJU
      readout_injective_ball := fun f hf v hv ↦ by
        have hm : (((f, 0) : Jet), v) ∈ U ×ˢ ball (0 : Fibre) r :=
          ⟨hKJU ⟨hf, mem_closedBall_self hBχ0⟩, hv⟩
        exact (hDom hm).1 }
  refine ⟨A, fun _ ↦ rfl, fun f hf ↦ hf.2,
    fun f hf ↦ ⟨(hroKF _ hf.2).2, hVert f hf.2⟩,
    fun τ hτ ℓ hℓ hℓmem P hP h₀ h₁ Fr hfeat hb₀ hb₁ hPd hFd input output hends a b hres ↦ ?_⟩
  have ℓSmooth : ContDiffOn ℝ ∞ (stripMap ℓ) Floer.closedStrip := by
    rw [hℓ]
    exact (clocks_smooth τ).contDiffOn
  obtain ⟨T, hTr, hTro⟩ := hTube P Fr.matrix Fr.frame Fr.matrix_eq hfeat hb₀ hb₁
  obtain ⟨S, hCompact, hRad, hMap, -, hEnds, hSides⟩ :=
    exists_nativeContinuationWeightedTube_retainingCompact incl j₀ j₁ P Fr.matrix Fr.frame
      Fr.matrix_eq h₀ h₁ hP Fr.matrix_smooth T r hr (hrle.trans hTr.ge) δ hδ
  -- the compact feature map of the centre and its uniform jet bound
  let pC : C(Square, Amb) := ⟨incl ∘ P, incl.contMDiff.continuous.comp P.continuous⟩
  have pSmooth : ContDiffOn ℝ ∞ (stripMap pC) Floer.closedStrip :=
    (incl.contMDiff.comp_contMDiffOn hP).contDiffOn
  let χc : C(Square, Feature) := ℓ.prodMk (cobordismFixedBoundaryFeature incl P Fr.matrix)
  let χ := stripMap χc
  have hBase : tC.prodMk (pC.prodMk Fr.matrix) = cobordismFixedBoundaryFeature incl P Fr.matrix :=
    rfl
  have hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip :=
    ℓSmooth.prodMk (contDiffOn_cobordismFixedBoundary_physicalFeatures incl P Fr hP)
  have hχB : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ χ Floer.closedStrip z‖ ≤ Bχ := by
    intro z hz
    have h1 := norm_fderivWithin_stripMap_prodMk_le pC Fr.matrix pSmooth Fr.matrix_smooth hz
      (hPd z hz) (hFd z hz)
    have h2 := norm_fderivWithin_stripMap_prodMk_le tC (pC.prodMk Fr.matrix) tSmooth
      (pSmooth.prodMk Fr.matrix_smooth) hz (htB z hz) h1
    rw [hBase] at h2
    have hℓB : ‖fderivWithin ℝ (stripMap ℓ) Floer.closedStrip z‖ ≤ BL := by
      rw [hℓ]
      exact hBL τ z hz
    exact norm_fderivWithin_stripMap_prodMk_le ℓ
      (cobordismFixedBoundaryFeature incl P Fr.matrix) ℓSmooth
      (tSmooth.prodMk (pSmooth.prodMk Fr.matrix_smooth)) hz hℓB h2
  obtain ⟨bg, hbgMem, hbg⟩ := exists_jetBackground_mem χc hχ hχB
  have hbgKJ : ∀ z, bg z ∈ KJ := by
    intro z
    obtain ⟨⟨p, hp⟩, hball⟩ := hbgMem z
    refine ⟨?_, hball⟩
    rw [← hp]
    exact ⟨hℓmem p, hfeat p⟩
  have hBgSmooth : ContDiffOn ℝ ∞ (fun z ↦ bg z) Floer.closedStrip :=
    (hχ.prodMk (hχ.fderivWithin (m := ∞) uniqueDiffOn_closedStrip_sections (by simp))).congr hbg
  have hBgDom : bg ∈ boundedCompositionDomain U :=
    mem_boundedCompositionDomain_of_mem hKJ.isClosed hKJU bg hbgKJ
  -- the native identification of the fixed coefficients
  have hRead (z : Point) (_ : z ∈ Floer.closedStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      q (χ z, x) = incl (S.tube (z, x)) := by
    let p := (stripParameter z.1, chordParameter z.2)
    change readout (cobordismFixedBoundaryFeature incl P Fr.matrix p, x) = _
    rw [← hTro, ← T.exact_readout p x (ball_subset_ball (hRad.trans_le (hrle.trans hTr.ge)) hx),
      ← hCompact, S.compactTube_pullback]
  have hClock (z : Point) (hz : z ∈ Floer.closedStrip) :
      clock (χ z) = (coefficientLength τ z.1, z.2) :=
    by
      have h₁ := congrArg Prod.fst (congrFun hℓ z)
      have h₂ := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
      exact Prod.ext h₁ h₂
  have hCoeffs (z : Point) (hz : z ∈ Floer.openStrip) (x : Fibre)
      (hx : x ∈ ball (0 : Fibre) S.radius) :
      G (param (bg z,x), bg z, x) = S.continuationPrincipalInFrame (R.datum τ) z x ∧
      H (param (bg z,x), bg z, x) = S.continuationZerothResidualInFrame (R.datum τ) z x := by
    have hcZ := Ioo_subset_Icc_self hz
    have hI : Injective (vertical q (χ z, x)) := by
      have hzU : bg z ∈ U := hKJU (hbgKJ z)
      have hx' : x ∈ ball (0 : Fibre) r := by rwa [hRad] at hx
      have hp : (bg z, x) ∈ domain q Oa := hDom (Set.mem_prod.2 ⟨hzU, hx'⟩)
      have hInjective : Injective (vertical q ((bg z).1, x)) := hp.1
      rw [hbg z hcZ] at hInjective
      exact hInjective
    rw [hbg z hcZ]
    have hpz : param ((χ z, fderivWithin ℝ χ Floer.closedStrip z),x) =
        clockParameter R (relativeScale τ) :=
      congrArg (clockParameter R) (congrArg Prod.snd (congrFun hℓ z))
    rw [hpz]
    exact exact_window_readout q clock S incl ρ hOa incl.contMDiff hρ
      (fun p _ ↦ hiO (mem_range_self p)) hleft (equation R) χ hχ hq (R.datum τ)
      (coefficientLength τ) hClock hRead (clockParameter R (relativeScale τ))
      (fun z y ↦ ⟨(exact_coefficients R hτ z.1 z.2).1 y,(exact_coefficients R hτ z.1 z.2).2 y⟩)
      hz hx hI
  have hGK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) A.radius,
      A.principal (bg z, x) = S.continuationPrincipalInFrame (R.datum τ) z x :=
    fun z hz x hx ↦ (hCoeffs z hz x (by rw [hRad]; exact hx)).1
  have hFK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) A.radius,
      A.zeroth (bg z, x) = S.continuationZerothResidualInFrame (R.datum τ) z x :=
    fun z hz x hx ↦ (hCoeffs z hz x (by rw [hRad]; exact hx)).2
  -- the brane tangents on smooth states
  have hSideTang := cobordismFixedBoundary_originalWeightedTube_sideTangents Fr T h₀ h₁ hδ S
    hCompact (le_min le_rfl (hRad.trans_le (hrle.trans hTr.ge)))
  have hBall (x) (hx : x ∈ S.core) : S.fullBoundedValue x ∈ ball 0 S.radius := by
    have hx' := S.core_subset_region hx
    rwa [S.region_eq_fullBoundedValue_preimage] at hx'
  -- the offset
  have hcontZ : ContinuousOn (fun y ↦ A.zeroth (y, 0)) KJ :=
    A.zeroth_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun y hy ↦ ⟨hKJU hy, mem_ball_self A.radius_pos⟩)
  have hres' : ∀ z ∈ Floer.openStrip, z.1 ∉ Icc a b →
      continuationNativeResidual (R.datum τ) (S.map 0) z = 0 := by
    rw [hMap]
    exact hres
  have hvanish := offset_vanish_of_window S (R.datum τ) bg A.zeroth
    (fun z hz x hx ↦ hFK z hz x (by rw [hRad] at hx; exact hx)) a b hres'
  obtain ⟨offset, hOff⟩ := exists_offset_of_window δ bg hKJ hbgKJ A.zeroth hcontZ a b hvanish
  have hχMem (p : Square) : χc p ∈ A.featureSet := ⟨hℓmem p, hfeat p⟩
  -- forward boundary exactness at fibre points of the trace planes, at the fixed radius
  have hCh₀ : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have hCh₁ : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  have hLowFib : ∀ (s : ℝ) (v : Fibre), v ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ P Fr.frame h₀ h₁
      false s → v ∈ ball (0 : Fibre) A.radius → S.tube ((s, 0), v) ∈ range j₀ := by
    intro s v hp hv
    rw [← S.compactTube_pullback, hCompact]
    change T.tube ((stripParameter s, chordParameter (0 : ℝ)), v) ∈ range j₀
    rw [hCh₀]
    exact compactTube_lower_fibre Fr T h₀ h₁ s v hp (ball_subset_ball (hrle.trans hTr.ge) hv)
  have hUpFib : ∀ (s : ℝ) (v : Fibre), v ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ P Fr.frame h₀ h₁
      true s → v ∈ ball (0 : Fibre) A.radius → S.tube ((s, 1), v) ∈ range j₁ := by
    intro s v hp hv
    rw [← S.compactTube_pullback, hCompact]
    change T.tube ((stripParameter s, chordParameter (1 : ℝ)), v) ∈ range j₁
    rw [hCh₁]
    exact compactTube_upper_fibre Fr T h₀ h₁ s v hp (ball_subset_ball (hrle.trans hTr.ge) hv)
  exact ⟨framedSectionAt_of_restored hδ (R.datum τ) A S hRad hMap (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun x t ↦ ⟨(hEnds x t).1.trans (hends t).1, (hEnds x t).2.trans (hends t).2⟩) hSides
    (fun x hx s v ↦ hSideTang.1 x hx (hBall x hx) s v)
    (fun x hx s v ↦ hSideTang.2 x hx (hBall x hx) s v)
    χc hχMem hχ (fun z hz x hx ↦ hRead z hz x (by rw [hRad]; exact hx))
    bg hbgKJ hbg hBgSmooth hGK hFK offset hOff hLowFib hUpFib, rfl⟩

end JainFirst.Unconditional.CompactCompositionFrames
