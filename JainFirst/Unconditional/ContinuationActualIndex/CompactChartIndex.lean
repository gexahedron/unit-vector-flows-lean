module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactTraceLagrangian
public import JainFirst.Unconditional.ContinuationActualIndex.CompactChartPrincipal
public import JainFirst.Unconditional.ContinuationActualIndex.CompactCompletedIndex
public import JainFirst.Unconditional.ContinuationActualIndex.CompactBasedFlow
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTracePair
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTraceEndpointReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCommonDecayRate

/-! The index reduction on the original weighted compact chart. Its two end
readbacks retain the full Hamiltonian chord paths. The actual projection
and decay argument follows NativeSelectedContinuationFredholmCompactActual. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open Floer.V4.StripProductTransport Native.StripAnalysis


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {D : Type} [Fintype D]

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => D → R²
local notation "A" => D → Vec3
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "CompactFeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => ℝ × CompactFeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance compactActualIndexCompactOneEndBaseNormedGroup : NormedAddCommGroup CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance compactActualIndexCompactOneEndBaseNormedSpace : NormedSpace ℝ CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance compactActualIndexCompactOneEndFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance compactActualIndexCompactOneEndJetDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance compactActualIndexCompactOneEndJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance compactActualIndexContinuationEndFeatureJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod

local instance compactActualIndexContinuationEndFeatureJetProper : ProperSpace Jet :=
  FiniteDimensional.proper ℝ Jet
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" p => ite (p = true) chordFinish chordStart
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "Sclosed" => Floer.closedStrip
local instance compactActualIndexFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {D₀ : ContinuationData (sphereProductForm D)} {Pminus Pplus : StripData (sphereProductForm D)}
  {O K : Set (D → UnitSphere)}

open Native.Slice.Block

theorem actualCompactRetainedChart_normalizedIndex
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hLag₀ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (input : HamiltonianChord Pplus (range j₀) (range j₁))
    (output : HamiltonianChord Pminus (range j₀) (range j₁))
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ)
    {planes : Bool → ℝ → Submodule ℝ Fibre} (S : SpatialStripTube I (M := Target) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4}
    (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (Ft : StripProductTransport u.map)
    (hCert : ∀ k, SphereStripCertifiedTails (stripSphereCoordinate u.map k) (Ft.coords k).matrix)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u.map
      (continuationRetainedCertFrameSphereProduct u.map Ft).matrix)
    (l : C(ChordInterval,ℝ)) (hl : ∀ s, l (stripParameter s) = continuationBoundedLength 1 s)
    (hMap : S.map 0 = u.map)
    (hFrame : ∀ z v (h0 : (0 : Fibre) ∈ ball 0 S.radius),
      ((S.tube_frame z 0 h0).symm v : Fibre) =
        (Ft.tangentFromModel (stripParameter z.1,chordParameter z.2) v : Fibre)) :
    let F := continuationRetainedCertFrameSphereProduct u.map Ft
    let ell : C(Square, ℝ) := ⟨l ∘ Prod.fst,l.continuous.comp continuous_fst⟩
    let χ := stripMap (ell.prodMk (cobordismFixedBoundaryFeature incl u.map F.matrix))
    planes = cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper →
    (∀ z ∈ Sclosed, C.background z = (χ z, fderivWithin ℝ χ Sclosed z)) →
    (∀ z ∈ Sclosed, ∀ x ∈ ball (0 : Fibre) S.radius, T.smoothReadout ((χ z).2,x) = incl (S.tube (z,x))) →
    ∃ (g : Bool → ℝ → Fibre ≃L[ℝ] Fibre) (Q : Bool → Bool → Submodule ℝ Fibre) (r : ℝ),
      0 < r ∧
      (∀ d, g d 0 = ContinuousLinearEquiv.refl ℝ Fibre) ∧
      (∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).toContinuousLinearMap) Width) ∧
      (∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).symm.toContinuousLinearMap) Width) ∧
      (∀ d t, t ∈ Width → ∀ v w, modelSymplecticForm u.map (g d t v) (g d t w) =
        modelSymplecticForm u.map v w) ∧
      (∀ t ∈ Width, ∀ v : Fibre,
        (Ft.tangentFromModel (chordStart,chordParameter t) (g false t v) : Fibre) =
          mfderiv I I (chordFlow Pminus 0 t) (output.val chordStart)
            (show Fibre from Ft.tangentFromModel (chordStart,chordStart) v)) ∧
      (∀ t ∈ Width, ∀ v : Fibre,
        (Ft.tangentFromModel (chordFinish,chordParameter t) (g true t v) : Fibre) =
          mfderiv I I (chordFlow Pplus 0 t) (input.val chordStart)
            (show Fibre from Ft.tangentFromModel (chordFinish,chordStart) v)) ∧
      (∀ d w, w ∈ Q d false ↔ (cobordismFixedBoundary_embeddingBrane j₀).TangentAt
        (u.map (face d,chordStart)) (Ft.tangentFromModel (face d,chordStart) w)) ∧
      (∀ d w, w ∈ Q d true ↔ (cobordismFixedBoundary_embeddingBrane j₁).TangentAt
        (u.map (face d,chordFinish)) (Ft.tangentFromModel (face d,chordFinish) w)) ∧
      let P' := traces g planes
      let Q' := ends g Q
      let L' := stripConstantPrincipal (modelStructure (u := u.map)) 0 P' 4
      L.IsFredholm ∧ L'.IsFredholm ∧
        L.index = L'.index ∧
        (∀ b s, (modelSymplecticForm u.map).IsLagrangian (P' b s)) ∧ (∀ d b, (modelSymplecticForm u.map).IsLagrangian (Q' d b)) ∧
        (∀ d, Disjoint (Q' d false) (Q' d true)) ∧
        ∃ (Y : Bool → ℝ → Endo) (YEnd : Bool → Bool → Endo),
          (∀ b s, (Y b s).range = P' b s) ∧ (∀ d b, (YEnd d b).range = Q' d b) ∧
          (∀ b s x, Y b s (Y b s x) = Y b s x) ∧
          (∀ d b x, YEnd d b (YEnd d b x) = YEnd d b x) ∧
          (∀ b, ContDiff ℝ ∞ (Y b)) ∧
          ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
            ‖Y b s - YEnd d b‖ + ‖deriv (Y b) s‖ ≤ C * Real.exp (-r * |s|) := by
  dsimp only
  intro hPlanes hbg hRead
  let hω := sphereProductForm_isSymplectic D
  obtain ⟨r,hr,_,hPlus,hMinus⟩ := continuationCommonDecayRate_of_fullEndJets hEnd
  let F := continuationRetainedCertFrameSphereProduct u.map Ft
  let β (p : Bool) := closedFrozenFeatureJet (compactContinuationFrozenFeature incl u.map F.matrix (!p))
  let ell : C(Square, ℝ) := ⟨l ∘ Prod.fst,l.continuous.comp continuous_fst⟩
  let χ := stripMap (ell.prodMk (cobordismFixedBoundaryFeature incl u.map F.matrix))
  let lower := cobordismFixedBoundary_embeddingBrane j₀
  let upper := cobordismFixedBoundary_embeddingBrane j₁
  have hStart : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one chordStart.property
  have hFinish : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one chordFinish.property
  have hLag (b : Bool) (s : ℝ) : (modelSymplecticForm u.map).IsLagrangian (planes b s) := by
    rw [hPlanes]
    cases b
    · exact trace_lagrangian u.map Ft j₀ hLag₀ (stripParameter s,chordStart) _
        (u.atLower (stripParameter s)).choose_spec
    · exact trace_lagrangian u.map Ft j₁ hLag₁ (stripParameter s,chordFinish) _
        (u.atUpper (stripParameter s)).choose_spec
  have hAmbient (p : Bool) :
      ContDiffOn ℝ ∞ (fun z : Point ↦ incl (u.map (face p,chordParameter z.2))) Sclosed ∧
      FullChordJet (incl ∘ stripMap u.map) (fun z : Point ↦ incl (u.map (face p,chordParameter z.2))) (tail p)
        (fun s ↦ Real.exp (-r * |s|)) := by
    cases p
    · let g (z : Point) := output.val (chordParameter z.2)
      have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ g Sclosed :=
        output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      have hs : ContDiffOn ℝ ∞ (incl ∘ g) Sclosed := ((incl).contMDiff.comp_contMDiffOn hg).contDiffOn
      have he : (fun z : Point ↦ incl (u.map (face false,chordParameter z.2))) = incl ∘ g :=
        funext fun z ↦ congrArg incl (u.atOutput (chordParameter z.2))
      rw [he]
      exact ⟨hs,fullChordJet_of_endJets u true output.val hMinus incl (incl).contMDiff hs⟩
    · let g (z : Point) := input.val (chordParameter z.2)
      have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ g Sclosed :=
        input.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      have hs : ContDiffOn ℝ ∞ (incl ∘ g) Sclosed := ((incl).contMDiff.comp_contMDiffOn hg).contDiffOn
      have he : (fun z : Point ↦ incl (u.map (face true,chordParameter z.2))) = incl ∘ g :=
        funext fun z ↦ congrArg incl (u.atInput (chordParameter z.2))
      rw [he]
      exact ⟨hs,fullChordJet_of_endJets u false input.val hPlus incl (incl).contMDiff hs⟩
  have hMatrices (p : Bool) :
      ContDiffOn ℝ ∞ (fun z : Point ↦ F.matrix (face p,chordParameter z.2)) Sclosed ∧
      FullChordJet (stripMap F.matrix) (fun z : Point ↦ F.matrix (face p,chordParameter z.2)) (tail p)
        (fun s ↦ Real.exp (-r * |s|)) := by
    cases p
    · have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ output.val (chordParameter z.2)) Sclosed :=
        output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      exact (compactRetainedFrameJet_of_nativeEnd u true output.val hMinus hg u.atOutput Ft hCert)
    · have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ input.val (chordParameter z.2)) Sclosed :=
        input.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      exact (compactRetainedFrameJet_of_nativeEnd u false input.val hPlus hg u.atInput Ft hCert)
  obtain ⟨P,Q,hP,hPrange,hPi,hQrange,hQi,hRate⟩ :=
    exists_continuationActualTracePair incl j₀ j₁ u.map F u.atLower u.atUpper u.smooth
      (fun p ↦ (hAmbient p).1) (fun p ↦ (hMatrices p).1) (fun p ↦ (hAmbient p).2) (fun p ↦ (hMatrices p).2)
  have hPexact (b : Bool) (s : ℝ) : (P b s).range = planes b s := (hPrange b s).trans
    (congrArg (fun q : Bool → ℝ → Submodule ℝ Fibre ↦ q b s) hPlanes.symm)
  have hT₀ (p : Bool) (w : Fibre) : w ∈ (Q p false).range ↔
      lower.TangentAt (u.map (face p,chordStart)) (F.frame (face p,chordStart) w) :=
    terminalRange_iff_originalEmbeddedTangent j₀ _ _ (u.atLower (face p)).choose_spec _ _ (hQrange p false) w
  have hT₁ (p : Bool) (w : Fibre) : w ∈ (Q p true).range ↔
      upper.TangentAt (u.map (face p,chordFinish)) (F.frame (face p,chordFinish) w) :=
    terminalRange_iff_originalEmbeddedTangent j₁ _ _ (u.atUpper (face p)).choose_spec _ _ (hQrange p true) w
  have hQLag (d b : Bool) : (modelSymplecticForm u.map).IsLagrangian (Q d b).range := by
    rw [hQrange]
    cases b
    · exact trace_lagrangian u.map Ft j₀ hLag₀ (face d,chordStart) _ (u.atLower (face d)).choose_spec
    · exact trace_lagrangian u.map Ft j₁ hLag₁ (face d,chordFinish) _ (u.atUpper (face d)).choose_spec
  let _ : Nonempty Target := ⟨u.map (chordStart,chordStart)⟩
  obtain ⟨U,hU,hiU,_,norm,hN,hleft⟩ := (incl).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let ψMinus := extChartPartialDiffeomorph I ∞ (output.val chordStart)
  let ψPlus := extChartPartialDiffeomorph I ∞ (input.val chordStart)
  have hψMinus : output.val chordStart ∈ ψMinus.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ _).2 BoundarylessManifold.isInteriorPoint
  have hψPlus : input.val chordStart ∈ ψPlus.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ _).2 BoundarylessManifold.isInteriorPoint
  have hQneg₀ (w : Fibre) : w ∈ (Q false false).range ↔ lower.TangentAt (output.val (chordParameter 0))
      (F.frame (chordStart,chordParameter 0) w) := by
    rw [hStart]
    exact (hT₀ false w).trans
      (congrArg (fun y : Target ↦ lower.TangentAt y (show Fibre from F.frame (chordStart,chordStart) w))
        (u.atOutput chordStart)).to_iff
  have hQneg₁ (w : Fibre) : w ∈ (Q false true).range ↔ upper.TangentAt (output.val (chordParameter 1))
      (F.frame (chordStart,chordParameter 1) w) := by
    rw [hFinish]
    exact (hT₁ false w).trans
      (congrArg (fun y : Target ↦ upper.TangentAt y (show Fibre from F.frame (chordStart,chordFinish) w))
        (u.atOutput chordFinish)).to_iff
  have hQpos₀ (w : Fibre) : w ∈ (Q true false).range ↔ lower.TangentAt (input.val (chordParameter 0))
      (F.frame (chordFinish,chordParameter 0) w) := by
    rw [hStart]
    exact (hT₀ true w).trans
      (congrArg (fun y : Target ↦ lower.TangentAt y (show Fibre from F.frame (chordFinish,chordStart) w))
        (u.atInput chordStart)).to_iff
  have hQpos₁ (w : Fibre) : w ∈ (Q true true).range ↔ upper.TangentAt (input.val (chordParameter 1))
      (F.frame (chordFinish,chordParameter 1) w) := by
    rw [hFinish]
    exact (hT₁ true w).trans
      (congrArg (fun y : Target ↦ upper.TangentAt y (show Fibre from F.frame (chordFinish,chordFinish) w))
        (u.atInput chordFinish)).to_iff
  obtain ⟨hβm,hTm,Bm,hBm⟩ :=
    exactCompactOneEnd_withFlowFrame hω C j₀ j₁ u Ft hCert T l hl true rfl output u.atOutput hr hMinus
    lower upper hLag₀ hLag₁ (by rw [hStart]; change output.val chordStart ∈ range j₀; exact output.property.1)
    (by rw [hFinish]; change output.val chordFinish ∈ range j₁; exact output.property.2.1) hWeightMinus.2 hSpecMinus norm hU hN
    (fun _ _ ↦ hiU (mem_range_self _)) hleft ψMinus hψMinus _ _ hQneg₀ hQneg₁ hbg hRead
  obtain ⟨hβp,hTp,Bp,hBp⟩ :=
    exactCompactOneEnd_withFlowFrame hω C j₀ j₁ u Ft hCert T l hl false rfl input u.atInput hr hPlus
    lower upper hLag₀ hLag₁ (by rw [hStart]; change input.val chordStart ∈ range j₀; exact input.property.1)
    (by rw [hFinish]; change input.val chordFinish ∈ range j₁; exact input.property.2.1) hWeightPlus.2 hSpecPlus norm hU hN
    (fun _ _ ↦ hiU (mem_range_self _)) hleft ψPlus hψPlus _ _ hQpos₀ hQpos₁ hbg hRead
  have hgMinus : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ output.val (chordParameter z.2)) Sclosed :=
    output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  have hχ : ContDiffOn ℝ ∞ χ Sclosed :=
    (compactRetainedEndFeatureData_of_frameJet u F l hl true output.val hMinus hgMinus
      u.atOutput (hMatrices false).1 (hMatrices false).2).actual_smooth
  obtain ⟨J,hComp,hJ⟩ := exists_matchingCompactChartPrincipal family a₀ j₀ j₁ u.map S C
    Ft T l hl hMap hFrame norm hU hN (fun _ _ ↦ hiU (mem_range_self _)) hleft hχ
  have hBs (p : Bool) : ContDiffOn ℝ ∞ (β p) Width := by
    cases p
    · exact hβm
    exact hβp
  have hTs (p : Bool) : ∃ B ≥ 0, ∀ᶠ s in tail p, ∀ t ∈ Width,
      ‖C.background (s,t) - β p t‖ ≤ B * Real.exp (-r * |s|) := by
    cases p
    · exact hTm
    exact hTp
  let B : ∀ p : Bool, NormalizedEndAttachment δ (Q p false).range (Q p true).range
      (fun t ↦ C.principal (a₀, β p t,0))
      (fun t ↦ fderiv ℝ (fun x : Fibre ↦ C.zeroth (a₀, β p t,x)) 0) := by
    intro p
    cases p
    · exact Bm
    exact Bp
  let g (d : Bool) := based (B d)
  have hσ (d : Bool) (t : ℝ) (ht : t ∈ Width) (v w : Fibre) :
      modelSymplecticForm u.map (g d t v) (g d t w) = modelSymplecticForm u.map v w := by
    cases d
    · exact flow_preserves u.map Ft output chordStart Bm _ u.atOutput hBm t ht v w
    exact flow_preserves u.map Ft input chordFinish Bp _ u.atInput hBp t ht v w
  have h := C.completed_index_of_full_attachments hWeightPlus.1.le hr (modelSymplecticForm u.map) J hComp
    (CompactEndGauge.round u.map) (round_compatible u.map) hJ hLag β hBs hTs P Q hP hPexact hPi hQi hRate B hQLag hσ
  rw [round_matrix] at h
  exact ⟨g,fun d b ↦ (Q d b).range,r,hr,fun d ↦ based_zero (B d),
    fun d ↦ based_smooth (B d),fun d ↦ based_inv_smooth (B d),hσ,
    based_actual_flow u.map Ft output chordStart Bm _ hBm,
    based_actual_flow u.map Ft input chordFinish Bp _ hBp,hT₀,hT₁,h⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
