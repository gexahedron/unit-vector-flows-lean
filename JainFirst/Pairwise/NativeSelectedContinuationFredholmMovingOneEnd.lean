module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingFeatureJet
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingFrameFullChord
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingEndTrace
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmZeroHEndAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmExactPhysicalEndAttachment

/-! One selected moving end, proving the exact completed end attachment
from the original chart, actual zero-Hamiltonian spectral witness and
retained full jets. The physical tangent is the original tapered image
of the exact raw boundary trace, not an independently chosen plane. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => Point × (ℝ × FeatureBase)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance retainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance retainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance retainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance retainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance retainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance continuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop
local notation "Sclosed" => Floer.closedStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {a₀ : HilbertParameters}
  {S : SpatialStripTube (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) (M := (CobordismFixedBoundaryAmbient (D → UnitSphere))) δ planes}
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))) 4}

omit [I₀.Boundaryless] [I₁.Boundaryless] in
theorem exactMovingOneEnd
    (hω : form.IsSymplectic) (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    {input output : C(ChordInterval, Target)} {L₀ L₁ : ChordInterval → Set Target}
    (u : ContinuationStrip (family.data a₀) L₀ L₁ input output)
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u.map))
    (hData : MovingFrameRotationData (planarGaugePullbackCenter W forward u.map) F)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ (planarGaugePullbackCenter W forward u.map) F.matrix)
    (c : C(ChordInterval, ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    (out : Bool) {P : StripData form} (hSide : P = if out = true then Pminus else Pplus)
    (hZero : ∀ t y, P.hamiltonian (t,y) = 0)
    {g₀ g₁ : Set Target} (g : HamiltonianChord P g₀ g₁)
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g.val t)
    {r gap : ℝ} (hr : 0 < r) (hEnd : ContinuationEndJetsAt u out g.val r)
    (lower upper : BraneData I Target)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (hg₀ : g.val chordStart ∈ lower.support) (hg₁ : g.val chordStart ∈ upper.support)
    (hGap : δ < gap) (hSpec : EndSpectralRealization P lower upper (fun _ x ↦ x) g gap)
    (normalize : A → Target) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo incl univ U) (hleft : LeftInverse normalize incl)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, Fibre) Target Fibre ∞) (hx : g.val chordStart ∈ ψ.source)
    (P₀ P₁ : Submodule ℝ Fibre) :
    let v := planarGaugePullbackCenter W forward u.map
    let χ := stripMap (compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature incl v F.matrix))
    let q := continuationPhysicalReadout W T.smoothReadout
    ((cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
      (planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward (side out,chordParameter 0))) = lower) →
    ((cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
      (planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward (side out,chordParameter 1))) = upper) →
    (∀ w, w ∈ P₀ ↔ (cobordismFixedBoundary_embeddingBrane j₀).TangentAt
      (v (side out,chordParameter 0)) (F.frame (side out,chordParameter 0) w)) →
    (∀ w, w ∈ P₁ ↔ (cobordismFixedBoundary_embeddingBrane j₁).TangentAt
      (v (side out,chordParameter 1)) (F.frame (side out,chordParameter 1) w)) →
    (∀ z ∈ Sclosed, C.background z = (χ z, fderivWithin ℝ χ Sclosed z)) →
    (∀ z ∈ Sclosed, ∀ x ∈ ball (0 : Fibre) S.radius, q (χ z,x) = incl (S.tube (z,x))) →
    let χInf := movingContinuationFrozenFeature forward v F out
    let β := closedFrozenFeatureJet χInf
    ContDiffOn ℝ ∞ β Width ∧
      (∃ B ≥ 0, ∀ᶠ s in tail out, ∀ t ∈ Width, ‖C.background (s,t) - β t‖ ≤ B * Real.exp (-r * |s|)) ∧
      Nonempty (NormalizedEndAttachment δ P₀ P₁ (fun t ↦ C.principal (a₀, β t,0))
        (fun t ↦ fderiv ℝ (fun x : Fibre ↦ C.zeroth (a₀, β t,x)) 0)) := by
  dsimp only
  intro hB₀ hB₁ hP₀ hP₁ hbg hRead
  let v := planarGaugePullbackCenter W forward u.map
  let χ := stripMap (compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature incl v F.matrix))
  let q := continuationPhysicalReadout W T.smoothReadout
  let χInf := movingContinuationFrozenFeature forward v F out
  let clock (p : Feature) : Point := p.1
  let x := g.val chordStart
  have hConst (t : ChordInterval) : g.val t = x := by
    have H := hSpec.1 (t : ℝ) t.property
    rwa [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at H
  have hFace' (t : ChordInterval) : u.map (side out,t) = x := (hFace t).trans (hConst t)
  have he : g.val = ContinuousMap.const _ x := ContinuousMap.ext hConst
  have hEnd' : ContinuationEndJetsAt u out (ContinuousMap.const _ x) r := he ▸ hEnd
  have hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g.val (chordParameter z.2)) Sclosed :=
    g.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  obtain ⟨hFInf,hFJ⟩ := movingContinuation_frame_fullChordJet W forward u out g.val hEnd hg hFace F hData
  obtain ⟨hχ,hχInf,hJ⟩ := movingContinuation_fullFeatureJet W forward u out x hEnd' hFace' F c hc hFInf hFJ
  let tArg (t : ℝ) : Point := (0,t)
  have hArg : ContDiffOn ℝ ∞ tArg Width := contDiffOn_const.prodMk contDiffOn_id
  have hArgMaps : MapsTo tArg Width Sclosed := fun _ h ↦ h
  have hχWidth : ContDiffOn ℝ ∞ χInf Width := hχInf.comp hArg hArgMaps
  have hClock (z : Point) (hz : z ∈ Sclosed) : clock (χ z) = (continuationBoundedLength 1 z.1,z.2) := by
    change (c (stripParameter z.1), (chordParameter z.2 : ℝ)) = _
    rw [hc, congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
  let s₀ : ℝ := if out = true then -2 else 2
  have hEndH (t : ℝ) (y : Target) : (family.data a₀).hamiltonian ((s₀,t),y) = 0 := by
    cases out
    · have hP : P = Pplus := hSide
      exact ((family.exact_positive a₀).hamiltonian 2 (by norm_num) t y).trans
        (by rw [← hP]; exact hZero t y)
    · have hP : P = Pminus := hSide
      exact ((family.exact_negative a₀).hamiltonian (-2) (by norm_num) t y).trans
        (by rw [← hP]; exact hZero t y)
  have hEndJ (t : ℝ) (y : Target) : D₀.complexStructure.tangentEndomorphism ((s₀,t),y) =
      P.complexStructure.tangentEndomorphism (t,y) := by
    rw [← family.sameComplexStructure a₀]
    cases out
    · have hP : P = Pplus := hSide
      rw [hP]
      exact (family.exact_positive a₀).complexStructure 2 (by norm_num) t y
    · have hP : P = Pminus := hSide
      rw [hP]
      exact (family.exact_negative a₀).complexStructure (-2) (by norm_num) t y
  have hq : ContDiff ℝ ∞ q := contDiff_continuationPhysicalReadout W T.readout_smooth
  have hGeom := movingFrozenReadoutGeometry W forward u.map F T out x hFace'
  let _ : IsManifold (cobordismFixedBoundary_embeddingBrane j₀).model ∞
      (cobordismFixedBoundary_embeddingBrane j₀).carrier := by
    change IsManifold I₀ ∞ N₀
    infer_instance
  let _ : IsManifold (cobordismFixedBoundary_embeddingBrane j₁).model ∞
      (cobordismFixedBoundary_embeddingBrane j₁).carrier := by
    change IsManifold I₁ ∞ N₁
    infer_instance
  have hTr₀ := movingFrozenFrame_trace_of_exactGaugeImage W forward u.map F out x hFace' 0
    (cobordismFixedBoundary_embeddingBrane j₀) lower j₀.contMDiff P₀ hB₀ hP₀
  have hTr₁ := movingFrozenFrame_trace_of_exactGaugeImage W forward u.map F out x hFace' 1
    (cobordismFixedBoundary_embeddingBrane j₁) upper j₁.contMDiff P₁ hB₁ hP₁
  let Ja := continuationSpatialAmbientStructure incl normalize D₀.complexStructure
  let Ha := selectedContinuationAmbientHamiltonian incl normalize family
  let Jp (t : ℝ) : Fibre →L[ℝ] Fibre :=
    NativeSelectedContinuationSection.principal q clock Ja (a₀, frozenFeatureJet χInf t, 0)
  let Zp (t : ℝ) : Fibre →L[ℝ] Fibre :=
    fderiv ℝ (fun d : Fibre ↦ NativeSelectedContinuationSection.zeroth q clock Ja Ha
      (a₀, frozenFeatureJet χInf t, d)) 0
  have hCert : Nonempty (NormalizedEndAttachment δ P₀ P₁ Jp Zp) :=
    exists_zeroHEndAttachment_of_actualFrozenReadout P hω g lower upper hLag₀ hLag₁ hg₀ hg₁
      hGap hSpec family a₀ incl q hq clock χInf hχWidth s₀ (fun _ _ ↦ rfl)
      (fun t ht ↦ (hGeom t ht).1) (movingFrozenFrame W forward v F out x)
      (fun t ht ↦ (hGeom t ht).2.2.2) hEndH hEndJ normalize hU hN hiU hleft ψ hx P₀ P₁ hTr₀ hTr₁
  obtain ⟨certificate⟩ := hCert
  have hTailEq : (if (!out) = true then (atTop : Filter ℝ) else atBot) = tail out := by
    cases out <;> rfl
  have hFull : FullChordJet χ (fun z : Point ↦ χInf z.2)
      (if (!out) = true then (atTop : Filter ℝ) else atBot)
      (fun s : ℝ ↦ Real.exp (-r * |s|)) := by
    rw [hTailEq]
    exact hJ
  have hInjective (t : ℝ) (ht : t ∈ Width) :
      Injective (vertical q (χInf t,(0 : Fibre))) := (hGeom t ht).2.1
  have hCentre (t : ℝ) (ht : t ∈ Width) : q (χInf t,(0 : Fibre)) ∈ U := by
    rw [show q (χInf t,(0 : Fibre)) = incl x from (hGeom t ht).1]
    exact hiU (mem_univ _)
  have hClockSmooth : ContDiff ℝ ∞ clock := contDiff_fst
  have hResult := C.exactPhysicalEndAttachment (E := Fibre) (M := Target) (X := Feature)
    hω.isNondegenerate (!out) hr incl (incl).contMDiff normalize hU hN hiU hleft
    q hq clock hClockSmooth χ hχ hClock hRead hbg χInf hχInf hFull hInjective hCentre P₀ P₁ certificate
  obtain ⟨hβ,⟨C₀,hC₀,hR⟩,hNormalized⟩ := hResult
  refine ⟨hβ,⟨C₀,hC₀,?_⟩,hNormalized⟩
  rw [← hTailEq]
  exact hR

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.exactMovingOneEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exactMovingOneEnd

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
