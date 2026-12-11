module

public import JainFirst.Unconditional.RelativeContinuationFredholm.RawEnds
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingReference
public import JainFirst.Unconditional.RelativeContinuationFredholm.JointFreeze
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingEndGeometry
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenFeatureJetSmooth
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmEndSymbolTransfer

/-! Normalize one literal round-trip end from the original spectral
certificate. The source cap is ±(|T₀|+3), the retained sphere frame and full
time jet are unchanged, and the zero-Hamiltonian normalization cancels the
actual coordinate potential. The auxiliary selected-family symbol is
identified with the exact frozen joint coefficient before it is used. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
open JainFirst.Pairwise.NativeRelativeContinuationSection
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 240000

variable {Index : Type} [Fintype Index]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R² × R²)) × (Index → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Feature" => ReferenceFeature Index
local notation "Jet" => ReferenceJet Index
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion Index
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sclosed" => Floer.closedStrip

local instance referenceEndFeatureNormedSpace : NormedSpace ℝ Feature := by
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance
local instance referenceEndDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
-- Expose the same canonical scalar structures where finite-dimensional
-- instances request Module directly, before inspecting NormedSpace.
local instance referenceEndDerivativeModule : Module ℝ (Point →L[ℝ] Feature) :=
  (referenceEndDerivativeNormedSpace (Index := Index)).toModule
local instance referenceEndJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance referenceEndJetModule : Module ℝ Jet :=
  (referenceEndJetNormedSpace (Index := Index)).toModule
local instance referenceEndJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
-- Keep the original endpoint premises explicitly, in their original order.
-- The four unused proof instances remain assumptions of the public theorem.

/-- One complete actual end certificate of the frozen state operator.
The coefficient hypotheses identify explicit finite formulas of the same
retained packet; no Fredholmness or inverse for this operator is assumed. -/
theorem exactRelativeMovingOneEnd
    {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
    [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [_hBoundaryless₀ : I₀.Boundaryless]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [_hBoundaryless₁ : I₁.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [_hManifold₀ : IsManifold I₀ ∞ N₀]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [_hManifold₁ : IsManifold I₁ ∞ N₁]
    {form : SmoothTwoForm I Target} (hω : form.IsSymplectic)
    {A : StripData form} {O K : Set Target}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (p₀ : Parameter)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    {input output : C(ChordInterval, Target)} {L₀ L₁ : ChordInterval → Set Target}
    (u : ContinuationStrip (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2)
      L₀ L₁ input output)
    (Fr : CobordismFixedBoundaryAmbientFrame incl
      (sectionGaugePhysicalMap W forward p₀.1 0 u.map))
    (hRotation : MovingFrameRotationData
      (sectionGaugePhysicalMap W forward p₀.1 0 u.map) Fr)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁
      (sectionGaugePhysicalMap W forward p₀.1 0 u.map) Fr.matrix)
    (c : C(ChordInterval, ℝ))
    (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (|p₀.1| + 2) s)
    (out : Bool) (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (g : HamiltonianChord A (range j₀) (range j₁))
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g.val t)
    {δ r gap : ℝ} (hr : 0 < r) (hEnd : ContinuationEndJetsAt u out g.val r)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hGap : δ < gap)
    (hSpec : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (fun _ x ↦ x) g gap)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, Fibre) Target Fibre ∞)
    (hx : g.val chordStart ∈ ψ.source)
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    {S : SpatialStripTube I (M := Target) δ planes}
    (C : SpatialCoefficients (Z := Jet) S)
    (P₀ P₁ : Submodule ℝ Fibre) :
    let v := sectionGaugePhysicalMap W forward p₀.1 0 u.map
    let l : C(Square, ℝ) := ⟨c ∘ Prod.fst,c.continuous.comp continuous_fst⟩
    let χ := stripMap (l.prodMk (cobordismFixedBoundaryFeature incl v Fr.matrix))
    let clock : Feature → Point := fun x ↦ (x.1,x.2.1)
    let raw : Feature × Fibre → Ambient := fun p ↦ T.smoothReadout (p.1.2,p.2)
    let q : Feature × Fibre → Ambient := fun p ↦
      relativePhysicalReadout W forward 0 clock raw (p₀.1,p)
    let joint : Parameter × (Feature × Fibre) → Ambient := fun p ↦
      relativePhysicalReadout W forward p₀.1 clock q (p.1.1,p.2)
    let D : Parameter → ContinuationData form := fun p ↦
      translatedData Kplus Kminus bplus bminus p.1 p.2
    (C.principal = fun b ↦ Coefficients.jointPrincipal joint clock
      (Coefficients.parameterAmbientStructure incl fullAmbientNormalize D) (p₀,b)) →
    (C.zeroth = fun b ↦ Coefficients.jointZeroth joint clock
      (Coefficients.parameterAmbientStructure incl fullAmbientNormalize D)
      (Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize D) (p₀,b)) →
    (∀ z ∈ Sclosed, C.background z = (χ z,fderivWithin ℝ χ Sclosed z)) →
    (∀ w, w ∈ P₀ ↔ (cobordismFixedBoundary_embeddingBrane j₀).TangentAt
      (v (side out,chordParameter 0)) (Fr.frame (side out,chordParameter 0) w)) →
    (∀ w, w ∈ P₁ ↔ (cobordismFixedBoundary_embeddingBrane j₁).TangentAt
      (v (side out,chordParameter 1)) (Fr.frame (side out,chordParameter 1) w)) →
    let χInf := relativeReferenceFrozenFeature incl v Fr.matrix (|p₀.1| + 2) out
    let β := closedFrozenFeatureJet χInf
    ContDiffOn ℝ ∞ β Width ∧
      (∃ B ≥ 0, ∀ᶠ s in tail out, ∀ t ∈ Width,
        ‖C.background (s,t) - β t‖ ≤ B * Real.exp (-r * |s|)) ∧
      Nonempty (NormalizedEndAttachment δ P₀ P₁
        (fun t ↦ C.principal (β t,0))
        (fun t ↦ fderiv ℝ (fun x : Fibre ↦ C.zeroth (β t,x)) 0)) := by
  dsimp only
  intro hPrincipal hZeroth hbg hP₀ hP₁
  let v := sectionGaugePhysicalMap W forward p₀.1 0 u.map
  let l : C(Square, ℝ) := ⟨c ∘ Prod.fst,c.continuous.comp continuous_fst⟩
  let χ := stripMap (l.prodMk (cobordismFixedBoundaryFeature incl v Fr.matrix))
  let χInf := relativeReferenceFrozenFeature incl v Fr.matrix (|p₀.1| + 2) out
  let β := closedFrozenFeatureJet χInf
  let clock : Feature → Point := fun x ↦ (x.1,x.2.1)
  let raw : Feature × Fibre → Ambient := fun p ↦ T.smoothReadout (p.1.2,p.2)
  let q : Feature × Fibre → Ambient := fun p ↦
    relativePhysicalReadout W forward 0 clock raw (p₀.1,p)
  let joint : Parameter × (Feature × Fibre) → Ambient := fun p ↦
    relativePhysicalReadout W forward p₀.1 clock q (p.1.1,p.2)
  let D : Parameter → ContinuationData form := fun p ↦
    translatedData Kplus Kminus bplus bminus p.1 p.2
  let x₀ := g.val chordStart
  let s₀ : ℝ := if out = true then -((|p₀.1| + 2) + 1) else (|p₀.1| + 2) + 1
  have hConst (t : ChordInterval) : g.val t = x₀ := by
    have H := hSpec.1 (t : ℝ) t.property
    rwa [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at H
  have hFace' (t : ChordInterval) : u.map (side out,t) = x₀ := (hFace t).trans (hConst t)
  have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ g.val (chordParameter z.2)) Sclosed :=
    g.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  obtain ⟨hCentreInf,hCentreJet⟩ := relativeReference_rawCentre_fullChordJet
    W forward u p₀.1 out g.val hEnd hg hFace
  obtain ⟨hFrameInf,hFrameJet⟩ := relativeReference_frame_fullChordJet
    W forward u p₀.1 out g.val hEnd hg hFace Fr hRotation
  obtain ⟨hχ,hχInf,hJet⟩ := relativeReference_fullFeatureJet v incl Fr
    (referencePullback_smooth W forward p₀.1 u.map u.smooth)
    (|p₀.1| + 2) (by positivity) out hCentreInf hCentreJet c hc hFrameInf hFrameJet
  have hχWidth : ContDiffOn ℝ ∞ χInf Width :=
    hχInf.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun t ht ↦ (show (0,t) ∈ Sclosed from ht))
  have hβ : ContDiffOn ℝ ∞ β Width := closedFrozenFeatureJet_contDiffOn χInf hχInf
  obtain ⟨B,hB,hTail⟩ := hJet.background_closed_eventually_norm_le
    (hχInf.differentiableOn (by simp)) (fun z ↦ C.background z) hbg
  refine ⟨hβ,⟨B,hB.le,hTail⟩,?_⟩
  have hRaw : ContDiff ℝ ∞ raw := T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hc' : ContDiff ℝ ∞ clock := contDiff_fst.prodMk contDiff_snd.fst
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_relativePhysicalReadout W forward 0 hc' hRaw).comp
      (contDiff_const.prodMk contDiff_id)
  have hjoint : ContDiff ℝ ∞ joint :=
    (contDiff_relativePhysicalReadout W forward p₀.1 hc' hq).comp
      (contDiff_fst.fst.prodMk contDiff_snd)
  have hGeom := relativeReference_frozenReadoutGeometry W forward p₀.1 u.map Fr T out x₀ hFace'
  have hClock (t : ℝ) (ht : t ∈ Width) : clock (χInf t) = (s₀,t) := (hGeom t ht).1
  have hVFace (t : ℝ) : v (side out,chordParameter t) = x₀ := by
    have H := sectionGaugePhysicalMap_chords W forward p₀.1 0 u.map (chordParameter t)
    cases out
    · exact H.2.trans (hFace' (chordParameter t))
    · exact H.1.trans (hFace' (chordParameter t))
  let e (t : ℝ) : Fibre ≃L[ℝ] TangentSpace I x₀ :=
    (Fr.frame (side out,chordParameter t) : Fibre ≃L[ℝ] Fibre)
  have hTr₀ (w : Fibre) : w ∈ P₀ ↔
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt x₀ (e 0 w) :=
    (hP₀ w).trans ((congrArg (fun y : Target ↦
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt y (e 0 w)) (hVFace 0)).to_iff)
  have hTr₁ (w : Fibre) : w ∈ P₁ ↔
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt x₀ (e 1 w) :=
    (hP₁ w).trans ((congrArg (fun y : Target ↦
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt y (e 1 w)) (hVFace 1)).to_iff)
  have hPlusTail (t : ℝ) (y : Target) :
      (Kplus.data bplus).hamiltonian ((s₀,t),y) = A.hamiltonian (t,y) := by
    cases out
    · exact (Kplus.exact_positive bplus).hamiltonian s₀ (by
        change (1 : ℝ) ≤ (|p₀.1| + 2) + 1
        linarith [abs_nonneg p₀.1]) t y
    · exact (Kplus.exact_negative bplus).hamiltonian s₀ (by
        change -((|p₀.1| + 2) + 1) ≤ (0 : ℝ)
        linarith [abs_nonneg p₀.1]) t y
  have hZeroTail (t : ℝ) (y : Target) :
      (Kplus.data bplus).hamiltonian ((s₀,t),y) = 0 := (hPlusTail t y).trans (hZero t y)
  have hEndJ (t : ℝ) (y : Target) :
      (ContinuationData.ofStripData A).complexStructure.tangentEndomorphism ((s₀,t),y) =
        A.complexStructure.tangentEndomorphism (t,y) :=
    JainFirst.Pairwise.NativeRelativeContinuation.ofStripData_structure A (s₀,t) y
  have hg₁ : x₀ ∈ (cobordismFixedBoundary_embeddingBrane j₁).support := by
    rw [← hConst chordFinish]
    exact g.property.2.1
  obtain ⟨certificate⟩ := exists_zeroHEndAttachment_of_actualFrozenReadout A hω g
    (cobordismFixedBoundary_embeddingBrane j₀) (cobordismFixedBoundary_embeddingBrane j₁)
    hLag₀ hLag₁ g.property.1 hg₁ hGap hSpec Kplus bplus incl q hq clock χInf hχWidth s₀
    hClock (fun t ht ↦ (hGeom t ht).2.1) e
    (fun t ht ↦ (hGeom t ht).2.2.2) hZeroTail hEndJ fullAmbientNormalize
    isOpen_ambientSphereOpen contMDiffOn_fullAmbientNormalize
    (fun y _ ↦ inclusion_mem_ambientSphereOpen y) fullAmbientNormalize_inclusion ψ hx P₀ P₁ hTr₀ hTr₁
  have hTailEq : (if (!out) = true then (atTop : Filter ℝ) else atBot) = tail out := by
    cases out <;> rfl
  have hTail' : ∀ᶠ s in (if (!out) = true then (atTop : Filter ℝ) else atBot),
      ∀ t ∈ Width, ‖C.background (s,t) - β t‖ ≤ B * Real.exp (-r * |s|) := by
    rw [hTailEq]
    exact hTail
  have hJc := (C.exactTimeReference (!out) β hβ
    (JainFirst.Pairwise.cobordismFixedBoundary_exponentialMatrixRate_tendsto hr (!out)) hB.le hTail').1.continuousOn
  have hReference : (fun p : Feature × Fibre ↦ joint (p₀,p)) = q :=
    funext fun p ↦ relativePhysicalReadout_reference W forward p₀.1 clock q p
  have hBeta (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : β t = frozenFeatureJet χInf t :=
    closedFrozenFeatureJet_eq_interior χInf ht
      (((hχWidth.differentiableOn (by simp)) t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2))
  have hHamiltonian (t : ℝ) (ht : t ∈ Width) (y : Target) :
      (D p₀).hamiltonian (clock (χInf t),y) =
        (Kplus.data bplus).hamiltonian (clock (χInf t),y) := by
    rw [hClock t ht]
    exact ((moving_exact_common_tails Kplus Kminus bplus bminus
      (R := |p₀.1| + 2) (T := p₀.1) (by linarith) p₀.2).hamiltonian
        s₀ (relativeReference_cap_mem_sourceTails p₀.1 out) t y).trans (hPlusTail t y).symm
  have hSymbols (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (x : Fibre) :=
    jointCoefficients_atReference_eq_selected D Kplus p₀ bplus incl fullAmbientNormalize
      joint hjoint q clock hReference rfl (frozenFeatureJet χInf t)
      (hHamiltonian t (Ioo_subset_Icc_self ht)) x
  refine ⟨certificate.transferSymbols hJc ?_ ?_⟩
  · intro t ht
    change C.principal (β t, (0 : Fibre)) = _
    rw [hBeta t ht,hPrincipal]
    exact (hSymbols t ht 0).1
  · intro t ht
    change fderiv ℝ (fun x : Fibre ↦ C.zeroth (β t,x)) (0 : Fibre) = _
    rw [hBeta t ht,hZeroth]
    exact congrArg (fun f : Fibre → Fibre ↦ fderiv ℝ f 0)
      (funext fun x ↦ (hSymbols t ht x).2)

end JainFirst.Unconditional.RelativeContinuationFredholm
