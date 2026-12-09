module

public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly
public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingSections
public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingSpliceFormula

/-!
# One original moving frame family with its canonical formula retained

This repeats the original fixed-data moving assembly using the strengthened
identity-flow splice and uniform tube constructors. It returns an admissible
NegativeMovingFrames or PositiveMovingFrames family in the original type,
together with the exact spliced matrix/alignments and the complete nonlinear
base-readout law. Every transport and coefficient is chosen once before the
neck; frames and their formula witnesses are selected together. Existing
selected families are left unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "S₀" => Floer.closedStrip
local notation "mid" => stripTransportMidpoint
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

section Moving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => (Point × (ℝ × CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))
local notation "Jet" => ((Point × (ℝ × CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3)))) × (Point →L[ℝ] (Point × (ℝ × CobordismFixedBoundaryFeatures
    ((ℂ × (R² × R²)) × (D → R²)) ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

local instance movingAssemblyBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingAssemblyBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingAssemblyFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingAssemblyFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingAssemblyJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
/-- The moving jet space is proper (finite-dimensional). -/
local instance movingAssemblyJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- The selected negative moving family retains its original identity-flow
splice formula, including both alignments, at every admitted neck. -/
def NegativeMovingFormula
    {form : SmoothTwoForm IM Target} {K : ContinuationData form}
    {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData IM Target} {δ : ℝ}
    {P : StripData form} {L₀ L₁ : Set Target}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {input : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u) : Prop :=
  ∀ R (hR : T.start ≤ R), NeckRotationFormula T.Tu T.Tw (sphereCoords (x.val chordStart))
    (sphereCoordsC (negativeBreakingPreglue C w u R)) R (-(R / 2))
    (T.field R hR) (T.leftAlign R hR) (T.rightAlign R hR)

/-- The selected positive moving family retains its own original
identity-flow splice formula and both alignments. -/
def PositiveMovingFormula
    {form : SmoothTwoForm IM Target} {K : ContinuationData form}
    {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData IM Target} {δ : ℝ}
    {P : StripData form} {L₀ L₁ : Set Target}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {output : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u) : Prop :=
  ∀ R (hR : T.start ≤ R), NeckRotationFormula T.Tw T.Tu (sphereCoords (x.val chordStart))
    (sphereCoordsC (positiveBreakingPreglue C w u R)) R (R / 2)
    (T.field R hR) (T.leftAlign R hR) (T.rightAlign R hR)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The moving source planes remain the exact geometric planes of the
pulled-back compact tube. Both actual boundary families lie in fixed compact
carriers on the original fixed branes. The physical gauge does not change the
source plane definition. -/
def MovingTraceFamily
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    {N : ℝ} (v : ℝ → C(Square, Target))
    (Fr : ∀ R, N ≤ R → CobordismFixedBoundaryAmbientFrame
      (cobordismFixedBoundary_fullAmbientInclusion D) (v R))
    (planes : ∀ R, N ≤ R → Bool → ℝ → Submodule ℝ Fibre) : Prop :=
  (∀ R (hR : N ≤ R),
    ∃ (h₀ : ∀ s, v R (s, chordStart) ∈ range j₀)
      (h₁ : ∀ s, v R (s, chordFinish) ∈ range j₁),
      planes R hR = cobordismFixedBoundaryTracePlanes j₀ j₁ (v R) (Fr R hR).frame h₀ h₁) ∧
  ∃ K₀ K₁ : Set Amb, IsCompact K₀ ∧
    K₀ ⊆ range (cobordismFixedBoundary_fullAmbientInclusion D ∘ j₀) ∧ IsCompact K₁ ∧
    K₁ ⊆ range (cobordismFixedBoundary_fullAmbientInclusion D ∘ j₁) ∧
    ∀ R (_hR : N ≤ R) q,
      cobordismFixedBoundary_fullAmbientInclusion D (v R (q, chordStart)) ∈ K₀ ∧
      cobordismFixedBoundary_fullAmbientInclusion D (v R (q, chordFinish)) ∈ K₁

/-- The original negative moving family with its canonical full matrix formula
and complete nonlinear readout law retained. -/
theorem exists_negativeMovingFormula
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K₀)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hLower : ∀ t, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀)
      chordStart t).support =
        cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
    (hUpper : ∀ t, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁)
      chordFinish t).support = range j₁)
    {form : SmoothTwoForm IM Target} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set Target}
    (family : Unconditional.ContinuationData.AdmissibleContinuationFamily D₀ Pminus Pplus O K')
    (a₀ : Λ) {P : StripData form} (hH : ∀ t x, P.hamiltonian (t, x) = 0) {L₀ L₁ : Set Target}
    (hcol : NegativeExactCollar (family.data a₀) (fun c ↦ cobordismFixedBoundaryLower
      (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {input : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data a₀) (fun c ↦ cobordismFixedBoundaryLower
      (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁)
      input x.val)
    (u : Strip P x y)
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T : NegativeMovingFrames W forward
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish) δ C w u,
      NegativeMovingFormula W forward T ∧ FullFibreReadoutNatural T.baseReadout ∧
      MovingTraceFamily j₀ j₁ (N := T.start)
        (fun R ↦ planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
        (fun R hR ↦ movingAmbientFrame
          (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
          ((T.field R hR).ofEq (sphereCoordsC_pullback W forward _).symm))
        (fun R hR ↦ (T.frames R hR).planes) := by
  classical
  -- nonempty brane carriers
  have hw₀ : planarGaugePullbackCenter W forward w.map (chordStart, chordStart) ∈ range j₀ := by
    rw [hj₀]
    exact planarGaugePullbackCenter_lower W forward w.map chordStart K₀ (w.atLower chordStart)
  obtain ⟨n₀, -⟩ := hw₀
  obtain ⟨n₁, -⟩ := w.atUpper chordStart
  have _ : Nonempty N₀ := ⟨n₀⟩
  have _ : Nonempty N₁ := ⟨n₁⟩
  -- the data fixed before the neck length
  obtain ⟨Ta, Tb, Cf, hTaC, hTbC, hRF⟩ :=
    exists_negativeMovingRotationFormula C hH w u hcol hBu hBw
  obtain ⟨Bm, hBm⟩ := exists_negative_moving_map_bound C hH w u hcol hBu hBw
  obtain ⟨KP, hKP, hKPev⟩ := exists_negative_compactImage C w u hcol
  obtain ⟨R₀, hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  let Kv := pullbackImage W forward KP
  have hKv : IsCompact Kv := isCompact_pullbackImage W forward hKP
  let Kc : Set ℂ := (fun z : Target ↦ z.1.1) '' Kv
  have hKc : IsCompact Kc := hKv.image (continuous_fst.comp continuous_fst)
  let p := sphereCoords (w.map (mid, mid))
  obtain ⟨Λ', hΛ'⟩ := exists_movingFeatures_norm_bound p hKc
  obtain ⟨Cpb, Bpb, hCpb0, _, hCpb⟩ := exists_pullback_fderiv_bound W forward
    (hKP.image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous)
  obtain ⟨Cas, hCas0, hCas⟩ := exists_movingAmbientFrame_bound p
  let Kb₀ : Set Amb := incl '' (Kv ∩ range j₀)
  let Kb₁ : Set Amb := incl '' (Kv ∩ range j₁)
  have hKb₀ : IsCompact Kb₀ :=
    (hKv.inter_right hclosed₀).image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous
  have hKb₁ : IsCompact Kb₁ :=
    (hKv.inter_right hclosed₁).image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous
  have hKb₀i : Kb₀ ⊆ range (incl ∘ j₀) := by
    rintro _ ⟨z, ⟨-, n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have hKb₁i : Kb₁ ⊆ range (incl ∘ j₁) := by
    rintro _ ⟨z, ⟨-, n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨A, ℓc, hℓc, hfst, hKFA, ⟨readout₀, hro₀, hNatural, hreq, hroc⟩, hA⟩ :=
    exists_uniformMovingSections_natural W forward j₀ j₁ K₀ hj₀ hLower hUpper hω family a₀
    hδ (isCompact_movingFeatures p hKc) (fun f hf ↦ actualFrameFeature_movingFeatures p Kc hf) hΛ'
    hKb₀ hKb₀i hKb₁ hKb₁i (Cpb * (Bpb + Bm)) (Cas * Cf)
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hRF.and (hBm.and hKPev))
  let start := max (max S R₀) 2
  have hs₁ (R : ℝ) (hR : start ≤ R) : S ≤ R :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hs₂ (R : ℝ) (hR : start ≤ R) : R₀ ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hs₃ (R : ℝ) (hR : start ≤ R) : 2 ≤ R := (le_max_right _ _).trans hR
  have hEx (R : ℝ) (hR : start ≤ R) := (hS R (hs₁ R hR)).1
  choose RFf La Lb hRFb hLam hLaf hLbm hLbf hFormula using hEx
  have hmidP (R : ℝ) (hR : start ≤ R) : negativeBreakingPreglue C w u R (mid, mid) = w.map (mid, mid) := by
    refine (hR₀.at_length R (hs₂ R hR)).central_compact (mid, mid) ?_
    change stripParameter (-(R / 2) + 1) ≤ stripTransportMidpoint
    rw [← JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_zero]
    exact stripParameter_strictMono.monotone (by linarith [hs₃ R hR])
  have hmid (R : ℝ) (hR : start ≤ R) :
      sphereCoordsC (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R)) (mid, mid) = p := by
    rw [sphereCoordsC_pullback]
    change sphereCoords (negativeBreakingPreglue C w u R (mid, mid)) = p
    rw [hmidP R hR]
  have hMapB (R : ℝ) (hR : start ≤ R) : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦
      incl (stripMap (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R)) z)) S₀ z‖ ≤
        Cpb * (Bpb + Bm) := by
    intro z hz
    obtain ⟨-, hBmR, hKPR⟩ := hS R (hs₁ R hR)
    refine (hCpb _ (hR₀.at_length R (hs₂ R hR)).smooth
      (fun q ↦ ⟨negativeBreakingPreglue C w u R q, hKPR q, rfl⟩) z hz).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hBmR z hz]) hCpb0
  have hAmbB (R : ℝ) (hR : start ≤ R) : ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap
      (movingAmbientFrame (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
        ((RFf R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix) S₀ z‖ ≤ Cas * Cf := by
    intro z hz
    refine (hCas _ _ (hmid R hR) z hz).trans (mul_le_mul_of_nonneg_left ?_ hCas0)
    rw [RotationField.ofEq_matrixMap]
    exact hRFb R hR z hz
  have hframes (R : ℝ) (hR : start ≤ R) :
      ∃ Wf : FramedSectionAt (family.data a₀) δ (fun c ↦ cobordismFixedBoundaryLower
          (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁)
        (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
        (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish)
        input y.val A (negativeBreakingPreglue C w u R),
        Wf.features = compactContinuationPhysicalFeature forward ℓc (cobordismFixedBoundaryFeature
          incl (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
          (movingAmbientFrame (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
            ((RFf R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix) ∧
        ∃ (hv₀ : ∀ s, planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R)
              (s, chordStart) ∈ range j₀)
          (hv₁ : ∀ s, planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R)
              (s, chordFinish) ∈ range j₁),
          Wf.planes = cobordismFixedBoundaryTracePlanes j₀ j₁
            (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
            (movingAmbientFrame (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
              ((RFf R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).frame hv₀ hv₁ := by
    have hAt := hR₀.at_length R (hs₂ R hR)
    obtain ⟨-, -, hKPR⟩ := hS R (hs₁ R hR)
    let PR := negativeBreakingPreglue C w u R
    let v := planarGaugePullbackCenter W forward PR
    let RF' : RotationField (sphereCoordsC v) :=
      (RFf R hR).ofEq (sphereCoordsC_pullback W forward PR).symm
    let Fr := movingAmbientFrame v RF'
    have hvKv (q : Square) : v q ∈ Kv := pullback_mem_pullbackImage W forward hKPR q
    refine hA PR hAt.smooth (fun c ↦ hAt.atLower c) (fun c ↦ hAt.atUpper c) Fr
      (movingFeature_mem v RF' (hmid R hR) (fun q ↦ ⟨v q, hvKv q, rfl⟩)) (fun s ↦ ?_) (fun s ↦ ?_)
      (hMapB R hR) (hAmbB R hR) input y.val (fun t ↦ ⟨hAt.atOutput t, hAt.atInput t⟩)
      (-(R / 2) - 1) (-(R / 2) + 1) (fun z hz hz' ↦ ?_)
    · refine ⟨v (s, chordStart), ⟨hvKv _, ?_⟩, rfl⟩
      rw [hj₀]
      exact planarGaugePullbackCenter_lower W forward PR s K₀ (hAt.atLower s)
    · refine ⟨v (s, chordFinish), ⟨hvKv _, ?_⟩, rfl⟩
      change planarGaugePullbackCenter W forward PR (s, chordFinish) ∈ range j₁
      rw [planarGaugePullbackCenter_upper]
      exact hAt.atUpper s
    · refine hAt.off_splice z hz ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hz'
      rcases hz' with h | h
      · rw [lt_abs]; right; linarith
      · rw [lt_abs]; left; linarith
  refine ⟨{ start := start
           coefficients := A
           frames := fun R hR ↦ Classical.choose (hframes R hR)
           preglue_at := hR₀.mono (hs₂ start le_rfl)
           Tu := Ta
           Tw := Tb
           field := RFf
           frameBound := Cf
           field_bound := hRFb
           leftAlign := La
           leftAlign_mem := hLam
           field_left := fun R hR i z hz hzl ↦ by
             have h := hLaf R hR i z hz hzl
             rwa [show R / 2 - -(R / 2) = R by ring] at h
           rightAlign := Lb
           rightAlign_mem := hLbm
           field_right := fun R hR i z hz hzr ↦ by
             have h := hLbf R hR i z hz hzr
             rwa [show z.1 + (-(R / 2) - -(R / 2)) = z.1 by ring, Prod.mk.eta] at h
           mapBound := Cpb * (Bpb + Bm)
           map_bound := hMapB
           ambientBound := Cas * Cf
           ambient_bound := hAmbB
           clock := ℓc
           clock_eq := hℓc
           frameFeature_eq := hfst
           baseReadout := readout₀
           baseReadout_smooth := hro₀
           readout_eq := hreq
           baseReadout_centre := fun f hf ↦ hroc f.2.2 (hKFA f hf)
           features_eq := fun R hR ↦ (Classical.choose_spec (hframes R hR)).1
           Tu_certified := hTaC
           Tw_certified := hTbC }, hFormula, hNatural, ?_, ?_⟩
  · exact fun R hR ↦ (Classical.choose_spec (hframes R hR)).2
  · refine ⟨Kb₀, Kb₁, hKb₀, hKb₀i, hKb₁, hKb₁i, ?_⟩
    intro R hR q
    have hAt := hR₀.at_length R (hs₂ R hR)
    have hKPR := (hS R (hs₁ R hR)).2.2
    let PR := negativeBreakingPreglue C w u R
    let v := planarGaugePullbackCenter W forward PR
    have hvKv (p : Square) : v p ∈ Kv := pullback_mem_pullbackImage W forward hKPR p
    constructor
    · refine ⟨v (q, chordStart), ⟨hvKv _, ?_⟩, rfl⟩
      rw [hj₀]
      exact planarGaugePullbackCenter_lower W forward PR q K₀ (hAt.atLower q)
    · refine ⟨v (q, chordFinish), ⟨hvKv _, ?_⟩, rfl⟩
      change planarGaugePullbackCenter W forward PR (q, chordFinish) ∈ range j₁
      rw [planarGaugePullbackCenter_upper]
      exact hAt.atUpper q

/-- The original positive moving family with its canonical full matrix formula
and complete nonlinear readout law retained. -/
theorem exists_positiveMovingFormula
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K₀)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hLower : ∀ t, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀)
      chordStart t).support =
        cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
    (hUpper : ∀ t, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁)
      chordFinish t).support = range j₁)
    {form : SmoothTwoForm IM Target} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set Target}
    (family : Unconditional.ContinuationData.AdmissibleContinuationFamily D₀ Pminus Pplus O K')
    (a₀ : Λ) {P : StripData form} (hH : ∀ t x, P.hamiltonian (t, x) = 0) {L₀ L₁ : Set Target}
    (hcol : PositiveExactCollar (family.data a₀) (fun c ↦ cobordismFixedBoundaryLower
      (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {output : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data a₀) (fun c ↦ cobordismFixedBoundaryLower
      (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁)
      x.val output)
    (u : Strip P y x)
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T : PositiveMovingFrames W forward
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish) δ C w u,
      PositiveMovingFormula W forward T ∧ FullFibreReadoutNatural T.baseReadout ∧
      MovingTraceFamily j₀ j₁ (N := T.start)
        (fun R ↦ planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
        (fun R hR ↦ movingAmbientFrame
          (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
          ((T.field R hR).ofEq (sphereCoordsC_pullback W forward _).symm))
        (fun R hR ↦ (T.frames R hR).planes) := by
  classical
  have hw₀ : planarGaugePullbackCenter W forward w.map (chordStart, chordStart) ∈ range j₀ := by
    rw [hj₀]
    exact planarGaugePullbackCenter_lower W forward w.map chordStart K₀ (w.atLower chordStart)
  obtain ⟨n₀, -⟩ := hw₀
  obtain ⟨n₁, -⟩ := w.atUpper chordStart
  have _ : Nonempty N₀ := ⟨n₀⟩
  have _ : Nonempty N₁ := ⟨n₁⟩
  obtain ⟨Ta, Tb, Cf, hTaC, hTbC, hRF⟩ :=
    exists_positiveMovingRotationFormula C hH w u hcol hBu hBw
  obtain ⟨Bm, hBm⟩ := exists_positive_moving_map_bound C hH w u hcol hBu hBw
  obtain ⟨KP, hKP, hKPev⟩ := exists_positive_compactImage C w u hcol
  obtain ⟨R₀, hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  let Kv := pullbackImage W forward KP
  have hKv : IsCompact Kv := isCompact_pullbackImage W forward hKP
  let Kc : Set ℂ := (fun z : Target ↦ z.1.1) '' Kv
  have hKc : IsCompact Kc := hKv.image (continuous_fst.comp continuous_fst)
  let p := sphereCoords (w.map (mid, mid))
  obtain ⟨Λ', hΛ'⟩ := exists_movingFeatures_norm_bound p hKc
  obtain ⟨Cpb, Bpb, hCpb0, _, hCpb⟩ := exists_pullback_fderiv_bound W forward
    (hKP.image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous)
  obtain ⟨Cas, hCas0, hCas⟩ := exists_movingAmbientFrame_bound p
  let Kb₀ : Set Amb := incl '' (Kv ∩ range j₀)
  let Kb₁ : Set Amb := incl '' (Kv ∩ range j₁)
  have hKb₀ : IsCompact Kb₀ :=
    (hKv.inter_right hclosed₀).image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous
  have hKb₁ : IsCompact Kb₁ :=
    (hKv.inter_right hclosed₁).image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous
  have hKb₀i : Kb₀ ⊆ range (incl ∘ j₀) := by
    rintro _ ⟨z, ⟨-, n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have hKb₁i : Kb₁ ⊆ range (incl ∘ j₁) := by
    rintro _ ⟨z, ⟨-, n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨A, ℓc, hℓc, hfst, hKFA, ⟨readout₀, hro₀, hNatural, hreq, hroc⟩, hA⟩ :=
    exists_uniformMovingSections_natural W forward j₀ j₁ K₀ hj₀ hLower hUpper hω family a₀
    hδ (isCompact_movingFeatures p hKc) (fun f hf ↦ actualFrameFeature_movingFeatures p Kc hf) hΛ'
    hKb₀ hKb₀i hKb₁ hKb₁i (Cpb * (Bpb + Bm)) (Cas * Cf)
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hRF.and (hBm.and hKPev))
  let start := max (max S R₀) 2
  have hs₁ (R : ℝ) (hR : start ≤ R) : S ≤ R :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hs₂ (R : ℝ) (hR : start ≤ R) : R₀ ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hs₃ (R : ℝ) (hR : start ≤ R) : 2 ≤ R := (le_max_right _ _).trans hR
  have hEx (R : ℝ) (hR : start ≤ R) := (hS R (hs₁ R hR)).1
  choose RFf La Lb hRFb hLam hLaf hLbm hLbf hFormula using hEx
  have hmidP (R : ℝ) (hR : start ≤ R) : positiveBreakingPreglue C w u R (mid, mid) = w.map (mid, mid) := by
    refine (hR₀.at_length R (hs₂ R hR)).central_compact (mid, mid) ?_
    change stripTransportMidpoint ≤ stripParameter (R / 2 - 1)
    rw [← JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_zero]
    exact stripParameter_strictMono.monotone (by linarith [hs₃ R hR])
  have hmid (R : ℝ) (hR : start ≤ R) :
      sphereCoordsC (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R)) (mid, mid) = p := by
    rw [sphereCoordsC_pullback]
    change sphereCoords (positiveBreakingPreglue C w u R (mid, mid)) = p
    rw [hmidP R hR]
  have hMapB (R : ℝ) (hR : start ≤ R) : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦
      incl (stripMap (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R)) z)) S₀ z‖ ≤
        Cpb * (Bpb + Bm) := by
    intro z hz
    obtain ⟨-, hBmR, hKPR⟩ := hS R (hs₁ R hR)
    refine (hCpb _ (hR₀.at_length R (hs₂ R hR)).smooth
      (fun q ↦ ⟨positiveBreakingPreglue C w u R q, hKPR q, rfl⟩) z hz).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hBmR z hz]) hCpb0
  have hAmbB (R : ℝ) (hR : start ≤ R) : ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap
      (movingAmbientFrame (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
        ((RFf R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix) S₀ z‖ ≤ Cas * Cf := by
    intro z hz
    refine (hCas _ _ (hmid R hR) z hz).trans (mul_le_mul_of_nonneg_left ?_ hCas0)
    rw [RotationField.ofEq_matrixMap]
    exact hRFb R hR z hz
  have hframes (R : ℝ) (hR : start ≤ R) :
      ∃ Wf : FramedSectionAt (family.data a₀) δ (fun c ↦ cobordismFixedBoundaryLower
          (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁)
        (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
        (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish)
        y.val output A (positiveBreakingPreglue C w u R),
        Wf.features = compactContinuationPhysicalFeature forward ℓc (cobordismFixedBoundaryFeature
          incl (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
          (movingAmbientFrame (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
            ((RFf R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix) ∧
        ∃ (hv₀ : ∀ s, planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R)
              (s, chordStart) ∈ range j₀)
          (hv₁ : ∀ s, planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R)
              (s, chordFinish) ∈ range j₁),
          Wf.planes = cobordismFixedBoundaryTracePlanes j₀ j₁
            (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
            (movingAmbientFrame (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
              ((RFf R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).frame hv₀ hv₁ := by
    have hAt := hR₀.at_length R (hs₂ R hR)
    obtain ⟨-, -, hKPR⟩ := hS R (hs₁ R hR)
    let PR := positiveBreakingPreglue C w u R
    let v := planarGaugePullbackCenter W forward PR
    let RF' : RotationField (sphereCoordsC v) :=
      (RFf R hR).ofEq (sphereCoordsC_pullback W forward PR).symm
    let Fr := movingAmbientFrame v RF'
    have hvKv (q : Square) : v q ∈ Kv := pullback_mem_pullbackImage W forward hKPR q
    refine hA PR hAt.smooth (fun c ↦ hAt.atLower c) (fun c ↦ hAt.atUpper c) Fr
      (movingFeature_mem v RF' (hmid R hR) (fun q ↦ ⟨v q, hvKv q, rfl⟩)) (fun s ↦ ?_) (fun s ↦ ?_)
      (hMapB R hR) (hAmbB R hR) y.val output (fun t ↦ ⟨hAt.atOutput t, hAt.atInput t⟩)
      (R / 2 - 1) (R / 2 + 1) (fun z hz hz' ↦ ?_)
    · refine ⟨v (s, chordStart), ⟨hvKv _, ?_⟩, rfl⟩
      rw [hj₀]
      exact planarGaugePullbackCenter_lower W forward PR s K₀ (hAt.atLower s)
    · refine ⟨v (s, chordFinish), ⟨hvKv _, ?_⟩, rfl⟩
      change planarGaugePullbackCenter W forward PR (s, chordFinish) ∈ range j₁
      rw [planarGaugePullbackCenter_upper]
      exact hAt.atUpper s
    · refine hAt.off_splice z hz ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hz'
      rcases hz' with h | h
      · rw [lt_abs]; right; linarith
      · rw [lt_abs]; left; linarith
  refine ⟨{ start := start
           coefficients := A
           frames := fun R hR ↦ Classical.choose (hframes R hR)
           preglue_at := hR₀.mono (hs₂ start le_rfl)
           Tw := Ta
           Tu := Tb
           field := RFf
           frameBound := Cf
           field_bound := hRFb
           leftAlign := La
           leftAlign_mem := hLam
           field_left := fun R hR i z hz hzl ↦ by
             have h := hLaf R hR i z hz hzl
             rwa [show z.1 + (R / 2 - R / 2) = z.1 by ring, Prod.mk.eta] at h
           rightAlign := Lb
           rightAlign_mem := hLbm
           field_right := fun R hR i z hz hzr ↦ by
             have h := hLbf R hR i z hz hzr
             rwa [show z.1 + (-(R / 2) - R / 2) = z.1 - R by ring] at h
           mapBound := Cpb * (Bpb + Bm)
           map_bound := hMapB
           ambientBound := Cas * Cf
           ambient_bound := hAmbB
           clock := ℓc
           clock_eq := hℓc
           frameFeature_eq := hfst
           baseReadout := readout₀
           baseReadout_smooth := hro₀
           readout_eq := hreq
           baseReadout_centre := fun f hf ↦ hroc f.2.2 (hKFA f hf)
           features_eq := fun R hR ↦ (Classical.choose_spec (hframes R hR)).1
           Tw_certified := hTaC
           Tu_certified := hTbC }, hFormula, hNatural, ?_, ?_⟩
  · exact fun R hR ↦ (Classical.choose_spec (hframes R hR)).2
  · refine ⟨Kb₀, Kb₁, hKb₀, hKb₀i, hKb₁, hKb₁i, ?_⟩
    intro R hR q
    have hAt := hR₀.at_length R (hs₂ R hR)
    have hKPR := (hS R (hs₁ R hR)).2.2
    let PR := positiveBreakingPreglue C w u R
    let v := planarGaugePullbackCenter W forward PR
    have hvKv (p : Square) : v p ∈ Kv := pullback_mem_pullbackImage W forward hKPR p
    constructor
    · refine ⟨v (q, chordStart), ⟨hvKv _, ?_⟩, rfl⟩
      rw [hj₀]
      exact planarGaugePullbackCenter_lower W forward PR q K₀ (hAt.atLower q)
    · refine ⟨v (q, chordFinish), ⟨hvKv _, ?_⟩, rfl⟩
      change planarGaugePullbackCenter W forward PR (q, chordFinish) ∈ range j₁
      rw [planarGaugePullbackCenter_upper]
      exact hAt.atUpper q

end Moving

end JainFirst.Unconditional.ContinuationEquationContinuity
