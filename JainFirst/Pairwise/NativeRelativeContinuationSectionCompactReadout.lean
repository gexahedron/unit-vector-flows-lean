module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionBackground
public import JainFirst.Pairwise.NativeSelectedContinuationSectionClockBound
public import JainFirst.Unconditional.ContinuationEndJets.ConsumerFit
public import JainFirst.Pairwise.NativeSelectedContinuationSectionFrameConstruct
public import JainFirst.Pairwise.NativeSelectedContinuationSectionRetainTube
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-!
# Retained compact readouts for the actual relative continuation section

The source cutoff is chosen before the tube radius.  For any nonnegative
cutoff and any original full native continuation solution with its retained
end jets, this file constructs one tube together with its actual finite
readout, source first jet, open coefficient domain and ambient retraction.
The completed source keeps the original weight, both branes and both full
endpoint paths.  Every coefficient-domain and readout statement uses the
radius of that same tube; no independently selected chart is identified
with it later.

The construction is geometric and accepts an arbitrary continuation datum.
It does not assume an admissible family with fixed almost complex structure,
so the resulting witnesses also apply to a relative family whose actual
structure varies with the neck parameter.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationClock_firstJetBound_of_affineTails)
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "R³" => Fin 3 → ℝ
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

/-- The literal compact sphere-product features, with the bounded
longitudinal source clock retained as the first coordinate. -/
abbrev CompactReadoutFeature (D : Type) [Fintype D] :=
  ℝ × CobordismFixedBoundaryFeatures (D → R²) (D → Vec3)

/-- The whole first jet of those physical features. -/
abbrev CompactReadoutJet (D : Type) [Fintype D] :=
  CompactReadoutFeature D × (Point →L[ℝ] CompactReadoutFeature D)

set_option synthInstance.maxHeartbeats 160000 in
/-- All retained physical feature coordinates are finite dimensional. -/
instance compactReadoutFeatureFinite (D : Type) [Fintype D] :
    FiniteDimensional ℝ (CompactReadoutFeature D) := by
  let _ : FiniteDimensional ℝ ((D → R²) →L[ℝ] (D → Vec3)) :=
    ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxHeartbeats 160000 in
/-- The actual finite feature-jet space is proper, as required by the
completed superposition-section construction. -/
instance compactReadoutJetProper (D : Type) [Fintype D] :
    ProperSpace (CompactReadoutJet D) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] CompactReadoutFeature D) :=
    ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (CompactReadoutJet D)

/-- Every prescribed nonnegative source cutoff has bounded full physical
first jet.  The bound is obtained from its actual constant tails. -/
theorem exists_continuationBoundedLength_firstJetBound_at
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ continuationBoundedLength R w.1)
        Floer.closedStrip z‖ ≤ B := by
  apply exists_continuationClock_firstJetBound_of_affineTails _
    ((contDiff_continuationBoundedLength R).comp contDiff_fst).contDiffOn
      (-(R + 1)) (R + 1) (-(R + 1)) 0 (R + 1) 0
  · intro z _ h
    simpa only [Function.comp_apply, zero_mul, add_zero] using
      continuationBoundedLength_left_const hR h
  · intro z _ h
    simpa only [Function.comp_apply, zero_mul, add_zero] using
      continuationBoundedLength_right_const hR h

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "I" => sphereProductModel D
local notation "Fibre" => (D → R²)
local notation "A" => (D → Vec3)
local notation "Feature" => CompactReadoutFeature D
local notation "Jet" => CompactReadoutJet D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- One constructed original tube and all finite readout witnesses needed
by a relative continuation family.  The source clock cutoff `R` is fixed
before this record is selected. -/
structure FixedSphereProductReadout
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    {form : SmoothTwoForm I Target} {K : ContinuationData form}
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    (δ R : ℝ) where
  planes : Bool → ℝ → Submodule ℝ Fibre
  tube : SpatialStripTube I (M := Target) δ planes
  map_zero : tube.map 0 = u.map
  ends : ∀ b t, tube.map b (chordStart, t) = output t ∧
    tube.map b (chordFinish, t) = input t
  sides : ∀ b ∈ tube.region, ∀ s,
    tube.map b (stripParameter s, chordStart) ∈ range j₀ ∧
    tube.map b (stripParameter s, chordFinish) ∈ range j₁
  lower_tangent : ∀ b ∈ tube.core, ∀ s v, tube.frame b (s, 0) v ∈ planes false s ↔
    (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (stripMap (tube.map b) (s, 0)) v
  upper_tangent : ∀ b ∈ tube.core, ∀ s v, tube.frame b (s, 1) v ∈ planes true s ↔
    (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (stripMap (tube.map b) (s, 1)) v
  feature : Point → Feature
  feature_smooth : ContDiffOn ℝ ∞ feature Floer.closedStrip
  readout : Feature × Fibre → A
  readout_smooth : ContDiff ℝ ∞ readout
  clock : Feature → Point
  clock_smooth : ContDiff ℝ ∞ clock
  clock_eq : ∀ z ∈ Floer.closedStrip, clock (feature z) = (continuationBoundedLength R z.1, z.2)
  readout_eq : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) tube.radius,
    readout (feature z, x) = cobordismFixedBoundary_sphereProductInclusion D (tube.tube (z, x))
  ambientDomain : Set A
  ambientDomain_open : IsOpen ambientDomain
  normalize : A → Target
  normalize_smooth : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize ambientDomain
  inclusion_mem : MapsTo (cobordismFixedBoundary_sphereProductInclusion D) univ ambientDomain
  normalize_leftInverse : LeftInverse normalize (cobordismFixedBoundary_sphereProductInclusion D)
  background : Point →ᵇ Jet
  backgroundDomain : Set Jet
  backgroundDomain_open : IsOpen backgroundDomain
  background_mem : background ∈ boundedCompositionDomain backgroundDomain
  background_jet : ∀ z ∈ Floer.closedStrip,
    background z = (feature z, fderivWithin ℝ feature Floer.closedStrip z)
  coefficientDomain : backgroundDomain ×ˢ ball (0 : Fibre) tube.radius ⊆ domain readout ambientDomain

/-- Construct all readout data at once for any original continuation
solution.  Only the given full end jets, nonnegative original weight and
the cutoff fixed before selection are used. -/
theorem exists_fixedSphereProductReadout
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    {form : SmoothTwoForm I Target} {K : ContinuationData form}
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ)
    (R : ℝ) (hR : 0 ≤ R) : Nonempty (FixedSphereProductReadout j₀ j₁ u δ R) := by
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  let c (d : D) (x : Target) : R³ := ofLp (x d : Vec3)
  have hc₀ (d : D) : ContMDiff I 𝓘(ℝ, R³) ∞ (c d) :=
    contMDiff_unitSphere_raw.comp (contMDiff_apply (i := d))
  have hRaw (d : D) : ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w ↦ ofLp (stripMap u.map w d : Vec3)) Floer.closedStrip z‖ ≤ B :=
    by simpa only [c, Function.comp_def] using
      global_firstJet_bound_of_continuationStripFullEndJets hEnd (c d) (hc₀ d)
  obtain ⟨F, BF, hBF, hFrame⟩ :=
    exists_nativeContinuation_productSphereFrameBounded u.map u.smooth hRaw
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
  obtain ⟨S, hCompact, hRad, hMap, _, hEnds, hSides⟩ :=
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
    coefficientDomain := hDom }⟩

end JainFirst.Pairwise.NativeRelativeContinuationSection
