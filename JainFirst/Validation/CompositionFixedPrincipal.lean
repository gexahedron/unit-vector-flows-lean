module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure

/-!
The displaced vertical derivative and principal coefficient of the same
natural compact readout after the genuine round-trip shear. This checks
the physical tangent inverse, not an inverse of the strip operator. The
separate full-H force and both horizontal derivatives are not changed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Validation.CompositionFixedPrincipal

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4600000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R2" => (EuclideanSpace ℝ (Fin 2))
local notation "Λ" => HilbertParameters
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Vertical

variable {E A X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- Differentiate the equality on the open fibre ball at fixed source.
It uses no horizontal derivative and works at both rails. -/
private theorem vertical_of_exact_fibre_readout
    (S : SpatialStripTube I (M := M) δ planes)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (readout : X × E → A) (hr : ContDiff ℝ ∞ readout)
    (χ : Point → X) {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip)
    (hRead : ∀ u ∈ ball (0 : E) S.radius, readout (χ z, u) = i (S.tube (z, u)))
    {x : E} (hx : x ∈ ball 0 S.radius) (v : E) :
    vertical readout (χ z, x) v =
      mfderiv I 𝓘(ℝ, A) i (S.tube (z, x)) ((S.tube_frame z x hx).symm v) := by
  let tube (u : E) := S.tube (z, u)
  have hTube : ContMDiffOn 𝓘(ℝ, E) I ∞ tube (ball 0 S.radius) :=
    S.tube_smooth.comp ((contDiff_const (c := z)).prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hu ↦ ⟨hz, hu⟩)
  have hmd := ((hTube x hx).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hI := hi.mdifferentiableAt (by simp) (x := tube x)
  have he : (fun u ↦ readout (χ z, u)) =ᶠ[𝓝 x] i ∘ tube := by
    filter_upwards [isOpen_ball.mem_nhds hx] with u hu
    exact hRead u hu
  have hF := ((hr.differentiable (by simp) (χ z, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (χ z) x)).congr_of_eventuallyEq he.symm
  have hD := mfderiv_comp x hI hmd
  rw [mfderiv_eq_fderiv] at hD
  have heq : vertical readout (χ z, x) = (mfderiv I 𝓘(ℝ, A) i (tube x)).comp
      (mfderiv 𝓘(ℝ, E) I tube x) := hF.fderiv.symm.trans hD
  calc
    _ = (mfderiv I 𝓘(ℝ, A) i (tube x)) (mfderiv 𝓘(ℝ, E) I tube x v) :=
      DFunLike.congr_fun heq v
    _ = _ := congrArg (mfderiv I 𝓘(ℝ, A) i (tube x)) (S.tube_frame_symm z x hx v).symm

end Vertical

variable {Index : Type} [Fintype Index]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Target" => (CobordismFixedBoundaryAmbient (Index → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R2 × R2)) × (Index → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Feature" => (ℝ × (ℝ × Base))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion Index)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
variable {form : SmoothTwoForm (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel Index)) (CobordismFixedBoundaryAmbient (Index → UnitSphere))} (A : StripData form)

/-- Features are time, actual shear clock, and the same compact base
feature. The vertical derivative holds all three fixed. -/
def principalPhysicalReadout (readout : Base × Fibre → Ambient) :
    Feature × Fibre → Ambient :=
  fun p ↦ JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion W p.1.2.1 (readout (p.1.2.2, p.2))

theorem contDiff_principalPhysicalReadout {q : Base × Fibre → Ambient}
    (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (principalPhysicalReadout W q) :=
  (JainFirst.Pairwise.NativeCylindricalSelectedComparison.contDiff_planarGaugeAmbientMotion W).comp
    (contDiff_fst.snd.fst.prodMk (hq.comp (contDiff_fst.snd.snd.prodMk contDiff_snd)))

/-- The sole principal coefficient of the same displaced physical tube. -/
def fixedAnchorPrincipal (readout : Base × Fibre → Ambient) (p : Feature × Fibre) :
    Fibre →L[ℝ] Fibre :=
  let Q := principalPhysicalReadout W readout
  let V := vertical Q p
  (cobordismFixedBoundary_smoothLeftInverse V).comp
    ((spatialAmbientStructure incl fullAmbientNormalize A.complexStructure (p.1.1, Q p)).comp V)

theorem contDiffOn_fixedAnchorPrincipal {q : Base × Fibre → Ambient} (hq : ContDiff ℝ ∞ q) :
    ContDiffOn ℝ ∞ (fixedAnchorPrincipal W A q)
      {p | Injective (vertical (principalPhysicalReadout W q) p) ∧
        principalPhysicalReadout W q p ∈ ambientSphereOpen (D := Index)} := by
  let Q := principalPhysicalReadout W q
  let O := ambientSphereOpen (D := Index)
  let D : Set (Feature × Fibre) := {p | Injective (vertical Q p) ∧ Q p ∈ O}
  have hQ : ContDiff ℝ ∞ Q := contDiff_principalPhysicalReadout W hq
  have hV : ContDiff ℝ ∞ (vertical Q) := contDiff_vertical Q hQ
  have hL : ContDiffOn ℝ ∞ (fun p ↦ cobordismFixedBoundary_smoothLeftInverse (vertical Q p)) D :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV.contDiffOn (fun _ hp ↦ hp.1)
  have hJ := contDiffOn_spatialAmbientStructure incl fullAmbientNormalize A.complexStructure
    isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize
  have hJq : ContDiffOn ℝ ∞ (fun p : Feature × Fibre ↦
      spatialAmbientStructure incl fullAmbientNormalize A.complexStructure (p.1.1, Q p)) D :=
    hJ.comp (contDiff_fst.fst.prodMk hQ).contDiffOn (fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
  exact hL.clm_comp (hJq.clm_comp hV.contDiffOn)

section Match

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {j₀ : SmoothEmbedding I₀ (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel Index)) ∞ N₀ (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {j₁ : SmoothEmbedding I₁ (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel Index)) ∞ N₁ (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {v : C(Square, (CobordismFixedBoundaryAmbient (Index → UnitSphere)))} {M : C(Square, ((ℂ × (R2 × R2)) × (Index → R2)) →L[ℝ] ((ℂ × (Vec3 × Vec3)) × (Index → Vec3)))}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ ((ℂ × (R2 × R2)) × (Index → R2))}
  {O K : Set (CobordismFixedBoundaryAmbient (Index → UnitSphere))}

/-- Same compact tube, same completed tube from preserving its compact
map, same radius bound. The displayed inverse is the ambient left
inverse on physical tangents, not a whole-strip right inverse. -/
theorem fixedAnchorPrincipal_matches_original
    (forward : Bool) (T : ℝ)
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : Λ) (c : Λ × Λ)
    (TC : CobordismFixedBoundaryCompactTube incl j₀ j₁ v M)
    (readout : Base × Fibre → Ambient) (hCommon : TC.smoothReadout = readout)
    (S : SpatialStripTube Model (M := Target) δ planes)
    (hRetain : S.compactTube = TC.tube) (hRadius : S.radius ≤ TC.radius)
    {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) {x : Fibre} (hx : x ∈ ball 0 S.radius) :
    let P := relativeMovingTube W forward S 0 T
    let q : Square := (stripParameter z.1, chordParameter z.2)
    let f : Feature := (z.2, sectionGaugeClock forward 0 T q,
      cobordismFixedBoundaryFeature incl v M q)
    let y := P.tube (z, x)
    let e := P.tube_frame z x hx
    let Q := principalPhysicalReadout W readout
    let V := vertical Q (f, x)
    Q (f, x) = incl y ∧
      Injective V ∧
      (∀ u, V u = mfderiv Model 𝓘(ℝ, Ambient) incl y (e.symm u)) ∧
      (∀ u : TangentSpace Model y, cobordismFixedBoundary_smoothLeftInverse V
        (mfderiv Model 𝓘(ℝ, Ambient) incl y u) = e u) ∧
      fixedAnchorPrincipal W A readout (f, x) =
        P.continuationPrincipalInFrame (translatedData Kplus Kminus bplus bminus T c) z x := by
  dsimp only
  let P := relativeMovingTube W forward S 0 T
  let χ (z : Point) : Feature :=
    let q : Square := (stripParameter z.1, chordParameter z.2)
    (z.2, sectionGaugeClock forward 0 T q, cobordismFixedBoundaryFeature incl v M q)
  let q : Square := (stripParameter z.1, chordParameter z.2)
  let Q := principalPhysicalReadout W readout
  let V := vertical Q (χ z, x)
  let y := P.tube (z, x)
  have hxP : x ∈ ball 0 P.radius := hx
  let e := P.tube_frame z x hxP
  let di := mfderiv Model 𝓘(ℝ, Ambient) incl y
  have hRead (u : Fibre) (hu : u ∈ ball 0 P.radius) :
      Q (χ z, u) = incl (P.tube (z, u)) := by
    have huC : u ∈ ball 0 TC.radius := ball_subset_ball hRadius hu
    have htube : P.tube (z, u) = sectionGaugeMotion W forward 0 T q (TC.tube (q, u)) := by
      rw [← P.compactTube_pullback z u]
      change (relativeMovingTube W forward S 0 T).compactTube (q, u) = _
      rw [relativeMovingTube_compactTube, hRetain]
    change JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion W (sectionGaugeClock forward 0 T q)
      (readout (cobordismFixedBoundaryFeature incl v M q, u)) = _
    rw [← hCommon, ← TC.exact_readout q u huC, JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion_inclusion, htube,
      sectionGaugeMotion]
  have hr : ContDiff ℝ ∞ readout := hCommon ▸ TC.readout_smooth
  have hV (u : Fibre) : V u = di (e.symm u) :=
    vertical_of_exact_fibre_readout P incl (incl).contMDiff Q
      (contDiff_principalPhysicalReadout W hr) χ hz hRead hxP u
  have hVi : Injective V := by
    intro a b h
    apply e.symm.injective
    apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
    exact (hV a).symm.trans (h.trans (hV b))
  have hInv (u : TangentSpace Model y) :
      cobordismFixedBoundary_smoothLeftInverse V (di u) = e u := by
    have h := hV (e u)
    rw [e.symm_apply_apply] at h
    rw [← h]
    exact cobordismFixedBoundary_smoothLeftInverse_left V hVi _
  refine ⟨hRead x hxP, hVi, hV, hInv, ?_⟩
  let D := translatedData Kplus Kminus bplus bminus T c
  let J := D.complexStructure.tangentEndomorphism (z, y)
  have hJcl : D.complexStructure.tangentEndomorphism (z, y) =
      A.complexStructure.tangentEndomorphism (z.2, y) := by
    rcases z with ⟨s, t⟩
    simpa only [D, translatedData] using
      data_structure Kplus Kminus (shiftedParameter bplus T c.1)
        (shiftedParameter bminus T c.2) T s t y
  have hJ (u : TangentSpace Model y) :
      spatialAmbientStructure incl fullAmbientNormalize A.complexStructure (z.2, incl y) (di u) =
        di (J u) := by
    calc
      _ = di (A.complexStructure.tangentEndomorphism (z.2, y) u) :=
        spatialAmbientStructure_apply_inclusion incl fullAmbientNormalize A.complexStructure
          isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize
          (fun p _ ↦ inclusion_mem_ambientSphereOpen p) fullAmbientNormalize_inclusion z.2 y u
      _ = _ := congrArg di (DFunLike.congr_fun hJcl.symm u)
  apply ContinuousLinearMap.ext
  intro u
  have hball : x ∈ ball 0 (relativeMovingTube W forward S 0 T).radius := by
    rw [relativeMovingTube_radius]
    exact hx
  rw [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left hball]
  change cobordismFixedBoundary_smoothLeftInverse V
      (spatialAmbientStructure incl fullAmbientNormalize A.complexStructure (z.2, Q (χ z, x)) (V u)) =
    e (J (e.symm u))
  rw [hRead x hxP, hV, hJ, hInv]

end Match
end JainFirst.Validation.CompositionFixedPrincipal

/--
info: 'JainFirst.Validation.CompositionFixedPrincipal.fixedAnchorPrincipal_matches_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionFixedPrincipal.fixedAnchorPrincipal_matches_original
/--
info: 'JainFirst.Validation.CompositionFixedPrincipal.contDiffOn_fixedAnchorPrincipal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionFixedPrincipal.contDiffOn_fixedAnchorPrincipal
