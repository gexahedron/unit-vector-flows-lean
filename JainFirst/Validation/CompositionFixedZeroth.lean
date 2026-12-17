module

-- The next two module paths are projections of the frozen private sources.
public import JainFirst.Validation.CompositionFixedPrincipal
public import JainFirst.Validation.CompositionBoundedHamiltonian
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
public import JainFirst.Pairwise.NativeSelectedContinuationSectionMoving

/-!
Both horizontal derivatives and the full zeroth coefficient, on the same
literal moving composition tube. The coefficient is evaluated on first-jet
data; no bound on that background over the whole strip is claimed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Validation.CompositionFixedZeroth

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
open JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients
  (parameterZeroth contDiffOn_parameterCoefficients)
open JainFirst.Validation.CompositionFixedPrincipal
open JainFirst.Validation.CompositionBoundedHamiltonian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "R2" => (EuclideanSpace ℝ (Fin 2))
local notation "Λ" => HilbertParameters

section Horizontal

variable {E A X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- Differentiate one physical map germ at fixed displacement, retaining
the complete derivative of the feature. The argument tests either source
slot, not a frozen-clock surrogate. -/
private theorem horizontal_of_exact_tube_readout
    (S : SpatialStripTube I (M := M) δ planes)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (readout : X × E → A) (hr : ContDiff ℝ ∞ readout)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ JainFirst.Floer.closedStrip)
    {z : Point} (hz : z ∈ openStrip)
    {x : E} (hx : x ∈ ball 0 S.radius)
    (hRead : ∀ w ∈ JainFirst.Floer.closedStrip, readout (χ w, x) = i (S.tube (w, x)))
    (u : Point) :
    horizontal readout ((χ z, fderivWithin ℝ χ JainFirst.Floer.closedStrip z), x) u =
      mfderiv I 𝓘(ℝ, A) i (S.tube (z, x))
        (mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z u) := by
  let tube (w : Point) := S.tube (w, x)
  have hzC : z ∈ JainFirst.Floer.closedStrip := Ioo_subset_Icc_self hz
  have hn : JainFirst.Floer.closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hTube : ContMDiffOn 𝓘(ℝ, Point) I ∞ tube JainFirst.Floer.closedStrip :=
    S.tube_smooth.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      (fun _ h ↦ ⟨h, hx⟩)
  have ht := ((hTube z hzC).contMDiffAt hn).mdifferentiableAt (by simp)
  have hi' := hi.mdifferentiableAt (by simp) (x := tube z)
  have hχ' := ((hχ z hzC).contDiffAt hn).differentiableAt (by simp)
  have he : (fun w ↦ readout (χ w, x)) =ᶠ[𝓝 z] i ∘ tube := by
    filter_upwards [hn] with w hw
    exact hRead w hw
  have hF := ((hr.differentiable (by simp) (χ z, x)).hasFDerivAt.comp z
    (hχ'.hasFDerivAt.prodMk (hasFDerivAt_const x z))).congr_of_eventuallyEq he.symm
  have hD := mfderiv_comp z hi' ht
  rw [mfderiv_eq_fderiv] at hD
  have hEq := DFunLike.congr_fun (hF.fderiv.symm.trans hD) u
  change fderiv ℝ readout (χ z, x) (fderivWithin ℝ χ JainFirst.Floer.closedStrip z u, 0) = _
  rwa [fderivWithin_of_mem_nhds hn]

end Horizontal

variable {Index : Type} [Fintype Index]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Target" => (CobordismFixedBoundaryAmbient (Index → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R2 × R2)) × (Index → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Feature" => (ℝ × (ℝ × Base))
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion Index)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
variable {form : SmoothTwoForm (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel Index)) (CobordismFixedBoundaryAmbient (Index → UnitSphere))} {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
variable (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ) (c : Λ × Λ)

def roundTripFeature (forward : Bool) (T : ℝ) (base : C(Square, Base)) (z : Point) : Feature :=
  let q : Square := (stripParameter z.1, chordParameter z.2)
  (z.2, sectionGaugeClock forward 0 T q, base q)

theorem contDiffOn_roundTripFeature (forward : Bool) (T : ℝ) (base : C(Square, Base))
    (hBase : ContDiffOn ℝ ∞ (stripMap base) JainFirst.Floer.closedStrip) :
    ContDiffOn ℝ ∞ (roundTripFeature forward T base) JainFirst.Floer.closedStrip := by
  have hClock : ContDiffOn ℝ ∞ (fun z : Point ↦ sectionGaugeClock forward 0 T
      (stripParameter z.1, chordParameter z.2)) JainFirst.Floer.closedStrip :=
    (contDiffOn_sectionGaugeClock_spatial forward 0).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨mem_univ _, hz⟩)
  exact contDiff_snd.contDiffOn.prodMk (hClock.prodMk hBase)

/-- The first coordinate of the dummy source pair is never used. The
transverse time and the true displaced target both enter the structure. -/
def zerothAmbientStructure (A : StripData form) :
    (Clock × Point) × Ambient → Ambient →L[ℝ] Ambient :=
  fun p ↦ spatialAmbientStructure incl fullAmbientNormalize A.complexStructure (p.1.2.2, p.2)

/-- Lift only the bounded Hamiltonian channels; no horizontal derivative
is taken in this scalar/vector evaluation. -/
def zerothAmbientForce : (Clock × Point) × Ambient → Ambient :=
  fun p ↦ boundedAmbientHamiltonianVector Kplus Kminus bplus bminus c (p.1.1, p.2)

/-- Both horizontal derivatives, the unevaluated vertical readback, the
actual J and the entire original Hamiltonian vector. -/
def fixedAnchorZeroth (readout : Base × Fibre → Ambient) :
    Clock × (Jet × Fibre) → Fibre :=
  parameterZeroth (principalPhysicalReadout W readout) (fun f : Feature ↦ (0, f.1))
    (zerothAmbientStructure A) (zerothAmbientForce Kplus Kminus bplus bminus c)

set_option synthInstance.maxSize 1024 in
theorem contDiffOn_fixedAnchorZeroth
    (hω : form.IsNondegenerate) {readout : Base × Fibre → Ambient} (hr : ContDiff ℝ ∞ readout) :
    ContDiffOn ℝ ∞ (fixedAnchorZeroth W Kplus Kminus bplus bminus c readout)
      (univ ×ˢ domain (principalPhysicalReadout W readout) (ambientSphereOpen (D := Index))) := by
  have hJ₀ := contDiffOn_spatialAmbientStructure incl fullAmbientNormalize A.complexStructure
    isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize
  have hJ : ContDiffOn ℝ ∞ (zerothAmbientStructure A)
      (univ ×ˢ ambientSphereOpen (D := Index)) :=
    hJ₀.comp (contDiff_fst.snd.snd.prodMk contDiff_snd).contDiffOn
      (fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
  have hX₀ := contDiffOn_boundedAmbientHamiltonianVector Kplus Kminus bplus bminus c hω
  have hX : ContDiffOn ℝ ∞ (zerothAmbientForce Kplus Kminus bplus bminus c)
      (univ ×ˢ ambientSphereOpen (D := Index)) :=
    hX₀.comp (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn
      (fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
  exact (contDiffOn_parameterCoefficients (principalPhysicalReadout W readout)
    (fun f : Feature ↦ (0, f.1)) (contDiff_principalPhysicalReadout W hr)
    (contDiff_const.prodMk contDiff_fst) hJ hX).2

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
  {v : C(Square, (CobordismFixedBoundaryAmbient (Index → UnitSphere)))} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ ((ℂ × (R2 × R2)) × (Index → R2))}

/-- Both horizontal slots and the literal native zeroth coefficient on the
same displaced tube. All compactness and quantitative background bounds
are separate from this identity. -/
theorem fixedAnchorZeroth_matches_original
    (forward : Bool) {T : ℝ} (hT : 1 ≤ T)
    (Fr : CobordismFixedBoundaryAmbientFrame incl v)
    (hv : ContMDiffOn 𝓘(ℝ, Point) Model ∞ (stripMap v) JainFirst.Floer.closedStrip)
    (TC : CobordismFixedBoundaryCompactTube incl j₀ j₁ v Fr.matrix)
    (readout : Base × Fibre → Ambient) (hCommon : TC.smoothReadout = readout)
    (S : SpatialStripTube Model (M := Target) δ planes)
    (hRetain : S.compactTube = TC.tube) (hRadius : S.radius ≤ TC.radius)
    {z : Point} (hz : z ∈ openStrip) {x : Fibre} (hx : x ∈ ball 0 S.radius) :
    let P := relativeMovingTube W forward S 0 T
    let χ := roundTripFeature forward T (cobordismFixedBoundaryFeature incl v Fr.matrix)
    let q := ((χ z, fderivWithin ℝ χ JainFirst.Floer.closedStrip z), x)
    let y := P.tube (z, x)
    let D := translatedData Kplus Kminus bplus bminus T c
    (∀ u : Point, horizontal (principalPhysicalReadout W readout) q u =
      mfderiv Model 𝓘(ℝ, Ambient) incl y
        (mfderiv 𝓘(ℝ, Point) Model (fun w ↦ P.tube (w, x)) z u)) ∧
      fixedAnchorZeroth W Kplus Kminus bplus bminus c readout
        (compositionHChannels T z, q) = P.continuationZerothResidualInFrame D z x := by
  dsimp only
  let P := relativeMovingTube W forward S 0 T
  let base := cobordismFixedBoundaryFeature incl v Fr.matrix
  let χ := roundTripFeature forward T base
  let p : Jet × Fibre := ((χ z, fderivWithin ℝ χ JainFirst.Floer.closedStrip z), x)
  let y := P.tube (z, x)
  let di := mfderiv Model 𝓘(ℝ, Ambient) incl y
  let D := translatedData Kplus Kminus bplus bminus T c
  let J := D.complexStructure.tangentEndomorphism (z, y)
  let X := form.hamiltonianVectorField (fun w ↦ D.hamiltonian (z, w)) y
  let Q := principalPhysicalReadout W readout
  let V := vertical Q (χ z, x)
  have hxP : x ∈ ball 0 P.radius := hx
  let e := P.tube_frame z x hxP
  have hr : ContDiff ℝ ∞ readout := hCommon ▸ TC.readout_smooth
  have hBase : ContDiffOn ℝ ∞ (stripMap base) JainFirst.Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures incl v Fr hv
  have hχ : ContDiffOn ℝ ∞ χ JainFirst.Floer.closedStrip := contDiffOn_roundTripFeature forward T base hBase
  have hRead (w : Point) (hw : w ∈ JainFirst.Floer.closedStrip) : Q (χ w, x) = incl (P.tube (w, x)) :=
    (fixedAnchorPrincipal_matches_original W A forward T Kplus Kminus bplus bminus c
      TC readout hCommon S hRetain hRadius hw hx).1
  have hTyped := fixedAnchorPrincipal_matches_original W A forward T Kplus Kminus bplus bminus c
    TC readout hCommon S hRetain hRadius (Ioo_subset_Icc_self hz) hx
  have hInv (w : TangentSpace Model y) : cobordismFixedBoundary_smoothLeftInverse V (di w) = e w :=
    hTyped.2.2.2.1 w
  have hHor (u : Point) : horizontal Q p u =
      di (mfderiv 𝓘(ℝ, Point) Model (fun w ↦ P.tube (w, x)) z u) :=
    horizontal_of_exact_tube_readout P incl (incl).contMDiff Q
      (contDiff_principalPhysicalReadout W hr) χ hχ hz hxP hRead u
  have hJ₀ : D.complexStructure.tangentEndomorphism (z, y) =
      A.complexStructure.tangentEndomorphism (z.2, y) := by
    rcases z with ⟨s, t⟩
    simpa only [D, translatedData] using
      data_structure Kplus Kminus (shiftedParameter bplus T c.1)
        (shiftedParameter bminus T c.2) T s t y
  have hJ (u : TangentSpace Model y) :
      zerothAmbientStructure A ((compositionHChannels T z, (0, z.2)), incl y) (di u) =
        di (J u) := by
    calc
      _ = di (A.complexStructure.tangentEndomorphism (z.2, y) u) :=
        spatialAmbientStructure_apply_inclusion incl fullAmbientNormalize A.complexStructure
          isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize
          (fun w _ ↦ inclusion_mem_ambientSphereOpen w) fullAmbientNormalize_inclusion z.2 y u
      _ = _ := congrArg di (DFunLike.congr_fun hJ₀.symm u)
  have hX :
      zerothAmbientForce Kplus Kminus bplus bminus c
        ((compositionHChannels T z, (0, z.2)), incl y) = di X := by
    have hH : boundedHamiltonian Kplus Kminus bplus bminus c (compositionHChannels T z) =
        fun w ↦ D.hamiltonian (z, w) :=
      funext (boundedHamiltonian_eq_translatedData Kplus Kminus bplus bminus c hT z)
    change mfderiv Model 𝓘(ℝ, Ambient) incl (fullAmbientNormalize (incl y))
      (form.hamiltonianVectorField
        (boundedHamiltonian Kplus Kminus bplus bminus c (compositionHChannels T z))
        (fullAmbientNormalize (incl y))) = _
    rw [fullAmbientNormalize_inclusion, hH]
  refine ⟨hHor, ?_⟩
  let ds : TangentSpace Model y :=
    mfderiv 𝓘(ℝ, Point) Model (fun w ↦ P.tube (w, x)) z (1, 0)
  let dt : TangentSpace Model y :=
    mfderiv 𝓘(ℝ, Point) Model (fun w ↦ P.tube (w, x)) z (0, 1)
  have hball : x ∈ ball 0 (relativeMovingTube W forward S 0 T).radius := by
    rw [relativeMovingTube_radius]
    exact hx
  rw [SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hball]
  change cobordismFixedBoundary_smoothLeftInverse V
      (horizontal Q p (1, 0) +
        zerothAmbientStructure A ((compositionHChannels T z, (0, z.2)), Q (χ z, x))
          (horizontal Q p (0, 1) -
            zerothAmbientForce Kplus Kminus bplus bminus c
              ((compositionHChannels T z, (0, z.2)), Q (χ z, x)))) =
    e (ds + J (dt - X))
  have hy : Q (χ z, x) = incl y := hRead z (Ioo_subset_Icc_self hz)
  have hs : horizontal Q p (1, 0) = di ds := hHor (1, 0)
  have ht : horizontal Q p (0, 1) = di dt := hHor (0, 1)
  have hd : di dt - di X = di (dt - X) := (map_sub di dt X).symm
  have ha : di ds + di (J (dt - X)) = di (ds + J (dt - X)) :=
    (map_add di ds (J (dt - X))).symm
  rw [hy, hs, ht, hX, hd, hJ, ha, hInv]

end Match
end JainFirst.Validation.CompositionFixedZeroth

/--
info: 'JainFirst.Validation.CompositionFixedZeroth.fixedAnchorZeroth_matches_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionFixedZeroth.fixedAnchorZeroth_matches_original
/--
info: 'JainFirst.Validation.CompositionFixedZeroth.contDiffOn_fixedAnchorZeroth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionFixedZeroth.contDiffOn_fixedAnchorZeroth
