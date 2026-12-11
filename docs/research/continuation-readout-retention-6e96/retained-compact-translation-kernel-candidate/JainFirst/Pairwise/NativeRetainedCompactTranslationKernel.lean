module

public import JainFirst.Pairwise.NativeRetainedCompactTranslationOrbit
public import JainFirst.Analysis.SpatialChartTranslationKernel
public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Analysis.SpatialChartHamiltonianDifferential
import all JainFirst.NativeInterface.V2.StripSpaces
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The actual nonzero-Hamiltonian kernel in one retained compact packet

The original readout and its actual left inverse identify the full
Hamiltonian residual near the undisplaced state. Longitudinal
differentiation of that same physical equation then gives the exact
pointwise linearized equation, including the derivative of the
Hamiltonian vector field. No zero-Hamiltonian replacement is made.

The completed conclusion uses the literal native derivative formula
of the supplied P. The nonzero translation vector, original weight,
full endpoint paths and trace planes are those of the preceding orbit
construction. The normalized slice remains auxiliary: an identification
with the original paper phase and an isolated-quotient index argument
are separate attachments.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

private local instance retainedKernelFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

private local instance retainedKernelStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (planes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight planes 4)

section ActualReadout

variable {D : Type} [Fintype D]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {A : StripData form}
  {input output : C(ChordInterval, D → UnitSphere)}
  {v : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ cutoff : ℝ}

local notation "Fibre" => D → R²
local notation "Ambient" => D → Vec3
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

/-- The literal native coefficients of this same tube annihilate its
actual physical longitudinal field. Autonomy is used only to remove the
source-length dependence of the original J and H; H itself is retained. -/
theorem FixedSphereProductReadoutGeometry.actualLongitudinal_kernel_eq_zero
    {C : FixedSphereProductReadout j₀ j₁ v δ cutoff}
    (g : FixedSphereProductReadoutGeometry C)
    (hform : form.IsNondegenerate) (hK : K = ContinuationData.ofStripData A)
    {z : Point} (hz : z ∈ Floer.openStrip) :
    let ξ := cobordismFixedBoundary_longitudinalField v.map g.ambientFrame.frame
    fderivWithin ℝ ξ Floer.closedStrip z (1, 0) +
      C.tube.continuationPrincipalInFrame K z 0
        (fderivWithin ℝ ξ Floer.closedStrip z (0, 1)) +
      fderiv ℝ (C.tube.continuationZerothResidualInFrame K z) 0 (ξ z) = 0 := by
  let ξ := cobordismFixedBoundary_longitudinalField v.map g.ambientFrame.frame
  let Φ : Point × Fibre → Ambient := fun p ↦ C.readout (C.feature p.1, p.2)
  let R : Point × Fibre → Ambient →L[ℝ] Fibre := fun p ↦
    cobordismFixedBoundary_smoothLeftInverse (vertical C.readout (C.feature p.1, p.2))
  let J : ℝ × Ambient → Ambient →L[ℝ] Ambient := fun q ↦
    continuationSpatialAmbientStructure incl C.normalize K.complexStructure ((0, q.1), q.2)
  let X : ℝ × Ambient → Ambient := fun q ↦
    continuationSpatialAmbientHamiltonian (form := form) incl C.normalize K.hamiltonian
      ((0, q.1), q.2)
  have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hn (w : Point) (hw : w ∈ Floer.openStrip) : Floer.closedStrip ∈ 𝓝 w :=
    mem_of_superset (hopen.mem_nhds hw) (fun _ h ↦ Ioo_subset_Icc_self h)
  have h0 : (0 : Fibre) ∈ ball 0 C.tube.radius := mem_ball_self C.tube.radius_pos
  have hχ (w : Point) (hw : w ∈ Floer.openStrip) : ContDiffAt ℝ ∞ C.feature w :=
    (C.feature_smooth w (Ioo_subset_Icc_self hw)).contDiffAt (hn w hw)
  have hΦ (w : Point) (hw : w ∈ Floer.openStrip) (x : Fibre) :
      ContDiffAt ℝ ∞ Φ (w, x) :=
    C.readout_smooth.contDiffAt.comp (w, x)
      (((hχ w hw).comp (w, x) contDiffAt_fst).prodMk contDiffAt_snd)
  have hVert (w : Point) (x : Fibre) :
      chartFibreFDeriv Φ w x = vertical C.readout (C.feature w, x) := by
    exact ((C.readout_smooth.differentiable (by simp) (C.feature w, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (C.feature w) x)).fderiv
  have hInj (w : Point) (hw : w ∈ Floer.closedStrip)
      (x : Fibre) (hx : x ∈ ball 0 C.tube.radius) :
      Injective (vertical C.readout (C.feature w, x)) := by
    have hbg : C.background w ∈ C.backgroundDomain :=
      C.background_mem (subset_closure (mem_range_self w))
    have hdom := C.coefficientDomain (show (C.background w, x) ∈
      C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius from ⟨hbg, hx⟩)
    change Injective (vertical C.readout ((C.background w).1, x)) ∧ _ at hdom
    simpa only [C.background_jet w hw] using hdom.1
  have hc (w : Point) : C.tube.tube (w, 0) = stripMap v.map w := by
    calc
      _ = C.tube.compactTube ((stripParameter w.1, chordParameter w.2), 0) :=
        (C.tube.compactTube_pullback w 0).symm
      _ = C.tube.map 0 (stripParameter w.1, chordParameter w.2) :=
        (C.tube.map_zero _).symm
      _ = _ := congrArg
        (fun m : C(Square, Target) ↦ m (stripParameter w.1, chordParameter w.2)) C.map_zero
  have hPhysical (w : Point) (hw : w ∈ Floer.closedStrip)
      (x : Fibre) (hx : x ∈ ball 0 C.tube.radius) :
      Φ (w, x) = incl (C.tube.tube (w, x)) := C.readout_eq w hw x hx
  have hV (w : Point) (hw : w ∈ Floer.openStrip)
      (x : Fibre) (hx : x ∈ ball 0 C.tube.radius) (a : Fibre) :
      chartFibreFDeriv Φ w x a =
        mfderiv Model 𝓘(ℝ, Ambient) incl (C.tube.tube (w, x))
          ((C.tube.tube_frame w x hx).symm a) := by
    rw [hVert]
    exact vertical_matches_frame C.readout C.tube incl incl.contMDiff
      C.feature C.readout_smooth C.readout_eq (Ioo_subset_Icc_self hw) hx a
  have hB (w : Point) (hw : w ∈ Floer.openStrip)
      (x : Fibre) (hx : x ∈ ball 0 C.tube.radius) (a : Point) :
      chartBaseFDeriv Φ w x a =
        mfderiv Model 𝓘(ℝ, Ambient) incl (C.tube.tube (w, x))
          (mfderiv 𝓘(ℝ, Point) Model (fun q ↦ C.tube.tube (q, x)) w a) := by
    have h := (C.readout_smooth.differentiable (by simp) (C.feature w, x)).hasFDerivAt.comp w
      (((hχ w hw).differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const x w))
    have he : chartBaseFDeriv Φ w x a =
        horizontal C.readout ((C.feature w, fderivWithin ℝ C.feature Floer.closedStrip w), x) a := by
      change fderiv ℝ (fun q ↦ C.readout (C.feature q, x)) w a =
        fderiv ℝ C.readout (C.feature w, x)
          (fderivWithin ℝ C.feature Floer.closedStrip w a, 0)
      rw [fderivWithin_of_mem_nhds (hn w hw)]
      exact DFunLike.congr_fun h.fderiv a
    exact he.trans (horizontal_matches_frame C.readout C.tube incl incl.contMDiff
      C.feature C.feature_smooth C.readout_smooth C.readout_eq hw hx a)
  have hRead (w : Point) (hw : w ∈ Floer.closedStrip)
      (x : Fibre) (hx : x ∈ ball 0 C.tube.radius)
      (a : TangentSpace Model (C.tube.tube (w, x))) :
      R (w, x) (mfderiv Model 𝓘(ℝ, Ambient) incl (C.tube.tube (w, x)) a) =
        C.tube.tube_frame w x hx a :=
    inverse_matches_frame C.readout C.tube incl incl.contMDiff C.feature
      C.readout_smooth C.readout_eq hw hx (hInj w hw x hx) a
  have hAutJ (w : Point) (y : Target) :
      K.complexStructure.tangentEndomorphism ((0, w.2), y) =
        K.complexStructure.tangentEndomorphism (w, y) := by
    simp only [hK, ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]
  have hAutH (w : Point) :
      (fun y ↦ K.hamiltonian ((0, w.2), y)) = fun y ↦ K.hamiltonian (w, y) := by
    rw [hK]
    rfl
  have hJNative (w : Point) (y : Target) (a : TangentSpace Model y) :
      J (w.2, incl y) (mfderiv Model 𝓘(ℝ, Ambient) incl y a) =
        mfderiv Model 𝓘(ℝ, Ambient) incl y
          (K.complexStructure.tangentEndomorphism (w, y) a) := by
    have h := continuationSpatialAmbientStructure_apply_inclusion incl C.normalize
      K.complexStructure C.ambientDomain_open incl.contMDiff C.normalize_smooth
      C.inclusion_mem C.normalize_leftInverse (0, w.2) y a
    rw [hAutJ w y] at h
    exact h
  have hXNative (w : Point) (y : Target) :
      X (w.2, incl y) = mfderiv Model 𝓘(ℝ, Ambient) incl y
        (form.hamiltonianVectorField (fun q ↦ K.hamiltonian (w, q)) y) := by
    have h := continuationSpatialAmbientHamiltonian_apply_inclusion
      (form := form) incl C.normalize K.hamiltonian C.normalize_leftInverse (0, w.2) y
    rw [hAutH w] at h
    exact h
  have hClock : ContDiff ℝ ∞
      (fun q : ℝ × Ambient ↦ (((0 : ℝ), q.1), q.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have hJOn : ContDiffOn ℝ ∞ J (univ ×ˢ C.ambientDomain) :=
    (contDiffOn_continuationSpatialAmbientStructure incl C.normalize K.complexStructure
      C.ambientDomain_open incl.contMDiff C.normalize_smooth).comp
      hClock.contDiffOn (fun _ h ↦ ⟨mem_univ _, h.2⟩)
  have hXOn : ContDiffOn ℝ ∞ X (univ ×ˢ C.ambientDomain) :=
    (contDiffOn_continuationSpatialAmbientHamiltonian incl C.normalize hform
      incl.contMDiff C.normalize_smooth K.hamiltonian).comp
      hClock.contDiffOn (fun _ h ↦ ⟨mem_univ _, h.2⟩)
  have hMem : (z.2, Φ (z, 0)) ∈ (univ : Set ℝ) ×ˢ C.ambientDomain := by
    refine ⟨mem_univ _, ?_⟩
    rw [hPhysical z (Ioo_subset_Icc_self hz) 0 h0]
    exact C.inclusion_mem (mem_univ _)
  have hJAt : DifferentiableAt ℝ J (z.2, Φ (z, 0)) :=
    ((hJOn _ hMem).contDiffAt
      ((isOpen_univ.prod C.ambientDomain_open).mem_nhds hMem)).differentiableAt (by simp)
  have hXAt : DifferentiableAt ℝ X (z.2, Φ (z, 0)) :=
    ((hXOn _ hMem).contDiffAt
      ((isOpen_univ.prod C.ambientDomain_open).mem_nhds hMem)).differentiableAt (by simp)
  have hR : DifferentiableAt ℝ (fun x : Fibre ↦ R (z, x)) 0 := by
    have hL := (contDiffOn_cobordismFixedBoundary_smoothLeftInverse
      (vertical C.readout (C.feature z, 0))
      (hInj z (Ioo_subset_Icc_self hz) 0 h0)).contDiffAt
      (isOpen_cobordismFixedBoundary_injectiveOperator.mem_nhds
        (hInj z (Ioo_subset_Icc_self hz) 0 h0))
    have hVrt : ContDiffAt ℝ ∞
        (fun x : Fibre ↦ vertical C.readout (C.feature z, x)) 0 :=
      (contDiff_vertical C.readout C.readout_smooth).contDiffAt.comp 0
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (hL.comp 0 hVrt).differentiableAt (by simp)
  have hInv : LeftInverse (R (z, 0)) (chartFibreFDeriv Φ z 0) := by
    rw [hVert]
    exact cobordismFixedBoundary_smoothLeftInverse_left _
      (hInj z (Ioo_subset_Icc_self hz) 0 h0)
  have hξ : DifferentiableAt ℝ ξ z :=
    ((contDiffOn_cobordismFixedBoundary_longitudinalField incl v.map
      g.ambientFrame v.smooth z (Ioo_subset_Icc_self hz)).contDiffAt (hn z hz)).differentiableAt
        (by simp)
  have hTubeDeriv (w : Point) :
      mfderiv 𝓘(ℝ, Point) Model (fun q ↦ C.tube.tube (q, 0)) w =
        mfderiv 𝓘(ℝ, Point) Model (stripMap v.map) w := by
    rw [funext hc]
  have hVel : ∀ᶠ w in 𝓝 z, chartFibreFDeriv Φ w 0 (ξ w) =
      chartBaseFDeriv Φ w 0 (1, 0) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    rw [hV w hw 0 h0, hB w hw 0 h0, hTubeDeriv w]
    let di : Target → Fibre →L[ℝ] Ambient :=
      fun y ↦ mfderiv Model 𝓘(ℝ, Ambient) incl y
    change di (C.tube.tube (w, 0)) ((C.tube.tube_frame w 0 h0).symm (ξ w)) =
      di (C.tube.tube (w, 0)) (mfderiv 𝓘(ℝ, Point) Model (stripMap v.map) w (1, 0))
    rw [g.tube_frame_zero w (ξ w) h0]
    change di _ (g.ambientFrame.frame (stripParameter w.1, chordParameter w.2)
      (cobordismFixedBoundary_longitudinalField v.map g.ambientFrame.frame w)) = _
    rw [cobordismFixedBoundary_longitudinalField_eq_open v.map g.ambientFrame.frame hw,
      ContinuousLinearEquiv.apply_symm_apply]
  have hSol : ∀ᶠ w in 𝓝 z, spatialChartPerturbedCRResidual Φ
      (fun y a ↦ J (y.2, a)) (fun y a ↦ X (y.2, a)) (1, 0) (0, 1) w 0 = 0 := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    change chartBaseFDeriv Φ w 0 (1, 0) +
      J (w.2, Φ (w, 0)) (chartBaseFDeriv Φ w 0 (0, 1) - X (w.2, Φ (w, 0))) = 0
    rw [hB w hw 0 h0, hB w hw 0 h0, hPhysical w (Ioo_subset_Icc_self hw) 0 h0,
      hXNative, ← map_sub, hJNative, ← map_add]
    let di : Target → Fibre →L[ℝ] Ambient :=
      fun y ↦ mfderiv Model 𝓘(ℝ, Ambient) incl y
    let Js : Target → Fibre →L[ℝ] Fibre :=
      fun y ↦ K.complexStructure.tangentEndomorphism (w, y)
    let Xs : Target → Fibre :=
      fun y ↦ form.hamiltonianVectorField (fun q ↦ K.hamiltonian (w, q)) y
    change di (C.tube.tube (w, 0))
      (mfderiv 𝓘(ℝ, Point) Model (fun q ↦ C.tube.tube (q, 0)) w (1, 0) +
        Js (C.tube.tube (w, 0))
          (mfderiv 𝓘(ℝ, Point) Model (fun q ↦ C.tube.tube (q, 0)) w (0, 1) -
            Xs (C.tube.tube (w, 0)))) = 0
    rw [hTubeDeriv, hc]
    have he : mfderiv 𝓘(ℝ, Point) Model (stripMap v.map) w (1, 0) +
        Js (stripMap v.map w)
          (mfderiv 𝓘(ℝ, Point) Model (stripMap v.map) w (0, 1) -
            Xs (stripMap v.map w)) = 0 := v.equation w hw
    rw [he, map_zero]
  have hPrincipal (a : Fibre) :
      C.tube.continuationPrincipalInFrame K z 0 a =
        R (z, 0) (J (z.2, Φ (z, 0)) (chartFibreFDeriv Φ z 0 a)) := by
    simp only [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left h0,
      ContinuousLinearMap.comp_apply]
    rw [hV z hz 0 h0, hPhysical z (Ioo_subset_Icc_self hz) 0 h0,
      hJNative, hRead z (Ioo_subset_Icc_self hz) 0 h0]
  have hResidual (x : Fibre) (hx : x ∈ ball 0 C.tube.radius) :
      C.tube.continuationZerothResidualInFrame K z x =
        R (z, x) (spatialChartPerturbedCRResidual Φ
          (fun y a ↦ J (y.2, a)) (fun y a ↦ X (y.2, a)) (1, 0) (0, 1) z x) := by
    simp only [SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hx]
    change _ = R (z, x) (chartBaseFDeriv Φ z x (1, 0) +
      J (z.2, Φ (z, x)) (chartBaseFDeriv Φ z x (0, 1) - X (z.2, Φ (z, x))))
    rw [hB z hz x hx, hB z hz x hx, hPhysical z (Ioo_subset_Icc_self hz) x hx,
      hXNative, ← map_sub, hJNative, ← map_add,
      hRead z (Ioo_subset_Icc_self hz) x hx]
  have hResidualGerm : C.tube.continuationZerothResidualInFrame K z =ᶠ[𝓝 (0 : Fibre)]
      fun x ↦ R (z, x) (spatialChartPerturbedCRResidual Φ
        (fun y a ↦ J (y.2, a)) (fun y a ↦ X (y.2, a)) (1, 0) (0, 1) z x) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with x hx
    exact hResidual x hx
  have hKernel := spatialChartPerturbedCR_translation_eq_zero
    ((hΦ z hz 0).of_le (by simp)) hJAt hXAt hR hξ hInv hVel hSol
  change fderivWithin ℝ ξ Floer.closedStrip z (1, 0) +
    C.tube.continuationPrincipalInFrame K z 0 (fderivWithin ℝ ξ Floer.closedStrip z (0, 1)) +
    fderiv ℝ (C.tube.continuationZerothResidualInFrame K z) 0 (ξ z) = 0
  rw [fderivWithin_of_mem_nhds (hn z hz), hPrincipal, hResidualGerm.fderiv_eq]
  exact hKernel

end ActualReadout

section OriginalPacket

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B H : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {L₀ L₁ : Set (Dart Edge → UnitSphere)}
  {input output : HamiltonianChord H L₀ L₁}
  {v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}

local notation "Fibre" => Dart Edge → R²
local notation "Model" => sphereProductModel (Dart Edge)

/-- The physical translation is a nonzero kernel vector of the literal
linearization of the supplied P. No independently selected coefficient
or inverse is substituted, and the full Hamiltonian derivative survives
until the differentiated physical equation makes the result zero. -/
theorem RetainedCompactSectionConstruction.exists_actualWeightedTranslationKernel
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ v δ)
    (g : FixedSphereProductReadoutGeometry P.reference)
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData H)
    (u : Strip H input output) (hPhysical : v.map = u.map)
    (hu : u.Nonstationary) (hEnd : ContinuationStripFullEndJets v δ) :
    ∃ (orbit : StripW1p δ P.reference.planes 4)
      (slice : StripW1p δ P.reference.planes 4 →L[ℝ] ℝ),
      (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip]
        stripJet δ (fun z ↦
          (g.ambientFrame.frame (stripParameter z.1, chordParameter z.2)).symm
            (mfderiv 𝓘(ℝ, Point) Model (stripMap v.map) z (1, 0))) ∧
      orbit ≠ 0 ∧ slice orbit = 1 ∧ P.linearization orbit = 0 := by
  obtain ⟨orbit, slice, hRaw, hnonzero, hSlice⟩ :=
    g.exists_weightedPhysicalTranslation u hPhysical hu hEnd
  refine ⟨orbit, slice, hRaw, hnonzero, hSlice, ?_⟩
  let ξ := cobordismFixedBoundary_longitudinalField v.map g.ambientFrame.frame
  let w (z : Point) : Fibre :=
    (g.ambientFrame.frame (stripParameter z.1, chordParameter z.2)).symm
      (mfderiv 𝓘(ℝ, Point) Model (stripMap v.map) z (1, 0))
  have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hRawξ : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip] stripJet δ ξ := by
    filter_upwards [hRaw, ae_restrict_mem hopen.measurableSet] with z hz hs
    have he : w =ᶠ[𝓝 z] ξ := by
      filter_upwards [hopen.mem_nhds hs] with q hq
      exact (cobordismFixedBoundary_longitudinalField_eq_open
        v.map g.ambientFrame.frame hq).symm
    rw [hz]
    change stripJet δ w z = stripJet δ ξ z
    rw [stripJet, stripJet, he.self_of_nhds, he.fderivWithin_eq_of_nhds]
  obtain ⟨_, _, _, _, _, hNative, _, _, _, _⟩ := P.nativeSection
  apply Lp.ext
  filter_upwards [hNative orbit, hRawξ, ae_restrict_mem hopen.measurableSet,
    Lp.coeFn_zero Fibre 4 μStrip] with z hz hj hs hzero
  rw [hz, hj, hzero]
  let ρ := Real.exp (δ * |z.1|)
  change ρ • fderivWithin ℝ ξ Floer.closedStrip z (1, 0) +
    P.reference.tube.continuationPrincipalInFrame
      (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z 0
        (ρ • fderivWithin ℝ ξ Floer.closedStrip z (0, 1)) +
    fderiv ℝ (P.reference.tube.continuationZerothResidualInFrame
      (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z) 0 (ρ • ξ z) = 0
  have hK := g.actualLongitudinal_kernel_eq_zero
    (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate hData hs
  rw [map_smul, map_smul, ← smul_add, ← smul_add, hK, smul_zero]

end OriginalPacket

end JainFirst.Pairwise.NativeRelativeContinuationSection
