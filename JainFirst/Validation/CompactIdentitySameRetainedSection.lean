module

public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Bridge
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius
public import JainFirst.Pairwise.CobordismFixedBoundaryVerticalFrameBounds
public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
import all JainFirst.Native.BlockC2Geometry

/-! First private gate for compact identity-face regularity. The section whose
derivative is proved onto is the supplied original P, not the auxiliary local
realization of its reference slice. The auxiliary chart only restricts radius.
The all-strip endpoint regularity donor is separate. Compiler not run. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactIdentityFace

open JainFirst.Pairwise
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Native.StripAnalysis
  Pairwise.NativeSelectedContinuationSection
  JainFirst.Native.Slice.Block (closedStrip_subset_closure)
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.RelativeIdentityRegularity Unconditional.StageGluing.BaseCorrection.Onto

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 10000000

local instance compactIdentityFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval

private local instance compactIdentityStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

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
  {L₀ L₁ : Set Target}
  {input output : HamiltonianChord A L₀ L₁}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}

/-- Exact ordinary readout at zero neck. Nothing in the physical strip, its
two complete chords, or the Hamiltonian term is changed. -/
def compactIdentityStrip
    (hL₀ : range ⇑j₀ = L₀) (hL₁ : range ⇑j₁ = L₁)
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val) :
    Strip A input output where
  map := u.map
  atOutput := u.atOutput
  atInput := u.atInput
  atLower := fun s ↦ hL₀ ▸ u.atLower s
  atUpper := fun s ↦ hL₁ ▸ u.atUpper s
  smooth := u.smooth
  equation z hz := by
    change stripResidual A u.map z = 0
    rw [← identity_residual, ← selectedCompactRelativeData_identity Qf Qr bf br c]
    exact u.equation z hz
  finiteEnergy := by
    simpa only [selectedCompactRelativeData_identity, identity_density] using u.finiteEnergy

local notation "Lower" => cobordismFixedBoundary_embeddingBrane j₀
local notation "Upper" => cobordismFixedBoundary_embeddingBrane j₁
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- The exact retained jet and coefficients at zero neck already define an
ordinary realized spatial chart after restriction of the one local radius.
Surjectivity transfers from the same physical strip at the same weight by
the checked full-Hamiltonian chart-independence theorem. -/
theorem compactIdentity_derivative_surjective
    (hL₀ : range ⇑j₀ = L₀) (hL₁ : range ⇑j₁ = L₁)
    (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u δ)
    (K : FixedSphereProductReadoutGeometry P.reference)
    (hδ : 0 < δ) (hFred : P.linearization.IsFredholm)
    (hReg : ActualStripStateRegular Lower Upper δ (compactIdentityStrip hL₀ hL₁ u)) :
    Surjective (fderiv ℝ (fun b : StripW1p δ P.reference.planes 4 ↦
      P.sectionMap (b, (0,c))) 0) := by
  let S := P.reference.tube
  let bg := P.reference.background
  let U := P.reference.backgroundDomain
  let hU := P.reference.backgroundDomain_open
  let G := fun x : CompactReadoutJet D × Fibre ↦ P.principal ((0,c), x)
  let F := fun x : CompactReadoutJet D × Fibre ↦ P.zeroth ((0,c), x)
  have hG := contDiffOn_coeff_freeze (0,c) P.principal_smooth
  have hF := contDiffOn_coeff_freeze (0,c) P.zeroth_smooth
  have hBg : bg ∈ boundedCompositionDomain U := P.reference.background_mem
  obtain ⟨_, _, _, hState, _, _, _, hCore, _, _⟩ := P.nativeSection
  have hCentre : (0,c) ∈ compactNeckNeighborhood 0 :=
    mem_of_mem_nhds (compactNeckNeighborhood_mem_nhds (0,c))
  have hBase : ∀ z ∈ Floer.closedStrip, F (bg z, 0) = 0 := by
    have he : EqOn (fun z ↦ F (bg z, 0)) (fun _ ↦ 0) Floer.openStrip := by
      intro z hz
      change P.zeroth ((0,c), bg z, 0) = 0
      have hres : continuationNativeResidual (selectedCompactRelativeData Qf Qr bf br 0 c)
          (S.map 0) z = 0 := by
        rw [P.reference.map_zero]
        exact u.equation z hz
      rw [P.zeroth_native (0,c) hCentre z hz 0 (mem_ball_self S.radius_pos),
        S.continuationZerothResidualInFrame_eq_framed_origin _ hz, hres, _root_.map_zero]
    have hc : ContinuousOn (fun z ↦ F (bg z, 0)) Floer.closedStrip :=
      hF.continuousOn.comp (bg.continuous.continuousOn.prodMk continuousOn_const)
        (fun z _ ↦ ⟨hBg (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩)
    exact he.of_subset_closure hc continuousOn_const
      (fun _ hz ↦ Ioo_subset_Icc_self hz) closedStrip_subset_closure
  have hiNorm (x : Target) (v : TangentSpace Model x) :
      ‖mvfderiv Model incl x v‖ = ‖tangentSpaceCastModel Model x v‖ := by
    have hi : ⇑(incl) = sphereProductInclusion D := by
      rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
    rw [hi]
    exact norm_mvfderiv_sphereProductInclusion D x v
  obtain ⟨r, hr, hrS, C, hC, hNorm⟩ :=
    K.physicalCompactTube.exists_uniform_weightedFrameNorm hiNorm S K.tube_compact_eq
  let T := S.shrink r hr hrS
  have hGT := hG.mono (prod_mono (Subset.refl U) (ball_subset_ball hrS))
  have hFT := hF.mono (prod_mono (Subset.refl U) (ball_subset_ball hrS))
  have hMap (x : StripW1p δ P.reference.planes 4) (hx : x ∈ T.region) :
      T.map x = S.map x := S.shrink_map r hr hrS hx
  have hFrame (x : StripW1p δ P.reference.planes 4) (hx : x ∈ T.region)
      (z : Point) (hz : z ∈ Floer.closedStrip) :
      (T.frame x z : Fibre ≃L[ℝ] Fibre) = S.frame x z :=
    S.shrink_frame r hr hrS hx hz
  have hLin : T.spatialLinearization bg U hU G F hGT hFT = P.linearization := by
    ext1 x
    apply Lp.ext
    exact (T.spatialLinearization_ae bg U hU G F hGT hFT hBg x).trans
      (S.spatialLinearization_ae bg U hU G F hG hF hBg x).symm
  have hOrd : ∀ x ∈ T.core, (T.spatialSection bg U hU G F hGT hFT x : Point → Fibre)
      =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • T.frame x z
        (stripResidual A (T.map x) z) := by
    intro x hx
    have hxR := T.core_subset_region hx
    have hxS : x ∈ S.core := (S.shrink_core_iff r hr hrS hxR).1 hx
    obtain ⟨ξ,hξ,hjet⟩ := T.core_realized hx
    have hsh := T.spatialSection_smoothCore bg U hU G F hGT hFT hBg hBase ξ x hxR hξ hjet
    have hor := S.spatialSection_smoothCore bg U hU G F hG hF hBg hBase ξ x
      (S.core_subset_region hxS) hξ hjet
    have href := S.spatialRelativeSection_reference bg U hU (0,c)
      P.principal P.zeroth P.principal_smooth P.zeroth_smooth (|(0 : ℝ)| + 2) hBg x
      (S.core_subset_region hxS)
    have hsame : P.sectionMap (x,(0,c)) = S.spatialSection bg U hU G F hG hF x := href
    have hcore := (hCore x hxS (0,c) hCentre).2
    rw [hsame] at hcore
    filter_upwards [hsh, hor, hcore,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hsh hor hc hz
    have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
    rw [hsh, ← hor, hc, selectedCompactRelativeData_identity, identity_residual,
      hFrame x hxR z hzC, hMap x hxR]
  have hReal :=
    T.spatialSectionChart_realized_of_residual bg U hU G F hGT hFT A input output
      Lower Upper hL₀ hL₁ hδ hBg hOrd
      (fun x hx s v ↦ by
        have hrx := T.core_subset_region hx
        rw [hFrame x hrx (s,0) ⟨le_rfl, zero_le_one⟩, hMap x hrx]
        exact P.reference.lower_tangent x (S.shrink_core_iff r hr hrS hrx).1 hx s v)
      (fun x hx s v ↦ by
        have hrx := T.core_subset_region hx
        rw [hFrame x hrx (s,1) ⟨zero_le_one, le_rfl⟩, hMap x hrx]
        exact P.reference.upper_tangent x (S.shrink_core_iff r hr hrS hrx).1 hx s v)
      (show ∃ C > 0, ∀ x ∈ T.region, ∀ z ∈ Floer.closedStrip, ∀ v,
          ‖T.frame x z v‖ ≤ C * ‖tangentSpaceCastModel Model (stripMap (T.map x) z) v‖ ∧
          ‖tangentSpaceCastModel Model (stripMap (T.map x) z) v‖ ≤ C * ‖T.frame x z v‖ by
        refine ⟨C,hC,?_⟩
        intro x hx z hz v
        have hVal : S.fullBoundedValue x ∈ ball 0 r := by
          rw [mem_ball_zero_iff, S.norm_fullBoundedValue]
          exact hx
        rw [hFrame x hx z hz, hMap x hx]
        exact hNorm x hVal z hz v)
  have hDerivative :=
    (T.spatialSection_hasFDerivAt_zero bg U hU G F hGT hFT hBg).fderiv
  have hFredOrd : (fderiv ℝ (T.spatialSection bg U hU G F hGT hFT) 0).IsFredholm := by
    rw [hDerivative, hLin]
    exact hFred
  let J := roundSpatialAmbientStructure D A.complexStructure
  have hJ (t : ℝ) (x : Target) : ContDiffAt ℝ 1 J (t, sphereProductInclusion D x) := by
    exact ((contDiffOn_roundSpatialAmbientStructure D A.complexStructure).contDiffAt
      ((isOpen_univ.prod (sphereProductAmbientOpen D).isOpen).mem_nhds
        ⟨mem_univ t, sphereProductInclusion_mem_ambientOpen D x⟩)).of_le (by exact_mod_cast le_top)
  let X₀ := continuationSpatialAmbientHamiltonian (form := Form)
    (sphereProductInclusion D) (sphereProductNormalize D) (ContinuationData.ofStripData A).hamiltonian
  let X := fun y : ℝ × Ambient ↦ X₀ ((0,y.1),y.2)
  have hX (t : ℝ) (x : Target) : X (t, sphereProductInclusion D x) =
      mfderiv Model 𝓘(ℝ, Ambient) (sphereProductInclusion D) x
        (Form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t,y)) x) := by
    exact continuationSpatialAmbientHamiltonian_apply_inclusion
      (sphereProductInclusion D) (sphereProductNormalize D) (ContinuationData.ofStripData A).hamiltonian
      (sphereProductNormalize_inclusion D) (0,t) x
  have hXs (t : ℝ) (x : Target) : ContDiffAt ℝ 1 X (t, sphereProductInclusion D x) := by
    have h0 : ContDiffAt ℝ 1 X₀ ((0,t), sphereProductInclusion D x) :=
      ((contDiffOn_continuationSpatialAmbientHamiltonian
      (sphereProductInclusion D) (sphereProductNormalize D) (sphereProductForm_isSymplectic D).isNondegenerate
      (sphereProductInclusion_contMDiff D) (contMDiffOn_sphereProductNormalize D)
      (ContinuationData.ofStripData A).hamiltonian).contDiffAt
      ((isOpen_univ.prod (sphereProductAmbientOpen D).isOpen).mem_nhds
        ⟨mem_univ ((0 : ℝ),t), sphereProductInclusion_mem_ambientOpen D x⟩)).of_le (by exact_mod_cast le_top)
    exact h0.comp _ (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd :
      ContDiff ℝ 1 (fun y : ℝ × Ambient ↦ (((0 : ℝ),y.1),y.2))).contDiffAt)
  have hOnto := spatialChartIndependenceH A (sphereProductInclusion D)
    (sphereProductInclusion_contMDiff D) (norm_mvfderiv_sphereProductInclusion D)
    J (roundSpatialAmbientStructure_apply_inclusion D A.complexStructure) hJ X hX hXs
    Lower Upper (compactIdentityStrip hL₀ hL₁ u) hReg T bg U hU G F hGT hFT hReal
    ((S.shrink_map_zero r hr hrS).trans P.reference.map_zero) hFredOrd
  rw [hDerivative, hLin] at hOnto
  rw [hState.fderiv]
  exact hOnto

end JainFirst.Unconditional.CompactIdentityFace
