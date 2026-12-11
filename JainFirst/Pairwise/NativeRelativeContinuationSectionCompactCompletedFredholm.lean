module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactSignedFrame
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompletedFredholm
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmPointwiseTrace
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Floer.StripDomain

/-!
# Fredholm reduction for the literal retained compact linearization

The packet's native principal equality on the closed strip is proved
from its same retained readout. Its actual side planes are Lagrangian
because the retained tangent readbacks hold at the literal zero core
state and the original boundary embeddings are Lagrangian.

The existing signed-end and compact-core engine then acts on the exact
jet operator already proved equal to P.linearization. No closed range,
finite kernel, invertibility, operator equality, regularity, surjectivity
or independently selected chart is an assumption.

The displayed end profiles, trace projections and normalized attachments
remain geometric inputs to be assembled from the same certified C.
This source is uncompiled research and does not close the paper action.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData NativeSelectedContinuationSection
  NativeSelectedContinuationFredholm
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 11000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" positive => ite (positive = true) (atTop : Filter ℝ) atBot
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

private local instance compactFredholmStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

-- Bind the canonical product and continuous-linear-map structures of the
-- existing finite first jet. No additional structure or analytic input is assumed.
private local instance compactCompletedJetNormedSpace
    (index : Type) [Fintype index] : NormedSpace ℝ (CompactReadoutJet index) := by
  let _ : NormedSpace ℝ (CompactReadoutFeature index) := by
    unfold CompactReadoutFeature CobordismFixedBoundaryFeatures
    infer_instance
  let _ : SMulCommClass ℝ ℝ (CompactReadoutFeature index) :=
    smulCommClass_self ℝ (CompactReadoutFeature index)
  let _ : Module ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.module
  let _ : NormedSpace ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.toNormedSpace
  exact Prod.normedSpace

private local instance compactCompletedJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

local notation "Fibre" => Dart Edge → R²
local notation "Jet" => CompactReadoutJet (Dart Edge)

local notation "Ambient" => Dart Edge → Vec3
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)
local notation "Endo" => Fibre →L[ℝ] Fibre

namespace RetainedCompactSectionConstruction

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The actual closed-strip principal is derived from the original
readout and dense open-strip native identity, including both edges. -/
theorem statePrincipal_eq_native_on_closedStrip
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ) :
    ∀ z ∈ Floer.closedStrip, P.statePrincipal z =
      P.reference.tube.continuationPrincipalInFrame
        (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z 0 := by
  let C := P.reference
  let S := C.tube
  let D := selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2
  let x (z : Point) := S.tube (z, 0)
  let V (z : Point) := vertical C.readout (C.feature z, 0)
  have hV : ContDiffOn ℝ ∞ V Floer.closedStrip :=
    (contDiff_vertical C.readout C.readout_smooth).comp_contDiffOn
      (C.feature_smooth.prodMk contDiffOn_const)
  have hIn (z : Point) (hz : z ∈ Floer.closedStrip) : Injective (V z) := by
    have hMem : (C.background z, (0 : Fibre)) ∈
        C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius :=
      ⟨C.background_mem (subset_closure (mem_range_self z)),
        mem_ball_self S.radius_pos⟩
    have h := (C.coefficientDomain hMem).1
    rw [C.background_jet z hz] at h
    exact h
  let Ja := continuationSpatialAmbientStructure incl C.normalize D.complexStructure
  have hJa : ContDiffOn ℝ ∞ Ja (univ ×ˢ C.ambientDomain) :=
    contDiffOn_continuationSpatialAmbientStructure incl C.normalize D.complexStructure
      C.ambientDomain_open (incl).contMDiff C.normalize_smooth
  let X0 (z : Point) := C.readout (C.feature z, 0)
  have hX0 : ContDiffOn ℝ ∞ X0 Floer.closedStrip :=
    C.readout_smooth.comp_contDiffOn (C.feature_smooth.prodMk contDiffOn_const)
  have hJ0 : ContDiffOn ℝ ∞ (fun z : Point ↦ Ja (z, X0 z)) Floer.closedStrip :=
    hJa.comp (contDiffOn_id.prodMk hX0)
      (fun z hz ↦ ⟨mem_univ _, by
        change C.readout (C.feature z, 0) ∈ C.ambientDomain
        rw [C.readout_eq z hz 0 (mem_ball_self S.radius_pos)]
        exact C.inclusion_mem (mem_univ _)⟩)
  let Φ (z : Point) :=
    (cobordismFixedBoundary_smoothLeftInverse (V z)).comp ((Ja (z, X0 z)).comp (V z))
  have hΦ : ContDiffOn ℝ ∞ Φ Floer.closedStrip :=
    (contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV hIn).clm_comp
      (hJ0.clm_comp hV)
  have hEqual (z : Point) (hz : z ∈ Floer.closedStrip) :
      Φ z = S.continuationPrincipalInFrame D z 0 := by
    let h0 : (0 : Fibre) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
    let e := S.tube_frame z 0 h0
    let di := mfderiv (sphereProductModel (Dart Edge)) 𝓘(ℝ, Ambient) incl (x z)
    have hV' (v : Fibre) : V z v = di (e.symm v) :=
      vertical_matches_frame C.readout S incl (incl).contMDiff C.feature
        C.readout_smooth C.readout_eq hz h0 v
    have hl (v : TangentSpace (sphereProductModel (Dart Edge)) (x z)) :
        cobordismFixedBoundary_smoothLeftInverse (V z) (di v) = e v :=
      inverse_matches_frame C.readout S incl (incl).contMDiff C.feature
        C.readout_smooth C.readout_eq hz h0 (hIn z hz) v
    have hJa' (v : TangentSpace (sphereProductModel (Dart Edge)) (x z)) :
        Ja (z, incl (x z)) (di v) =
          di (D.complexStructure.tangentEndomorphism (z, x z) v) :=
      continuationSpatialAmbientStructure_apply_inclusion incl C.normalize D.complexStructure
        C.ambientDomain_open (incl).contMDiff C.normalize_smooth C.inclusion_mem
        C.normalize_leftInverse z (x z) v
    have hx : X0 z = incl (x z) := C.readout_eq z hz 0 h0
    apply ContinuousLinearMap.ext
    intro v
    simp only [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left h0]
    change cobordismFixedBoundary_smoothLeftInverse (V z) (Ja (z, X0 z) (V z v)) =
      e (D.complexStructure.tangentEndomorphism (z, x z) (e.symm v))
    rw [hx, hV', hJa', hl]
  have hp₀ : p₀ ∈ compactNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (compactNeckNeighborhood_mem_nhds p₀)
  have hOpen : EqOn P.statePrincipal Φ Floer.openStrip := by
    intro z hz
    exact (P.principal_native p₀ hp₀ z hz 0 (mem_ball_self S.radius_pos)).trans
      (hEqual z (Ioo_subset_Icc_self hz)).symm
  have hDense : Floer.closedStrip ⊆ closure Floer.openStrip := by
    have h₀ : Floer.openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by ext z; simp [Floer.openStrip]
    have h₁ : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext z; simp [Floer.closedStrip]
    rw [h₀, closure_prod_eq, closure_univ, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), h₁]
  have hClosed : EqOn P.statePrincipal Φ Floer.closedStrip :=
    hOpen.of_subset_closure P.statePrincipal_smooth.continuousOn hΦ.continuousOn
      (fun _ hz ↦ Ioo_subset_Icc_self hz) hDense
  exact fun z hz ↦ (hClosed hz).trans (hEqual z hz)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The retained tangent identities at the literal zero state identify
the actual boundary planes with the original Lagrangian embeddings. -/
theorem actualTrace_isLagrangian
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    (hj₀ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₀ j₀)
    (hj₁ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₁ j₁) :
    ∀ b s, (continuationActualForm P.reference.tube
      (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate
      (s, if b = true then (1 : ℝ) else 0)).IsLagrangian (P.reference.planes b s) := by
  let C := P.reference
  let S := C.tube
  let hω := (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate
  have h0 : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one (by simp)
  have h1 : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one (by simp)
  intro b s
  cases b
  · have hAt : stripMap (S.map 0) (s, 0) ∈
        (cobordismFixedBoundary_embeddingBrane j₀).support := by
      change S.map 0 (stripParameter s, chordParameter 0) ∈ range j₀
      rw [h0]
      exact (C.sides 0 S.zero_mem_region s).1
    exact continuationActualForm_trace_of_selectedSide S hω
      (cobordismFixedBoundary_embeddingBrane j₀) hj₀ false s hAt
      (C.lower_tangent 0 S.zero_mem_core s)
  · have hAt : stripMap (S.map 0) (s, 1) ∈
        (cobordismFixedBoundary_embeddingBrane j₁).support := by
      change S.map 0 (stripParameter s, chordParameter 1) ∈ range j₁
      rw [h1]
      exact (C.sides 0 S.zero_mem_region s).2
    exact continuationActualForm_trace_of_selectedSide S hω
      (cobordismFixedBoundary_embeddingBrane j₁) hj₁ true s hAt
      (C.upper_tangent 0 S.zero_mem_core s)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The original generic Fredholm engine acts on the exact retained
linearization. Its principal and Lagrangian trace inputs are derived
above, while every displayed end input still refers to this same P. -/
theorem linearization_isFredholm_of_normalizedEnds
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    (hj₀ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₀ j₀)
    (hj₁ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₁ j₁)
    (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 < r)
    (β : Bool → ℝ → Jet) (hβ : ∀ p, ContDiffOn ℝ ∞ (β p) Width)
    (hTail : ∀ p, ∃ B ≥ 0, ∀ᶠ s in tail p, ∀ t ∈ Width,
      ‖P.reference.background (s, t) - β p t‖ ≤ B * Real.exp (-r * |s|))
    (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Bool → Endo)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hP : ∀ b s, (Proj b s).range = P.reference.planes b s)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ p b v, ProjEnd p b (ProjEnd p b v) = ProjEnd p b v)
    (hRate : ∀ p b, ∃ A > (0 : ℝ), ∀ᶠ s in tail p,
      ‖Proj b s - ProjEnd p b‖ + ‖deriv (Proj b) s‖ ≤ A * Real.exp (-r * |s|))
    (hEnd : ∀ p, NormalizedEndAttachment δ (ProjEnd p false).range (ProjEnd p true).range
      (fun t ↦ P.principal (p₀, β p t, 0))
      (fun t ↦ fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, β p t, x)) 0)) :
    P.linearization.IsFredholm := by
  classical
  let S := P.reference.tube
  let D := selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2
  let hω := (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate
  let J := continuationActualPrincipal S D
  let σ := continuationActualForm S hω
  let Jp := stripAlmostComplexPrincipal J
  have hJp (z : Point) (hz : z ∈ Floer.closedStrip) : P.statePrincipal z = Jp z :=
    P.statePrincipal_eq_native_on_closedStrip z hz
  have hJs : ContDiffOn ℝ ∞ Jp Floer.closedStrip :=
    P.statePrincipal_smooth.congr (fun z hz ↦ (hJp z hz).symm)
  have hComp (z : Point) : (σ z).Compatible (J z) :=
    continuationActualPrincipal_compatible S D hω z
  have hLag := P.actualTrace_isLagrangian hj₀ hj₁
  have hF (p : Bool) :
      ∃ F : SignedContinuationTimeEndFrame p (if p then δ else -δ) r
          P.reference.planes P.statePrincipal,
        ∃ B ≥ (0 : ℝ), ∀ z ∈
            ({z | F.depth < signedStripTailLength (!p) z} ∩ Floer.openStrip),
          ‖stripFibreCRCorrection F.intoModel F.principal P.statePotential F.potential z‖ ≤
            B * Real.exp (-r * |z.1|) ∧
          ‖stripFibreCRCorrection F.outOfModel P.statePrincipal F.potential P.statePotential z‖ ≤
            B * Real.exp (-r * |z.1|) := by
    obtain ⟨B, hB, hT⟩ := hTail p
    exact P.exists_actualSignedEndFrame_of_normalizedEnd hδ p hr (β p) (hβ p) hB hT
      Proj (ProjEnd p) hProj hP hPi (hQi p) (hRate p) (hEnd p)
  choose F hCov using hF
  obtain ⟨c, hCore⟩ := exists_continuation_coreModel_of_one_actual_plane (σ (0, 0)) (J (0, 0))
    (P.reference.planes false 0) (hComp (0, 0)) (hLag false 0)
  obtain ⟨M, hM, hLit⟩ := P.exists_exactStateOperator
  obtain ⟨Jmax, Zmax, hJm, hZm, hBounds⟩ := P.exists_stateCoefficient_bound
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hJR : ∀ᵐ z ∂ν, P.statePrincipal z = Jp z := by
    filter_upwards [ae_restrict_mem hOpen.measurableSet] with z hz
    exact hJp z (Ioo_subset_Icc_self hz)
  have hSymbol : ∀ᵐ z ∂ν, ∀ q : Fibre × Fibre × Fibre,
      M z q = q.2.1 + Jp z q.2.2 + P.statePotential z q.1 := by
    filter_upwards [hM, hJR] with z h hz q
    rw [← hz]
    exact h q
  let F' (p : Bool) := (F p).retargetPrincipalOnClosed hJp
  have hCov' (p : Bool) : ∃ B ≥ (0 : ℝ), ∀ z ∈
      ({z | (F' p).depth < signedStripTailLength (!p) z} ∩ Floer.openStrip),
      ‖stripFibreCRCorrection (F' p).intoModel (F' p).principal P.statePotential (F' p).potential z‖ ≤
        B * Real.exp (-r * |z.1|) ∧
      ‖stripFibreCRCorrection (F' p).outOfModel Jp (F' p).potential P.statePotential z‖ ≤
        B * Real.exp (-r * |z.1|) := by
    obtain ⟨B, hB, h⟩ := hCov p
    refine ⟨B, hB, fun z hz ↦ ?_⟩
    have he := h z hz
    change ‖stripFibreCRCorrection (F p).intoModel (F p).principal P.statePotential (F p).potential z‖ ≤
        B * Real.exp (-r * |z.1|) ∧
      ‖stripFibreCRCorrection (F p).outOfModel Jp (F p).potential P.statePotential z‖ ≤
        B * Real.exp (-r * |z.1|)
    have H := hJp z (Ioo_subset_Icc_self hz.2)
    exact ⟨he.1, by simpa only [stripFibreCRCorrection, H] using he.2⟩
  have hPrincipalBound (z : Point) (hz : z ∈ Floer.openStrip) : ‖Jp z‖ ≤ Jmax := by
    rw [← hJp z (Ioo_subset_Icc_self hz)]
    exact (hBounds z).1
  rw [← hLit]
  exact continuation_isFredholm_of_exactSignedFrames δ hδ c σ P.reference.planes J
    P.statePotential hJs (fun z _ ↦ hComp z) hLag Proj hProj hP M hSymbol
    ⟨Jmax, hJm, hPrincipalBound⟩
    P.statePotential_smooth.continuousOn ⟨Zmax, hZm, fun z _ ↦ (hBounds z).2⟩
    hr F' hCov' hCore

end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection
