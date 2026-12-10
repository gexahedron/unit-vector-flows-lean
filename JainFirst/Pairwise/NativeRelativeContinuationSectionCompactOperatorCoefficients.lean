module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
public import JainFirst.Native.StripAnalysis.CRCoefficientCore
public import JainFirst.Native.StripAnalysis.JetOperatorCore
import all JainFirst.Native.BlockF2TraceBound

/-!
# The literal compact packet as an exact weighted state operator

The principal and potential are read directly from the one retained
G/F pair at p₀, the actual background, and zero displacement. Smoothness
and boundedness follow from the original finite readout. The completed
linearization is proved equal to the generic weighted jet operator with
these coefficients; no operator equality is assumed.

Only the existing finite-readout and generic jet-operator arguments are
reused. No admissible cap-one family, new parameter choice, end model,
spectral conclusion, or Fredholm premise is inserted. This source is
uncompiled research outside the accepted implementation manifest.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

private local instance compactOperatorStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

-- Bind the canonical product and continuous-linear-map structures of the
-- existing finite first jet. No additional structure or analytic input is assumed.
private local instance compactOperatorJetNormedSpace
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

-- Expose the very same scalar structures directly for continuous-linear-map
-- constructors, which synthesize Module before using NormedSpace.
private local instance compactOperatorJetModule
    (index : Type) [Fintype index] : Module ℝ (CompactReadoutJet index) :=
  (compactOperatorJetNormedSpace index).toModule

private local instance compactOperatorJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

private local instance compactOperatorJetFibreModule
    (index : Type) [Fintype index] :
    Module ℝ (CompactReadoutJet index × (index → R²)) :=
  (compactOperatorJetFibreNormedSpace index).toModule

-- Use the standard operator norm on the same concrete inclusion space.
private local instance compactOperatorInrNormedAddCommGroup
    (index : Type) [Fintype index] :
    NormedAddCommGroup
      ((index → R²) →L[ℝ] (CompactReadoutJet index × (index → R²))) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := index → R²)
    (F := CompactReadoutJet index × (index → R²)) (σ₁₂ := RingHom.id ℝ)

private local instance compactOperatorInrNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ
      ((index → R²) →L[ℝ] (CompactReadoutJet index × (index → R²))) := by
  let _ : SMulCommClass ℝ ℝ (CompactReadoutJet index × (index → R²)) :=
    smulCommClass_self ℝ (CompactReadoutJet index × (index → R²))
  exact ContinuousLinearMap.toNormedSpace
    (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := index → R²)
    (F := CompactReadoutJet index × (index → R²)) (σ₁₂ := RingHom.id ℝ)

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

namespace RetainedCompactSectionConstruction

variable (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The retained background is the full first jet on the original closed
strip; hence its smoothness follows from the retained feature identity. -/
theorem stateBackground_smooth :
    ContDiffOn ℝ ∞ (fun z ↦ P.reference.background z) Floer.closedStrip :=
  (P.reference.feature_smooth.prodMk
    (P.reference.feature_smooth.fderivWithin (m := ∞) uniqueDiffOn_closedStrip
      (by simp))).congr (fun z hz ↦ P.reference.background_jet z hz)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
def statePrincipal (z : Point) : Fibre →L[ℝ] Fibre :=
  P.principal (p₀, P.reference.background z, 0)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
def statePotential (z : Point) : Fibre →L[ℝ] Fibre :=
  fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, P.reference.background z, x)) 0

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem statePrincipal_smooth : ContDiffOn ℝ ∞ P.statePrincipal Floer.closedStrip :=
  P.principal_smooth.comp
    (contDiffOn_const.prodMk (P.stateBackground_smooth.prodMk contDiffOn_const))
    (fun z _ ↦ ⟨mem_univ _, P.reference.background_mem (subset_closure (mem_range_self z)), mem_ball_self P.reference.tube.radius_pos⟩)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
set_option pp.rawOnError true in
theorem statePotential_readout (z : Point) :
    P.statePotential z = (fderiv ℝ (fun p : Jet × Fibre ↦ (P.zeroth (p₀, p) : Fibre))
      (P.reference.background z, (0 : Fibre))).comp
      (ContinuousLinearMap.inr ℝ Jet Fibre) := by
  let U := P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius
  let F (p : Jet × Fibre) := P.zeroth (p₀, p)
  have hU : IsOpen U := P.reference.backgroundDomain_open.prod isOpen_ball
  have hx : (P.reference.background z, (0 : Fibre)) ∈ U :=
    ⟨P.reference.background_mem (subset_closure (mem_range_self z)), mem_ball_self P.reference.tube.radius_pos⟩
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_coeff_freeze p₀ P.zeroth_smooth
  have hd := ((hF.differentiableOn (by simp) _ hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hg : HasFDerivAt (fun x : Fibre ↦ (P.reference.background z, x))
      (ContinuousLinearMap.inr ℝ Jet Fibre) (0 : Fibre) := by
    let ι : Fibre →L[ℝ] Jet × Fibre := ContinuousLinearMap.inr ℝ Jet Fibre
    have h : HasFDerivAt
        (fun x : Fibre ↦ ι x + (P.reference.background z, (0 : Fibre))) ι (0 : Fibre) :=
      (hasFDerivAt_add_const_iff (𝕜 := ℝ) (f := fun x : Fibre ↦ ι x)
        (f' := ι) (x := (0 : Fibre)) (P.reference.background z, (0 : Fibre))).2
        (ι.hasFDerivAt (x := (0 : Fibre)))
    simpa [ι] using h
  exact (hd.comp (0 : Fibre) hg).fderiv

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem statePotential_smooth : ContDiffOn ℝ ∞ P.statePotential Floer.closedStrip := by
  let U := P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius
  let F (p : Jet × Fibre) := P.zeroth (p₀, p)
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_coeff_freeze p₀ P.zeroth_smooth
  have hd := hF.fderiv_of_isOpen (m := ∞) (P.reference.backgroundDomain_open.prod isOpen_ball) (by simp)
  have h := (hd.comp (P.stateBackground_smooth.prodMk contDiffOn_const)
    (fun z _ ↦ ⟨P.reference.background_mem (subset_closure (mem_range_self z)), mem_ball_self P.reference.tube.radius_pos⟩)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ Jet Fibre))
  exact h.congr (fun z _ ↦ P.statePotential_readout z)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem exists_stateCoefficient_bound : ∃ B C₀ : ℝ, 0 ≤ B ∧ 0 ≤ C₀ ∧
    ∀ z, ‖P.statePrincipal z‖ ≤ B ∧ ‖P.statePotential z‖ ≤ C₀ := by
  let Q := closure (range P.reference.background) ×ˢ ({0} : Set Fibre)
  let U := P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius
  let G (p : Jet × Fibre) := P.principal (p₀, p)
  let F (p : Jet × Fibre) := P.zeroth (p₀, p)
  have hQ : IsCompact Q := (P.reference.background.isBounded_range.isCompact_closure).prod isCompact_singleton
  have hQU : Q ⊆ U := prod_mono P.reference.background_mem (singleton_subset_iff.mpr (mem_ball_self P.reference.tube.radius_pos))
  have hG : ContDiffOn ℝ ∞ G U := contDiffOn_coeff_freeze p₀ P.principal_smooth
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_coeff_freeze p₀ P.zeroth_smooth
  have hd := hF.fderiv_of_isOpen (m := ∞) (P.reference.backgroundDomain_open.prod isOpen_ball) (by simp)
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (hG.continuousOn.mono hQU)
  obtain ⟨C₀, hC₀⟩ := hQ.exists_bound_of_continuousOn
    ((hd.continuousOn.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ Jet Fibre))).mono hQU)
  refine ⟨max 0 B, max 0 C₀, le_max_left _ _, le_max_left _ _, fun z ↦ ?_⟩
  have hz : (P.reference.background z, (0 : Fibre)) ∈ Q := ⟨subset_closure (mem_range_self z), mem_singleton _⟩
  refine ⟨(hB _ hz).trans (le_max_right _ _), ?_⟩
  rw [P.statePotential_readout]
  exact (hC₀ _ hz).trans (le_max_right _ _)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The actual linearization has these literal coefficient values
almost everywhere on the original open-strip measure. -/
theorem stateLinearization_ae (b : StripW1p δ P.reference.planes 4) :
    P.linearization b =ᵐ[ν] fun z ↦
      (b.val z).2.1 + P.statePrincipal z (b.val z).2.2 + P.statePotential z (b.val z).1 := by
  simpa only [linearization, statePrincipal, statePotential] using
    P.reference.tube.spatialLinearization_ae
      P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
      (fun x ↦ P.principal (p₀, x)) (fun x ↦ P.zeroth (p₀, x))
      (contDiffOn_coeff_freeze p₀ P.principal_smooth)
      (contDiffOn_coeff_freeze p₀ P.zeroth_smooth) P.reference.background_mem b

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The coefficient realization is the same completed operator, proved
by almost-everywhere evaluation on every weighted state. This is not a
comparison with an independently chosen section or linearization. -/
theorem exists_exactStateOperator :
    ∃ M₀ : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
      (∀ᵐ z ∂ν, ∀ b : Fibre × Fibre × Fibre, M₀ z b =
        b.2.1 + P.statePrincipal z b.2.2 + P.statePotential z b.1) ∧
      stripJetOperator δ P.reference.planes 4 M₀ = P.linearization := by
  obtain ⟨B,C₀,_,_,hBound⟩ := P.exists_stateCoefficient_bound
  obtain ⟨M₀,hM⟩ := exists_stripCRJetCoefficient_lp P.statePrincipal P.statePotential
    (P.statePrincipal_smooth.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))
    (P.statePotential_smooth.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))
    (B := B) (C := C₀) (fun z _ ↦ (hBound z).1) (fun z _ ↦ (hBound z).2)
  refine ⟨M₀,hM,?_⟩
  apply ContinuousLinearMap.ext
  intro b
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ P.reference.planes 4 M₀ b, hM, P.stateLinearization_ae b] with z hJet hM hL
  exact hJet.trans ((hM (b.val z)).trans hL.symm)


end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection

