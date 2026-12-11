module

public import JainFirst.Pairwise.NativeRetainedCompactOffCentreCovariance
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
public import JainFirst.Analysis.SpatialCoefficientFirstJetFiberBound
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The original packet's endpoint coefficient away from its centre

The retained packet's own principal and zeroth fields identify the full
native Hamiltonian jet at every displacement in its original radius.
The actual autonomous datum is retained; its Hamiltonian is not set to
zero. A compact bound for these same finite coefficients then compares
the recovered noncentral jet with the literal centre jet, uniformly
before every source translation and displacement field.

The last theorem identifies the centre jet with the same packet's
completed linearization. It does not choose another coefficient, tube,
frame, weight, endpoint path, or boundary plane. Source translation here
is only evaluation at z + (shift, 0); no weighted translation isometry is
asserted.

This research source is uncompiled. Uniform Gram-reader bounds, the two
residual corrections, completed cutoff maps, and the final current-neck
parametrix are separate attachments.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4800000

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

private local instance retainedPacketComparisonExponent : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

private local instance retainedPacketComparisonJetNormedSpace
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

private local instance retainedPacketComparisonJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

private local instance retainedPacketComparisonStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (planes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight planes 4)

section AutonomousCoefficients

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

/-- Equality of the actual autonomous coefficients as whole fibre
functions, including the full Hamiltonian zeroth term. -/
private theorem retainedPacket_autonomous_coefficients
    (T : SpatialStripTube I (M := M) δ planes)
    {K : ContinuationData form} {A : StripData form}
    (hK : K = ContinuationData.ofStripData A) (z : Point) :
    T.continuationPrincipalInFrame K z = T.pairPrincipalInFrame A z ∧
      T.continuationZerothResidualInFrame K z = T.pairZerothResidualInFrame A z := by
  constructor
  · funext x
    rw [hK]
    simp only [SpatialStripTube.continuationPrincipalInFrame,
      SpatialStripTube.pairPrincipalInFrame, ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]
  · funext x
    rw [hK]
    simp only [SpatialStripTube.continuationZerothResidualInFrame,
      SpatialStripTube.pairZerothResidualInFrame, ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]

end AutonomousCoefficients

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Fibre" => Dart Edge → R²
local notation "FeatureJet" => CompactReadoutJet (Dart Edge)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The full off-centre pair jet is the finite coefficient of the original
packet, at the same physical source and displacement. No smoothness of
the displacement field is needed for this pointwise raw-jet identity. -/
theorem retainedCompact_packetPairFirstJet_eq_finite
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    {A₀ : StripData (sphereProductForm (Dart Edge))}
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData A₀)
    (shift : ℝ) (ξ : Point → Fibre) {z : Point} (hz : z ∈ Floer.openStrip)
    (hx : ξ z ∈ ball (0 : Fibre) P.reference.tube.radius) (j : Fibre × Fibre × Fibre) :
    retainedCompactPairFirstJet A₀ P.reference.tube shift ξ z j =
      spatialCoefficientFirstJet
        (fun q ↦ P.principal (p₀, q)) (fun q ↦ P.zeroth (p₀, q))
        (P.reference.background (z + (shift, 0))) (ξ z)
        (fderiv ℝ ξ z (0, 1)) j := by
  let G : FeatureJet × Fibre → Fibre →L[ℝ] Fibre := fun q ↦ P.principal (p₀, q)
  let F : FeatureJet × Fibre → Fibre := fun q ↦ P.zeroth (p₀, q)
  let w := z + (shift, 0)
  have hw : w ∈ Floer.openStrip := by
    change (z + (shift, 0)).2 ∈ Ioo (0 : ℝ) 1
    change z.2 ∈ Ioo (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add, add_zero] using hz
  have hp : p₀ ∈ compactNeckNeighborhood p₀.1 := by
    change p₀.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1)
    constructor <;> linarith
  have hBackground :
      closure (range P.reference.background) ⊆ P.reference.backgroundDomain := by
    simpa only [boundedCompositionDomain, Set.mem_ofPred_eq] using P.reference.background_mem
  have hG : ContDiffOn ℝ ∞ G
      (P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius) :=
    P.principal_smooth.comp
      ((contDiffOn_const (c := p₀)).prodMk contDiffOn_id)
      (fun q hq ↦ ⟨mem_univ p₀, hq⟩)
  have hF : ContDiffOn ℝ ∞ F
      (P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius) :=
    P.zeroth_smooth.comp
      ((contDiffOn_const (c := p₀)).prodMk contDiffOn_id)
      (fun q hq ↦ ⟨mem_univ p₀, hq⟩)
  have hmem : (P.reference.background w, ξ z) ∈
      P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius :=
    ⟨hBackground (subset_closure (mem_range_self w)), hx⟩
  have hOpen : IsOpen
      (P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius) :=
    P.reference.backgroundDomain_open.prod isOpen_ball
  have hGd : DifferentiableAt ℝ G (P.reference.background w, ξ z) :=
    (hG.contDiffAt (hOpen.mem_nhds hmem)).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ (fun x : Fibre ↦ F (P.reference.background w, x)) (ξ z) :=
    ((hF.contDiffAt (hOpen.mem_nhds hmem)).differentiableAt (by simp)).comp
      (ξ z) ((differentiableAt_const (P.reference.background w)).prodMk differentiableAt_id)
  obtain ⟨hAutonomousG, hAutonomousF⟩ :=
    retainedPacket_autonomous_coefficients P.reference.tube hData w
  have hPrincipal (x : Fibre) (hx' : x ∈ ball (0 : Fibre) P.reference.tube.radius) :
      G (P.reference.background w, x) = P.reference.tube.pairPrincipalInFrame A₀ w x :=
    (P.principal_native p₀ hp w hw x hx').trans (congrFun hAutonomousG x)
  have hZeroth (x : Fibre) (hx' : x ∈ ball (0 : Fibre) P.reference.tube.radius) :
      F (P.reference.background w, x) = P.reference.tube.pairZerothResidualInFrame A₀ w x :=
    (P.zeroth_native p₀ hp w hw x hx').trans (congrFun hAutonomousF x)
  have hBall : ∀ᶠ q : Fibre × Fibre × Fibre in 𝓝 (pointJet ξ z),
      q.1 ∈ ball (0 : Fibre) P.reference.tube.radius :=
    (continuous_fst.tendsto (pointJet ξ z)).eventually (isOpen_ball.mem_nhds hx)
  have hEq : coefficientJetResidual
      (fun p : Point × Fibre ↦ P.reference.tube.pairPrincipalInFrame A₀ p.1 p.2)
      (fun p : Point × Fibre ↦ P.reference.tube.pairZerothResidualInFrame A₀ p.1 p.2)
      w =ᶠ[𝓝 (pointJet ξ z)] coefficientJetResidual G F (P.reference.background w) := by
    filter_upwards [hBall] with q hq
    change q.2.1 + P.reference.tube.pairPrincipalInFrame A₀ w q.1 q.2.2 +
        P.reference.tube.pairZerothResidualInFrame A₀ w q.1 =
      q.2.1 + G (P.reference.background w, q.1) q.2.2 + F (P.reference.background w, q.1)
    rw [hPrincipal q.1 hq, hZeroth q.1 hq]
  change fderiv ℝ (coefficientJetResidual
    (fun p : Point × Fibre ↦ P.reference.tube.pairPrincipalInFrame A₀ p.1 p.2)
    (fun p : Point × Fibre ↦ P.reference.tube.pairZerothResidualInFrame A₀ p.1 p.2)
    w) (pointJet ξ z) j = _
  rw [hEq.fderiv_eq]
  exact fderiv_coefficientJetResidual G F (P.reference.background w)
    (ξ z) (fderiv ℝ ξ z (1, 0)) (fderiv ℝ ξ z (0, 1)) hGd hFd j

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- One constant, chosen before every shift and field, bounds the complete
difference from the original centre. The half-radius is only the compact
comparison set inside the original radius; the tube is unchanged. -/
theorem exists_retainedCompact_packetCentre_bound
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    {A₀ : StripData (sphereProductForm (Dart Edge))}
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData A₀) :
    ∃ B > (0 : ℝ), ∀ shift : ℝ, ∀ ξ : Point → Fibre,
      ∀ z ∈ Floer.openStrip, ‖ξ z‖ ≤ P.reference.tube.radius / 2 →
      ∀ j : Fibre × Fibre × Fibre,
        ‖retainedCompactPairFirstJet A₀ P.reference.tube shift ξ z j -
          retainedCompactPairFirstJet A₀ P.reference.tube shift
            (fun _ : Point ↦ (0 : Fibre)) z j‖ ≤
          B * (‖ξ z‖ + ‖fderiv ℝ ξ z‖) * ‖j‖ := by
  let G : FeatureJet × Fibre → Fibre →L[ℝ] Fibre := fun q ↦ P.principal (p₀, q)
  let F : FeatureJet × Fibre → Fibre := fun q ↦ P.zeroth (p₀, q)
  have hG : ContDiffOn ℝ ∞ G
      (P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius) :=
    P.principal_smooth.comp
      ((contDiffOn_const (c := p₀)).prodMk contDiffOn_id)
      (fun q hq ↦ ⟨mem_univ p₀, hq⟩)
  have hF : ContDiffOn ℝ ∞ F
      (P.reference.backgroundDomain ×ˢ ball (0 : Fibre) P.reference.tube.radius) :=
    P.zeroth_smooth.comp
      ((contDiffOn_const (c := p₀)).prodMk contDiffOn_id)
      (fun q hq ↦ ⟨mem_univ p₀, hq⟩)
  have hBackground :
      closure (range P.reference.background) ⊆ P.reference.backgroundDomain := by
    simpa only [boundedCompositionDomain, Set.mem_ofPred_eq] using P.reference.background_mem
  have hCompact : IsCompact (closure (range P.reference.background)) :=
    P.reference.background.isBounded_range.isCompact_closure
  have hHalf : P.reference.tube.radius / 2 < P.reference.tube.radius := by
    linarith [P.reference.tube.radius_pos]
  obtain ⟨B, hB, hBound⟩ := exists_spatialCoefficientFirstJet_fiber_bound
    G F P.reference.backgroundDomain P.reference.backgroundDomain_open
    P.reference.tube.radius_pos hG hF (closure (range P.reference.background)) hCompact hBackground
    (r := P.reference.tube.radius / 2) (by linarith [P.reference.tube.radius_pos]) hHalf
  refine ⟨B, hB, fun shift ξ z hz hx j ↦ ?_⟩
  have hxBall : ξ z ∈ ball (0 : Fibre) P.reference.tube.radius :=
    mem_ball_zero_iff.mpr (hx.trans_lt hHalf)
  have hZero : (0 : Fibre) ∈ ball (0 : Fibre) P.reference.tube.radius :=
    mem_ball_self P.reference.tube.radius_pos
  rw [retainedCompact_packetPairFirstJet_eq_finite P hData shift ξ hz hxBall j,
    retainedCompact_packetPairFirstJet_eq_finite P hData shift
      (fun _ : Point ↦ (0 : Fibre)) hz hZero j]
  simp only [fderiv_const_apply, zero_apply]
  have h := hBound (P.reference.background (z + (shift, 0)))
    (subset_closure (mem_range_self (z + (shift, 0)))) (ξ z)
    (fderiv ℝ ξ z (0, 1)) hx j
  have hDerivative : ‖fderiv ℝ ξ z (0, 1)‖ ≤ ‖fderiv ℝ ξ z‖ := by
    simpa using (fderiv ℝ ξ z).le_opNorm ((0, 1) : Point)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hDerivative _) hB.le) (norm_nonneg j))

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The literal centre jet acts as the original packet's completed
linearization on the original weighted state space. This identifies the
actual operator, without choosing another L-infinity coefficient. -/
theorem retainedCompact_packetCentre_linearization_ae
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    {A₀ : StripData (sphereProductForm (Dart Edge))}
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData A₀)
    (b : StripW1p δ P.reference.planes 4) :
    P.linearization b =ᵐ[μStrip] fun z ↦
      retainedCompactPairFirstJet A₀ P.reference.tube 0
        (fun _ : Point ↦ (0 : Fibre)) z (b.val z) := by
  obtain ⟨_, _, _, _, _, hNative, _, _, _, _⟩ := P.nativeSection
  have hp : p₀ ∈ compactNeckNeighborhood p₀.1 := by
    change p₀.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1)
    constructor <;> linarith
  have hZero : (0 : Fibre) ∈ ball (0 : Fibre) P.reference.tube.radius :=
    mem_ball_self P.reference.tube.radius_pos
  filter_upwards [hNative b, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hNativeZ hz
  rw [hNativeZ]
  have hPrincipal :=
    P.principal_native p₀ hp z hz 0 hZero
  have hZeroth :
      (fun x : Fibre ↦ P.zeroth (p₀, P.reference.background z, x)) =ᶠ[𝓝 (0 : Fibre)]
        P.reference.tube.continuationZerothResidualInFrame
          (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z := by
    filter_upwards [isOpen_ball.mem_nhds hZero] with x hx
    exact P.zeroth_native p₀ hp z hz x hx
  have hJet := retainedCompact_packetPairFirstJet_eq_finite P hData 0
    (fun _ : Point ↦ (0 : Fibre)) hz hZero (b.val z)
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  simp only [hPairZero, add_zero, fderiv_const_apply, zero_apply,
    spatialCoefficientFirstJet, _root_.map_zero] at hJet
  rw [hPrincipal, hZeroth.fderiv_eq] at hJet
  exact hJet.symm

end JainFirst.Pairwise.NativeRelativeContinuationSection
