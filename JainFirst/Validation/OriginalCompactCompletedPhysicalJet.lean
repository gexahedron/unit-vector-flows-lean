module

public import JainFirst.Unconditional.SelectedSection.Interfaces
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalStateJet
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSection
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Floer.ContinuationCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The derivative of the retained section is a physical continuation
state at the unmodified autonomous datum. Use the actual displacement
germ, not the value of the lower-order term at zero alone. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.SelectedSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis
open JainFirst.Unconditional.ContinuationActualIndexAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance compactMatchedPhysicalJetLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Exact identity on the original weighted source and target. The two
radii are needed only to identify the derivative germ at zero. -/
theorem completed_physical_state
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    IsPhysicalState C.tube (ContinuationData.ofStripData A) C.linearization := by
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure
  let K := ContinuationData.ofStripData A
  have hHeight := mixedStageCompatibleCore_chordVectorField axes hH
  obtain ⟨U,r,_,hr,hχ,hDom⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) C.frame
  have hχz (z : Point) : χ z ∈ U :=
    hχ (mem_range_self (stripParameter z.1, chordParameter z.2))
  have hg (z : Point) (hz : z ∈ Floer.closedStrip) :
      g (C.background z,0) = C.tube.continuationPrincipalInFrame K z 0 := by
    rw [C.background_eq z hz]
    refine (mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ axes (core u) C.frame
      C.tube C.compactTube_eq A z hz 0 (mem_ball_self C.tube.radius_pos)
      (hDom ⟨hχz z,mem_ball_self hr⟩)).trans ?_
    simp only [SpatialStripTube.pairPrincipalInFrame, SpatialStripTube.continuationPrincipalInFrame,
      dite_eq_left (show (0 : Fibre) ∈ ball 0 C.tube.radius from mem_ball_self C.tube.radius_pos),K,ContinuationData.ofStripData,ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk,ContMDiffMap.coeFn_mk]
  have hf (z : Point) (hz : z ∈ Floer.openStrip) :
      (fun x : Fibre ↦ f (C.background z,x)) =ᶠ[𝓝 0]
        C.tube.continuationZerothResidualInFrame K z := by
    have h₀ : ball (0 : Fibre) r ∈ 𝓝 (0 : Fibre) := isOpen_ball.mem_nhds (mem_ball_self hr)
    have h₁ : ball (0 : Fibre) C.tube.radius ∈ 𝓝 (0 : Fibre) :=
      isOpen_ball.mem_nhds (mem_ball_self C.tube.radius_pos)
    filter_upwards [h₀,h₁] with x hx hx'
    rw [C.background_eq z (Ioo_subset_Icc_self hz)]
    refine (mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes (core u) C.frame
      C.tube C.compactTube_eq A hHeight z hz x hx' (hDom ⟨hχz z,hx⟩)).trans ?_
    simp only [SpatialStripTube.pairZerothResidualInFrame,
      SpatialStripTube.continuationZerothResidualInFrame,dite_eq_left hx',K,ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk,ContMDiffMap.coeFn_mk]
  intro b
  have hj := C.tube.spatialLinearization_ae C.background C.domain C.domain_open
    g f C.principal_smooth C.residual_smooth C.background_mem b
  filter_upwards [hj,ae_restrict_mem
    (show MeasurableSet Floer.openStrip from (isOpen_Ioo.preimage continuous_snd).measurableSet)]
    with z h hz
  change _ = physicalStateJet C.tube K z (b.val z)
  exact h.trans (by
    unfold physicalStateJet
    rw [hg z (Ioo_subset_Icc_self hz), (hf z hz).fderiv_eq])

/-- info: 'JainFirst.Unconditional.SelectedSection.completed_physical_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completed_physical_state

end JainFirst.Unconditional.SelectedSection
