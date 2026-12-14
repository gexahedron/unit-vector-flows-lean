module

public import JainFirst.Unconditional.FirstTorusOrder.Selected
public import JainFirst.Pairwise.NearbyTransverseHeight
public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Unconditional.CylindricalEndData.Selection.CommonTorusEnd
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Unconditional.SelectedWeight.Main
import all JainFirst.Pairwise.NearbyTransverseHeight
import all JainFirst.Pairwise.TorusChordBound
import all JainFirst.Floer.V4.PairExistence.HeightHamiltonians
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData

/-! Keep the ordinary and auxiliary first heights within the same prescribed bound. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.SelectedGraphIntersection

open FirstTorusOrder JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
  JainFirst.Unconditional.CylindricalRegularity.Aligned

open JainFirst.Pairwise.TrineAmbient JainFirst.Floer.SplitProduct
open CompactBasedHomotopies

open CompactChainMaps CompactEndInverse CompactEndResidual
  CompactHomotopySmallEnergy RelativeParameterRegularity
open CompactCompositionFrames CompactCompositionInverse ContinuationWeight
  Native.StripAnalysis FixedContinuationEnergy RelativeIdentityRegularity
  ContinuationEndpointCompactness ContinuationBoundaryWeights
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.GraphCoefficients
  CylindricalEndBlocks SelectedWeight StageRegularity

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Analysis JainFirst.Pairwise.GraphTrace
  JainFirst.Unconditional.CylindricalEndData.Selection

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option quotPrecheck false
set_option synthInstance.maxSize 2300
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18600000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4608

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

def Small (η : ℝ) (a : Dart E → Vec3) : Prop := ∑ d, ‖a d‖ < η

theorem small_open (η : ℝ) : IsOpen {a : Dart E → Vec3 | Small η a} := by
  refine isOpen_lt (f := fun a : Dart E → Vec3 ↦ ∑ d, ‖a d‖) ?_ continuous_const
  exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).norm

theorem small_bound {η : ℝ} {a : Dart E → Vec3} (h : Small η a)
    (x : Dart E → UnitSphere) :
    |sphereProductHeight a x| ≤ η := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ h.le)
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hnorm : ‖(x d : Vec3)‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using (x d).property
  simpa only [sphereHeightComponent,hnorm,mul_one] using
    abs_real_inner_le_norm (a d) (x d : Vec3)

def Tiny (η ε : ℝ) : Prop :=
  ∀ j, Small η (splitTorusAxes G (orders G φ j) ε)

theorem tiny_near_zero {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 0, Tiny G φ η ε := by
  refine Filter.eventually_all.mpr fun j ↦ ?_
  exact (tendsto_split_axes G (orders G φ j))
    ((small_open η).mem_nhds (show Small η (0 : Dart E → Vec3) by simpa [Small] using hη))

theorem ordinary_bound {axes : Dart E → Vec3} {ε η : ℝ}
    {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) (h : Small η (splitTorusAxes G φ ε))
    (t : ℝ) (x : Dart E → UnitSphere) : |(P.data ∅).hamiltonian (t,x)| ≤ η := by
  rw [baseHamiltonian G φ axes F aL P,zero_add,← split_height G φ (F.data aL) ε (F.height aL)]
  exact small_bound h x

end JainFirst.Unconditional.SelectedGraphIntersection
