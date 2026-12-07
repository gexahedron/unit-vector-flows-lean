module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedSignedPair
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGlobalCompactification
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryAllRigidFinite

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Compactification on the exact selected cylindrical datum, with all
real pair collars constructed from the one signed stationary cap. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 CoefficientAssembly
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined
open JainFirst.Native.StripAnalysis JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations
open JainFirst.NativePairedCompletedZero
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.Gluing JainFirst.Native.Slice.Block
open JainFirst.Pairwise.GraphTrace
open JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 180000

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

local instance indexTwoBoundaryOriginalSignedCompactExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

local notation "Fibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (D → EuclideanSpace ℝ (Fin 2)))
local notation "Jet" => (Fibre × Fibre × Fibre)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Symbol" => (Lp (Jet →L[ℝ] Fibre) ∞ ν)
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "mid" => (stripTransportMidpoint)
local notation "side" b:max => (ite (b = true) chordFinish chordStart)

/-- Use only the original signed physical endpoint data and supplied
selected family. The rigid faces are finite even if one factor has equal
endpoints, and no collar remains as a hypothesis. -/
theorem compactification_of_selectedSignedPhysicalEnds
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    {K : Set (Xₘ D)} (hK : IsCompact K)
    (hWindow : ∀ {i o : HamiltonianChord A L₀ L₁} (z : Strip A i o), range z.map ⊆ K)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hηr : η ≤ r)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hLag₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ (j₀ : N₀ → Xₘ D))
    (hLag₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ (j₁ : N₁ → Xₘ D))
    (hTrans : ∀ (c : HamiltonianChord A L₀ L₁) (p : N₀) (q : N₁),
      j₀ p = c.val chordStart → j₁ q = c.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p).range (mfderiv I₁ (Iₘ D) j₁ q).range)
    (hSigned : SelectedCylindricalSignedPhysicalEnds D j₀ j₁ (A := A) (L₀ := L₀) (L₁ := L₁) δ)
    {input output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output) :
    SelectedCylindricalIndexTwoCompactificationAt D j₀ j₁ hRange₀ hRange₁ selection input output := by
  refine exists_actual_selected_cylindrical_indexTwo_compactification D j₀ j₁ hRange₀ hRange₁
    selection hEI hMass hReg hK hWindow hZero hηr hLag₀ hLag₁ hC₀ hC₁ hFinite hTrans hEnds ?_ ?_
  · intro i o
    exact JainFirst.Pairwise.NativeCylindricalRigid.selectedIndexOneQuotient_finite_of_window D
      j₀ j₁ hRange₀ hRange₁ selection hEI hReg hK hWindow hCost hZero hηr hLag₀ hLag₁ hC₀ hC₁ hFinite hTrans
  · intro m u v hu hv huOne hvOne
    exact exists_selected_closedCollar_of_signedPhysicalEnds D j₀ j₁ hRange₀ hRange₁ selection
      hEI hMass hK hWindow hFinite hC₀ hC₁ hZero hηr hReg hLag₀ hLag₁ hTrans hSigned hEnds
      u v hu hv huOne hvOne

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.compactification_of_selectedSignedPhysicalEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.compactification_of_selectedSignedPhysicalEnds
