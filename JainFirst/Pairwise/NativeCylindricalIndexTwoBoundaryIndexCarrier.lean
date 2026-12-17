module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryIndexCarrierTopology
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPairArea
public import JainFirst.Floer.CompactControlledEmbeddedRetracts
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
import all JainFirst.Pairwise.StripNativeLabelledClass
import all JainFirst.StripRelativeClass

/-! Full selected index is locally constant on the literal native
cylindrical quotient. Compactified closeness fixes the open labelled
class with both full ends prescribed, so the common energy--index
identity transfers the particular selected index without an operator
comparison or a new regularity assumption. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryIndexCarrierFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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


local notation "Point" => ℝ × ℝ

/-- Same full labelled class, same zero-Hamiltonian symplectic area,
and hence the same original full Fredholm index. The fixed radius
holds for all actual maps in the common compact confinement window. -/
theorem exists_pos_levelIndex_eq_of_native_map_close
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hCL₀ : IsClosed L₀) (hCL₁ : IsClosed L₁)
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {K : Set (Xₘ D)} (hK : IsCompact K)
    {input output : HamiltonianChord A L₀ L₁}
    (hWindow : ∀ z : Strip A input output, range z.map ⊆ K) :
    ∃ ε > (0 : ℝ), ∀ u v : Strip A input output,
      dist u.map v.map < ε →
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection u =
        levelIndex D j₀ j₁ hRange₀ hRange₁ selection v := by
  let e := cobordismFixedBoundary_fullAmbientInclusion D
  have hx₀ : output.val chordStart ∈ range j₀ := hRange₀.symm ▸ output.property.1
  have hx₁ : output.val chordFinish ∈ range j₁ := hRange₁.symm ▸ output.property.2.1
  let : Nonempty N₀ := ⟨hx₀.choose⟩
  let : Nonempty N₁ := ⟨hx₁.choose⟩
  obtain ⟨R,_⟩ := exists_squareNeighborhoodRetracts_of_ambientEmbedding e j₀ j₁
  have hRetracts : Nonempty (SquareNeighborhoodRetracts (Xₘ D)
      ((ℂ × (Vec3 × Vec3)) × (D → Vec3)) L₀ L₁) := by
    rw [← hRange₀,← hRange₁]
    exact ⟨R⟩
  obtain ⟨retracts⟩ := hRetracts
  obtain ⟨ε,hε,hClose⟩ := retracts.exists_pos_fixed_end_homotopy_on_compact hK hCL₀ hCL₁
  refine ⟨ε,hε,fun u v huv ↦ ?_⟩
  obtain ⟨H,hLower,hUpper,hFixed⟩ := hClose u.map v.map (hWindow u) (hWindow v)
    u.atLower u.atUpper v.atLower v.atUpper ((ContinuousMap.dist_lt_iff hε).mp huv)
  let hOut := Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output
  let hIn := Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input
  have hHom :
      (u.nativeLabelledSquare hOut hIn).LabelledHomotopic (v.nativeLabelledSquare hOut hIn) := by
    refine ⟨H, hLower, hUpper, ?_, ?_⟩
    · intro τ t
      exact (hFixed 0 (fun z ↦ (u.atOutput z).trans (v.atOutput z).symm) τ t).trans
        ((u.atOutput t).trans (hOut t))
    · intro τ t
      exact (hFixed 1 (fun z ↦ (u.atInput z).trans (v.atInput z).symm) τ t).trans
        ((u.atInput t).trans (hIn t))
  have hClass : nativeClassUnrelabel L₀ L₁ u.polygonClass =
      nativeClassUnrelabel L₀ L₁ v.polygonClass := by
    rw [u.nativeClassUnrelabel_polygonClass hOut hIn, v.nativeClassUnrelabel_polygonClass hOut hIn]
    exact hHom.polygonClass_eq
  exact levelIndex_eq_of_energy_eq D j₀ j₁ hRange₀ hRange₁ selection hEI u v
    (LocalPairArea.strip_energy_eq_of_nativeClassUnrelabel_eq D j₀ j₁ hRange₀ hRange₁
      hZero hL₀ hL₁ hTrans u v hClass)

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_pos_levelIndex_eq_of_native_map_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_pos_levelIndex_eq_of_native_map_close
