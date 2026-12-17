module

public import JainFirst.Unconditional.CrossBlock.TotalIndex
public import JainFirst.Native.StripShiftQuotientTopology
public import JainFirst.Floer.StripOrbitEnergy
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore

/-! Native fixed selected index strata and their quotient topology.
The actual homotopy proof of the local index-equality radius is in
IndexCarrier; the abstract scalar-to-native-quotient reduction here
requires no geometry beyond the original proved energy--index identity. -/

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

local instance indexTwoBoundaryIndexCarrierTopologyFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- Every actual native quotient class with this given full selected
index. No index comparison to dimension, trajectory count or energy
bound is built into the carrier. -/
@[expose] def selectedCylindricalIndexQuotient (input output : HamiltonianChord A L₀ L₁)
    (d : ℤ) : Set (Floer.StripModuli input output) :=
  {q | ∃ (u : Strip A input output) (hu : u.Nonstationary),
    levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = d ∧ stripPoint A input output ⟨u,hu⟩ = q}

theorem mem_selectedCylindricalIndexQuotient_at_rep
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {input output : HamiltonianChord A L₀ L₁} (d : ℤ)
    (u : Strip A input output) (hu : u.Nonstationary) :
    stripPoint A input output ⟨u,hu⟩ ∈
      selectedCylindricalIndexQuotient D j₀ j₁ hRange₀ hRange₁ selection input output d ↔
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = d := by
  constructor
  · rintro ⟨v,hv,hvD,he⟩
    have hEnergy : v.energy = u.energy := by
      have hh := congrArg Floer.StripModuli.energy he
      simpa only [JainFirst.NativeInterface.V2.stripPoint,Floer.StripModuli.energy_mk] using hh
    exact (levelIndex_eq_of_energy_eq D j₀ j₁ hRange₀ hRange₁ selection hEI _ _ hEnergy).symm.trans hvD
  · exact fun h ↦ ⟨u,hu,h,rfl⟩

/-- The selected index carrier is open and closed in the actual native
quotient. Any unbroken limit in the ambient quotient therefore retains
the original fixed full index. -/
theorem isClopen_selectedCylindricalIndexQuotient
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {input output : HamiltonianChord A L₀ L₁} (d : ℤ)
    (hNear : ∃ ε > (0 : ℝ), ∀ u v : Strip A input output, dist u.map v.map < ε →
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection u =
        levelIndex D j₀ j₁ hRange₀ hRange₁ selection v) :
    IsClopen (selectedCylindricalIndexQuotient D j₀ j₁ hRange₀ hRange₁ selection input output d) := by
  classical
  obtain ⟨ε,hε,hNear⟩ := hNear
  let T := selectedCylindricalIndexQuotient D j₀ j₁ hRange₀ hRange₁ selection input output d
  let N := {w : Strip A input output // w.Nonstationary}
  let π := stripPoint A input output
  have hMap : Continuous (fun w : N ↦ w.val.map) :=
    (continuous_induced_dom : Continuous (fun w : Strip A input output ↦ w.map)).comp continuous_subtype_val
  have neighborhood (q : Floer.StripModuli input output) :
      ∃ U : Set (Floer.StripModuli input output), IsOpen U ∧ q ∈ U ∧
        ∀ x ∈ U, x ∈ T ↔ q ∈ T := by
    let u : N := Quotient.out q
    have hRep : π u = q := Quotient.out_eq q
    let B : Set N := (fun w : N ↦ w.val.map) ⁻¹' ball u.val.map ε
    have hB : IsOpen B := isOpen_ball.preimage hMap
    refine ⟨π '' B,isOpenMap_stripPoint A input output B hB,⟨u,mem_ball_self hε,hRep⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    rw [← hRep]
    change π v ∈ selectedCylindricalIndexQuotient D j₀ j₁ hRange₀ hRange₁ selection input output d ↔
      π u ∈ selectedCylindricalIndexQuotient D j₀ j₁ hRange₀ hRange₁ selection input output d
    rw [mem_selectedCylindricalIndexQuotient_at_rep D j₀ j₁ hRange₀ hRange₁ selection hEI d
        v.val v.property,
      mem_selectedCylindricalIndexQuotient_at_rep D j₀ j₁ hRange₀ hRange₁ selection hEI d u.val u.property,
      hNear v.val u.val hv]
  have hOpen : IsOpen T := isOpen_iff_mem_nhds.2 fun q hq ↦ by
    obtain ⟨U,hU,hqU,hSame⟩ := neighborhood q
    exact mem_of_superset (hU.mem_nhds hqU) (fun x hx ↦ (hSame x hx).2 hq)
  have hCompl : IsOpen Tᶜ := isOpen_iff_mem_nhds.2 fun q hq ↦ by
    obtain ⟨U,hU,hqU,hSame⟩ := neighborhood q
    exact mem_of_superset (hU.mem_nhds hqU) (fun x hx hxT ↦ hq ((hSame x hx).1 hxT))
  exact ⟨isOpen_compl_iff.mp hCompl,hOpen⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.isClopen_selectedCylindricalIndexQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.isClopen_selectedCylindricalIndexQuotient
