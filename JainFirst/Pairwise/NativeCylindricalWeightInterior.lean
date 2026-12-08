module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryIndexCarrier
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryIndexCarrierTopology
public import JainFirst.Pairwise.ClosedCharacterRelabel
import all JainFirst.Pairwise.StripNativeLabelledClass
import all JainFirst.StripRelativeClass
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore

/-! Local constancy of the original integral class in the full native
cylindrical translation quotient, before evaluating its weight. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalWeightedBoundary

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


include hRange₀ hRange₁ in
/-- Uniform closeness of the full labelled compactified maps in the
original compact window preserves their original integral class. -/
theorem exists_pos_polygonClass_eq_of_native_map_close
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hCL₀ : IsClosed L₀) (hCL₁ : IsClosed L₁)
    {K : Set (Xₘ D)} (hK : IsCompact K)
    {input output : HamiltonianChord A L₀ L₁}
    (hWindow : ∀ z : Strip A input output, range z.map ⊆ K) :
    ∃ ε > (0 : ℝ), ∀ u v : Strip A input output,
      dist u.map v.map < ε → u.polygonClass = v.polygonClass := by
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
  rw [← u.nativeClassUnrelabel_back_polygonClass, ← v.nativeClassUnrelabel_back_polygonClass, hClass]

/-- A uniformly locally constant full-map invariant is continuous on the
actual quotient, using literal openness of the translation quotient map. -/
theorem continuous_quotient_label_of_native_map_close
    {R : Type*} [TopologicalSpace R]
    {input output : HamiltonianChord A L₀ L₁}
    (weight : Floer.StripModuli input output → R)
    (hNear : ∃ ε > (0 : ℝ), ∀ (u v : Strip A input output)
      (hu : u.Nonstationary) (hv : v.Nonstationary), dist u.map v.map < ε →
      weight (stripPoint A input output ⟨u,hu⟩) =
        weight (stripPoint A input output ⟨v,hv⟩)) :
    Continuous weight := by
  classical
  obtain ⟨ε,hε,hClose⟩ := hNear
  let N := {w : Strip A input output // w.Nonstationary}
  let π := stripPoint A input output
  have hMap : Continuous (fun w : N ↦ w.val.map) :=
    (continuous_induced_dom : Continuous (fun w : Strip A input output ↦ w.map)).comp continuous_subtype_val
  apply continuous_def.2
  intro U hU
  refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
  let u : N := Quotient.out q
  have hRep : π u = q := Quotient.out_eq q
  let B : Set N := (fun w : N ↦ w.val.map) ⁻¹' ball u.val.map ε
  have hB : IsOpen B := isOpen_ball.preimage hMap
  have hN : π '' B ∈ 𝓝 q := (isOpenMap_stripPoint A input output B hB).mem_nhds
    ⟨u,mem_ball_self hε,hRep⟩
  refine mem_of_superset hN ?_
  rintro _ ⟨v,hv,rfl⟩
  change weight (π v) ∈ U
  have hEqual : weight (π v) = weight (π u) := hClose v.val u.val v.property u.property hv
  rw [hEqual, hRep]
  exact hq

end JainFirst.Pairwise.NativeCylindricalWeightedBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalWeightedBoundary.exists_pos_polygonClass_eq_of_native_map_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalWeightedBoundary.exists_pos_polygonClass_eq_of_native_map_close

/-- info: 'JainFirst.Pairwise.NativeCylindricalWeightedBoundary.continuous_quotient_label_of_native_map_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalWeightedBoundary.continuous_quotient_label_of_native_map_close

