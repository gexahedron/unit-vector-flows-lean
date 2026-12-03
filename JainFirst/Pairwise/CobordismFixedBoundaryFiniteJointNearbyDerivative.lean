module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointSection
public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
public import TauCeti.Analysis.Fredholm.SmallPerturbation
public import TauCeti.Analysis.Fredholm.Stabilization
public import TauCeti.Analysis.Fredholm.UniversalLevelSet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import all JainFirst.NativeInterface.V2.StripSpaces

/-!
# Nearby derivatives of the literal finite-family weighted section

The full original open chart has a smooth Fréchet derivative, including
its actual fixed-state and fixed-parameter restrictions. At a centre with
surjective Fredholm augmented derivative, nearby *actual* derivatives
remain regular, with unchanged joint and state indices.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000

local instance finiteJointNearbyFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} {u : Strip A input output}
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  {C : CobordismFixedBoundarySpatialSectionData A T δ planes}
  {n : ℕ}

local notation "State" => StripW1p δ planes 4
local notation "Raw" => StripLp (E := E) 4
local notation "Domain" => (State × (Fin n → ℝ))

local instance finiteJointNearbyModelComplete : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E
local instance finiteJointNearbyStateComplete : CompleteSpace State :=
  Submodule.topologicalClosure.completeSpace _

namespace CobordismFixedBoundaryFiniteJointSection

variable {B : (Fin n → ℝ) → StripData form}
  {P : (Fin n → ℝ) → StripLp (E := E) 4} {L : (Fin n → ℝ) →L[ℝ] StripLp (E := E) 4}
  {K : Set (ℝ × M)} {margin : ℝ}
  (J : CobordismFixedBoundaryFiniteJointSection u C B P L K margin)

/-- The same open state region and all finite parameters, with no change of
weighted state chart. -/
def jointRegion : Set Domain :=
  (C.S.fullBoundedValue ⁻¹' ball 0 J.radius) ×ˢ univ

theorem isOpen_jointRegion : IsOpen J.jointRegion := J.open_slice.prod isOpen_univ

theorem zero_mem_jointRegion : (0 : Domain) ∈ J.jointRegion :=
  ⟨J.zero_mem_slice, mem_univ _⟩

/-- The actual smooth equation on the named original joint region. -/
theorem section_smooth_on_region : ContDiffOn ℝ ∞ J.sectionMap J.jointRegion :=
  J.joint_smooth

/-- Smoothness at every point of the original joint region. -/
theorem contDiffAt_section (q : Domain) (hq : q ∈ J.jointRegion) :
    ContDiffAt ℝ ∞ J.sectionMap q :=
  J.joint_smooth.contDiffAt (J.isOpen_jointRegion.mem_nhds hq)

/-- The exact derivative uses the same weighted state and equation spaces. -/
def actualJointDerivative (q : Domain) : Domain →L[ℝ] Raw := fderiv ℝ J.sectionMap q

/-- The state slice derivative of the same joint equation. -/
def actualStateDerivative (q : Domain) : State →L[ℝ] Raw :=
  (J.actualJointDerivative q).comp (ContinuousLinearMap.inl ℝ State (Fin n → ℝ))

/-- The parameter slice derivative of the same joint equation. -/
def actualParameterDerivative (q : Domain) : (Fin n → ℝ) →L[ℝ] Raw :=
  (J.actualJointDerivative q).comp (ContinuousLinearMap.inr ℝ State (Fin n → ℝ))

/-- The actual Fréchet derivative is itself smooth in operator norm on the
entire original product neighborhood, not just continuous at its centre. -/
theorem actualJointDerivative_smooth :
    ContDiffOn ℝ ∞ J.actualJointDerivative J.jointRegion :=
  J.joint_smooth.fderiv_of_isOpen J.isOpen_jointRegion (by simp)

theorem actualStateDerivative_smooth :
    ContDiffOn ℝ ∞ J.actualStateDerivative J.jointRegion :=
  J.actualJointDerivative_smooth.clm_comp contDiffOn_const

theorem actualParameterDerivative_smooth :
    ContDiffOn ℝ ∞ J.actualParameterDerivative J.jointRegion :=
  J.actualJointDerivative_smooth.clm_comp contDiffOn_const

theorem hasStrictFDerivAt_section (q : Domain) (hq : q ∈ J.jointRegion) :
    HasStrictFDerivAt J.sectionMap (J.actualJointDerivative q) q :=
  (J.contDiffAt_section q hq).hasStrictFDerivAt_fderiv (by simp)

/-- On every actual parameter slice, the displayed partial is exactly
its Fréchet derivative at the indicated state. -/
theorem hasFDerivAt_stateSlice (q : Domain) (hq : q ∈ J.jointRegion) :
    HasFDerivAt (fun b : State ↦ J.sectionMap (b,q.2)) (J.actualStateDerivative q) q.1 :=
  (J.hasStrictFDerivAt_section q hq).hasFDerivAt.comp q.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)

/-- The analogous exact derivative at every state of the finite parameter
slice, not only along the previously verified original state centre. -/
theorem hasFDerivAt_parameterSlice (q : Domain) (hq : q ∈ J.jointRegion) :
    HasFDerivAt (fun a : Fin n → ℝ ↦ J.sectionMap (q.1,a)) (J.actualParameterDerivative q) q.2 :=
  (J.hasStrictFDerivAt_section q hq).hasFDerivAt.comp q.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)

theorem actualJointDerivative_zero : J.actualJointDerivative 0 = C.linearization.coprod L :=
  J.joint_derivative.fderiv

theorem actualStateDerivative_zero : J.actualStateDerivative 0 = C.linearization := by
  change (J.actualJointDerivative 0).comp (ContinuousLinearMap.inl ℝ State (Fin n → ℝ)) = C.linearization
  rw [J.actualJointDerivative_zero, ContinuousLinearMap.coprod_comp_inl]

theorem actualParameterDerivative_zero : J.actualParameterDerivative 0 = L := by
  change (J.actualJointDerivative 0).comp (ContinuousLinearMap.inr ℝ State (Fin n → ℝ)) = L
  rw [J.actualJointDerivative_zero, ContinuousLinearMap.coprod_comp_inr]

/-- At every nearby state and parameter in one actual open neighborhood,
both the state and joint derivatives are Fredholm of their original
indices, and the joint derivative is surjective. Thus no off-centre
Fredholm or regularity premise is used. -/
theorem exists_regular_near_origin
    (hFred : C.linearization.IsFredholm) (hOn : Surjective (C.linearization.coprod L)) :
    ∃ V : Set Domain, IsOpen V ∧ (0 : Domain) ∈ V ∧ V ⊆ J.jointRegion ∧
      ∀ q ∈ V, (J.actualJointDerivative q).IsFredholm ∧
        Surjective (J.actualJointDerivative q) ∧
        (J.actualJointDerivative q).index = C.linearization.index + (n : ℤ) ∧
        (J.actualStateDerivative q).IsFredholm ∧
        (J.actualStateDerivative q).index = C.linearization.index := by
  let D := C.linearization.coprod L
  have hD : D.IsFredholm := hFred.coprod_of_finiteDimensional L
  let _ : FiniteDimensional ℝ C.linearization.ker := hFred.finite_ker
  let _ : FiniteDimensional ℝ (Raw ⧸ C.linearization.range) := hFred.finite_coker
  have hDim : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have hI : D.index = C.linearization.index + (n : ℤ) := by
    simpa only [hDim] using ContinuousLinearMap.index_coprod C.linearization L
  have hS : HasStrictFDerivAt J.sectionMap D (0 : Domain) := by
    change HasStrictFDerivAt J.sectionMap (C.linearization.coprod L) (0 : Domain)
    rw [← J.actualJointDerivative_zero]
    exact J.hasStrictFDerivAt_section 0 J.zero_mem_jointRegion
  have hRange : D.range = ⊤ := LinearMap.range_eq_top.2 hOn
  have hKer : D.ker.ClosedComplemented := hD.closedComplemented_ker
  let IFT := hS.implicitCoordSource hRange hKer
  let SD : Set (Domain →L[ℝ] Raw) :=
    {A' | A'.IsFredholm ∧ A'.index = C.linearization.index + (n : ℤ)}
  let SS : Set (State →L[ℝ] Raw) :=
    {A' | A'.IsFredholm ∧ A'.index = C.linearization.index}
  let VD := J.jointRegion ∩ J.actualJointDerivative ⁻¹' SD
  let VS := J.jointRegion ∩ J.actualStateDerivative ⁻¹' SS
  have hVD : IsOpen VD :=
    J.actualJointDerivative_smooth.continuousOn.isOpen_inter_preimage J.isOpen_jointRegion
      (isOpen_setOf_isFredholm_index_eq (C.linearization.index + (n : ℤ)))
  have hVS : IsOpen VS :=
    J.actualStateDerivative_smooth.continuousOn.isOpen_inter_preimage J.isOpen_jointRegion
      (isOpen_setOf_isFredholm_index_eq C.linearization.index)
  have hzD : (0 : Domain) ∈ VD := ⟨J.zero_mem_jointRegion, by
    change (J.actualJointDerivative 0).IsFredholm ∧
      (J.actualJointDerivative 0).index = C.linearization.index + (n : ℤ)
    rw [J.actualJointDerivative_zero]
    exact ⟨hD,hI⟩⟩
  have hzS : (0 : Domain) ∈ VS := ⟨J.zero_mem_jointRegion, by
    change (J.actualStateDerivative 0).IsFredholm ∧
      (J.actualStateDerivative 0).index = C.linearization.index
    rw [J.actualStateDerivative_zero]
    exact ⟨hFred,rfl⟩⟩
  refine ⟨(VD ∩ VS) ∩ IFT, (hVD.inter hVS).inter (hS.isOpen_implicitCoordSource hRange hKer),
    ⟨⟨hzD,hzS⟩, hS.mem_implicitCoordSource hRange hKer⟩, fun _ hq ↦ hq.1.1.1, ?_⟩
  intro q hq
  have hTotal : (J.actualJointDerivative q).IsFredholm ∧
      (J.actualJointDerivative q).index = C.linearization.index + (n : ℤ) := hq.1.1.2
  have hPartial : (J.actualStateDerivative q).IsFredholm ∧
      (J.actualStateDerivative q).index = C.linearization.index := hq.1.2.2
  exact ⟨hTotal.1, hS.surjective_of_mem_implicitCoordSource hRange hKer hq.2
    (J.hasStrictFDerivAt_section q hq.1.1.1).hasFDerivAt, hTotal.2, hPartial.1,hPartial.2⟩

end CobordismFixedBoundaryFiniteJointSection

end JainFirst.Pairwise
