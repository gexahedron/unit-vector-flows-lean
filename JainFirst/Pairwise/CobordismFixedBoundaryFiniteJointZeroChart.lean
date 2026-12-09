module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointNearbyDerivative
public import TauCeti.Analysis.Fredholm.LevelSet.Smooth
import all JainFirst.NativeInterface.V2.StripSpaces

/-!
# A smooth local chart of the actual finite-joint zero set

The Banach implicit-function chart is restricted to the original weighted
region on which the actual equation and its regular derivative are known.
Its inverse is smoothly parametrized by the finite-dimensional kernel of
the original joint derivative, with the exact inclusion derivative.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 100000

section LocalChart

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A local regular-level-set chart, on the actual zero subtype restricted
to an ambient open neighborhood. Its coordinates use the actual kernel. -/
structure CobordismFixedBoundaryFiniteJointZeroChart (f : X → Y) (D : X →L[ℝ] Y)
    (U : Set X) (hzero : f 0 = 0) where
  neighborhood : Set X
  neighborhood_open : IsOpen neighborhood
  neighborhood_zero : (0 : X) ∈ neighborhood
  neighborhood_subset : neighborhood ⊆ U
  chart : OpenPartialHomeomorph ↥{q | f q = 0} ↥D.ker
  chart_source : chart.source = Subtype.val ⁻¹' neighborhood
  chart_origin : chart ⟨0,hzero⟩ = 0
  inverse_origin : chart.symm 0 = ⟨0,hzero⟩
  inverse_smooth : ContDiffOn ℝ ∞ (fun k ↦ ((chart.symm k : ↥{q | f q = 0}) : X)) chart.target
  inverse_derivative : HasStrictFDerivAt
    (fun k ↦ ((chart.symm k : ↥{q | f q = 0}) : X)) D.ker.subtypeL 0

/-- Apply the exact implicit-function chart of the original equation,
discarding the artificial values outside its verified open region. -/
private theorem fixedBoundary_finiteJoint_localChart_of_split
    {f : X → Y} {D : X →L[ℝ] Y} {U : Set X}
    (hU : IsOpen U) (hU₀ : (0 : X) ∈ U) (hCont : ContDiffOn ℝ ∞ f U)
    (hf : HasStrictFDerivAt f D (0 : X)) (hD : D.range = ⊤)
    (hKer : D.ker.ClosedComplemented) (hzero : f 0 = 0) :
    Nonempty (CobordismFixedBoundaryFiniteJointZeroChart f D U hzero) := by
  let Φ := levelSetChart hf hD hKer hzero
  let Ξ := hf.implicitToOpenPartialHomeomorphOfComplemented f D hD hKer
  let Ω := hf.implicitCoordSource hD hKer
  let V := U ∩ Ω
  have hV : IsOpen V := hU.inter (hf.isOpen_implicitCoordSource hD hKer)
  have hV₀ : (0 : X) ∈ V := ⟨hU₀, hf.mem_implicitCoordSource hD hKer⟩
  let W := Ξ.source ∩ V
  have hW : IsOpen W := Ξ.open_source.inter hV
  have hW₀ : (0 : X) ∈ W :=
    ⟨hf.mem_implicitToOpenPartialHomeomorphOfComplemented_source hD hKer, hV₀⟩
  let S : Set ↥{q | f q = 0} := Subtype.val ⁻¹' V
  have hS : IsOpen S := hV.preimage continuous_subtype_val
  let Ψ := Φ.restrOpen S hS
  have hSource : Ψ.source = Subtype.val ⁻¹' W := by
    change (Φ.restrOpen S hS).source = _
    rw [OpenPartialHomeomorph.restrOpen_source, show Φ.source = Subtype.val ⁻¹' Ξ.source from
      levelSetChart_source hf hD hKer hzero]
    rfl
  have hInv : (fun k : ↥D.ker ↦ ((Ψ.symm k : ↥{q | f q = 0}) : X)) =
      (fun k : ↥D.ker ↦ ((Φ.symm k : ↥{q | f q = 0}) : X)) := by
    simp only [Ψ, OpenPartialHomeomorph.coe_restrOpen_symm]
  have hSmooth : ContDiffOn ℝ ∞ (fun k ↦ ((Ψ.symm k : ↥{q | f q = 0}) : X)) Ψ.target := by
    rw [hInv]
    intro k hk
    have hs : Φ.symm k ∈ Φ.source ∩ S := by
      simpa only [Ψ, OpenPartialHomeomorph.coe_restrOpen_symm,
        OpenPartialHomeomorph.restrOpen_source] using Ψ.map_target hk
    have hr : Φ (Φ.symm k) = k := by
      simpa only [Ψ, OpenPartialHomeomorph.coe_restrOpen, OpenPartialHomeomorph.coe_restrOpen_symm]
        using Ψ.right_inv hk
    have ht : k ∈ Φ.target := hr ▸ Φ.map_source hs.1
    have hv : ((Φ.symm k : ↥{q | f q = 0}) : X) ∈ V := hs.2
    exact (contDiffAt_coe_levelSetChart_symm_of_mem hf hD hKer hzero ht hv.2
      (hCont.contDiffAt (hU.mem_nhds hv.1))).contDiffWithinAt
  have hDer : HasStrictFDerivAt
      (fun k ↦ ((Ψ.symm k : ↥{q | f q = 0}) : X)) D.ker.subtypeL 0 := by
    rw [hInv]
    exact hasStrictFDerivAt_coe_levelSetChart_symm hf hD hKer hzero
  exact ⟨{ neighborhood := W
           neighborhood_open := hW
           neighborhood_zero := hW₀
           neighborhood_subset := fun _ hq ↦ hq.2.1
           chart := Ψ
           chart_source := hSource
           chart_origin := by simpa only [Ψ, OpenPartialHomeomorph.coe_restrOpen] using
             levelSetChart_apply_self hf hD hKer hzero
           inverse_origin := by simpa only [Ψ, OpenPartialHomeomorph.coe_restrOpen_symm] using
             levelSetChart_symm_zero hf hD hKer hzero
           inverse_smooth := hSmooth
           inverse_derivative := hDer }⟩

end LocalChart

local instance finiteJointZeroChartFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local instance finiteJointZeroChartModelComplete : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E
local instance finiteJointZeroChartStateComplete : CompleteSpace State :=
  Submodule.topologicalClosure.completeSpace _

namespace CobordismFixedBoundaryFiniteJointSection

variable {B : (Fin n → ℝ) → StripData form} {P : (Fin n → ℝ) → StripLp (E := E) 4}
  {L : (Fin n → ℝ) →L[ℝ] StripLp (E := E) 4} {K : Set (ℝ × M)} {margin : ℝ}
  (J : CobordismFixedBoundaryFiniteJointSection u C B P L K margin)

/-- The origin is a zero of the very same joint equation, by its literal
state-reference slice. -/
theorem sectionMap_zero : J.sectionMap (0 : Domain) = 0 := by
  change J.sectionMap ((0 : State),(0 : Fin n → ℝ)) = 0
  rw [J.state_reference 0 J.zero_mem_slice,
    CobordismFixedBoundarySpatialSectionData.sectionMap, SpatialStripTube.spatialSection_zero]

/-- The actual weighted joint zero set has a local smooth chart at the
original solution. Its kernel dimension is the actual joint index. The
ambient neighborhood lies inside the original chart, with the nearby
regularity and state-index properties of the actual derivative fields. -/
theorem exists_actual_regularZeroChart
    (hFred : C.linearization.IsFredholm) (hOn : Surjective (C.linearization.coprod L)) :
    ∃ V : Set Domain, IsOpen V ∧ (0 : Domain) ∈ V ∧ V ⊆ J.jointRegion ∧
      (∀ q ∈ V, (J.actualJointDerivative q).IsFredholm ∧
        Surjective (J.actualJointDerivative q) ∧
        (J.actualJointDerivative q).index = C.linearization.index + (n : ℤ) ∧
        (J.actualStateDerivative q).IsFredholm ∧
        (J.actualStateDerivative q).index = C.linearization.index) ∧
      FiniteDimensional ℝ (C.linearization.coprod L).ker ∧
      (Module.finrank ℝ (C.linearization.coprod L).ker : ℤ) = C.linearization.index + (n : ℤ) ∧
      Nonempty (CobordismFixedBoundaryFiniteJointZeroChart J.sectionMap (C.linearization.coprod L) V
        J.sectionMap_zero) := by
  obtain ⟨V,hV,hV₀,hVS,hReg⟩ := J.exists_regular_near_origin hFred hOn
  let D := C.linearization.coprod L
  have hD₀ : J.actualJointDerivative (0 : Domain) = D := J.actualJointDerivative_zero
  have hStrict : HasStrictFDerivAt J.sectionMap D (0 : Domain) := by
    rw [← hD₀]
    exact J.hasStrictFDerivAt_section 0 J.zero_mem_jointRegion
  have hD : D.IsFredholm := hFred.coprod_of_finiteDimensional L
  have hSurj : D.range = ⊤ := LinearMap.range_eq_top.2 hOn
  have hDIndex : D.index = C.linearization.index + (n : ℤ) := by
    simpa only [hD₀] using (hReg 0 hV₀).2.2.1
  have hDim : (Module.finrank ℝ D.ker : ℤ) = C.linearization.index + (n : ℤ) :=
    (ContinuousLinearMap.index_of_surjective D hOn).symm.trans hDIndex
  have hSmooth : ContDiffOn ℝ ∞ J.sectionMap V := J.section_smooth_on_region.mono hVS
  exact ⟨V,hV,hV₀,hVS,hReg,hD.finite_ker,hDim,
    fixedBoundary_finiteJoint_localChart_of_split hV hV₀ hSmooth hStrict hSurj
      hD.closedComplemented_ker J.sectionMap_zero⟩

end CobordismFixedBoundaryFiniteJointSection

end JainFirst.Pairwise
