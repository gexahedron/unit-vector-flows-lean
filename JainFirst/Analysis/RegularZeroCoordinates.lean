module

public import TauCeti.Analysis.Fredholm.LevelSet.Smooth

/-!
# Coordinates of the original regular zero set

This is the generic local-chart argument from the `LocalChart` section of
`JainFirst/Pairwise/CobordismFixedBoundaryFiniteJointZeroChart.lean`, using
Tau Ceti's regular level-set chart directly. The original equation and its
kernel are retained, and the chart source lies in the supplied open region.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A regular-level-set chart of the literal zero subtype over an ambient
open neighbourhood, with smooth inverse in the original Banach space. -/
structure RegularZeroCoordinates (f : X → Y) (D : X →L[ℝ] Y)
    (U : Set X) (hzero : f 0 = 0) where
  neighborhood : Set X
  neighborhood_open : IsOpen neighborhood
  neighborhood_zero : (0 : X) ∈ neighborhood
  neighborhood_subset : neighborhood ⊆ U
  chart : OpenPartialHomeomorph ↥{q | f q = 0} ↥D.ker
  chart_source : chart.source = Subtype.val ⁻¹' neighborhood
  chart_origin : chart ⟨0, hzero⟩ = 0
  inverse_origin : chart.symm 0 = ⟨0, hzero⟩
  inverse_smooth : ContDiffOn ℝ ∞
    (fun k ↦ ((chart.symm k : ↥{q | f q = 0}) : X)) chart.target
  inverse_derivative : HasStrictFDerivAt
    (fun k ↦ ((chart.symm k : ↥{q | f q = 0}) : X)) D.ker.subtypeL 0

/-- The complemented-kernel implicit-function theorem constructs actual
coordinates for the original equation on a neighbourhood inside `U`. -/
theorem exists_regularZeroCoordinates
    {f : X → Y} {D : X →L[ℝ] Y} {U : Set X}
    (hU : IsOpen U) (hU₀ : (0 : X) ∈ U) (hCont : ContDiffOn ℝ ∞ f U)
    (hf : HasStrictFDerivAt f D (0 : X)) (hD : D.range = ⊤)
    (hKer : D.ker.ClosedComplemented) (hzero : f 0 = 0) :
    Nonempty (RegularZeroCoordinates f D U hzero) := by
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
    rw [OpenPartialHomeomorph.restrOpen_source,
      show Φ.source = Subtype.val ⁻¹' Ξ.source from levelSetChart_source hf hD hKer hzero]
    rfl
  have hInv : (fun k : ↥D.ker ↦ ((Ψ.symm k : ↥{q | f q = 0}) : X)) =
      (fun k : ↥D.ker ↦ ((Φ.symm k : ↥{q | f q = 0}) : X)) := by
    simp only [Ψ, OpenPartialHomeomorph.coe_restrOpen_symm]
  have hSmooth : ContDiffOn ℝ ∞
      (fun k ↦ ((Ψ.symm k : ↥{q | f q = 0}) : X)) Ψ.target := by
    rw [hInv]
    intro k hk
    have hs : Φ.symm k ∈ Φ.source ∩ S := by
      simpa only [Ψ, OpenPartialHomeomorph.coe_restrOpen_symm,
        OpenPartialHomeomorph.restrOpen_source] using Ψ.map_target hk
    have hr : Φ (Φ.symm k) = k := by
      simpa only [Ψ, OpenPartialHomeomorph.coe_restrOpen,
        OpenPartialHomeomorph.coe_restrOpen_symm] using Ψ.right_inv hk
    have ht : k ∈ Φ.target := hr ▸ Φ.map_source hs.1
    have hv : ((Φ.symm k : ↥{q | f q = 0}) : X) ∈ V := hs.2
    exact (contDiffAt_coe_levelSetChart_symm_of_mem hf hD hKer hzero ht hv.2
      (hCont.contDiffAt (hU.mem_nhds hv.1))).contDiffWithinAt
  have hDer : HasStrictFDerivAt
      (fun k ↦ ((Ψ.symm k : ↥{q | f q = 0}) : X)) D.ker.subtypeL 0 := by
    rw [hInv]
    exact hasStrictFDerivAt_coe_levelSetChart_symm hf hD hKer hzero
  exact ⟨{
    neighborhood := W
    neighborhood_open := hW
    neighborhood_zero := hW₀
    neighborhood_subset := fun _ hq ↦ hq.2.1
    chart := Ψ
    chart_source := hSource
    chart_origin := by
      simpa only [Ψ, OpenPartialHomeomorph.coe_restrOpen] using
        levelSetChart_apply_self hf hD hKer hzero
    inverse_origin := by
      simpa only [Ψ, OpenPartialHomeomorph.coe_restrOpen_symm] using
        levelSetChart_symm_zero hf hD hKer hzero
    inverse_smooth := hSmooth
    inverse_derivative := hDer }⟩

end JainFirst.Analysis
