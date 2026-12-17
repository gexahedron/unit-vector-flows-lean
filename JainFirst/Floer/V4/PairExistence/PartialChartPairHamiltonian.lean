module

public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateResidual
public import JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! The fixed-time Hamiltonian pair in one actual manifold chart. -/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} (A : StripData σ)
  (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)

/-- The actual target structure at one fixed domain time, in the chosen chart. -/
@[expose] def partialChartPairStructure (t : ℝ) : E → E →L[ℝ] E :=
  (A.complexStructure.freezeSmooth t).chartPushforward ψ.toOpenPartialHomeomorph

/-- The pushforward of the actual Hamiltonian field at one fixed domain time. -/
@[expose] def partialChartHamiltonianVectorField (t : ℝ) (y : E) : E :=
  mfderiv I 𝓘(ℝ, E) ψ (ψ.symm y) (chordVectorField A t (ψ.symm y))

theorem partialChartFrame_pairStructure (t : ℝ) {x : M} (hx : x ∈ ψ.source)
    (v : TangentSpace I x) :
    partialChartFrame ψ x hx (A.complexStructure.tangentEndomorphism (t, x) v) =
      partialChartPairStructure A ψ t (ψ x) (partialChartFrame ψ x hx v) := by
  have h := partialChartFrame_structure (A.complexStructure.freezeSmooth t) ψ hx v
  have hFreeze : ((A.complexStructure.freeze t).toEndomorphism x) v =
      A.complexStructure.tangentEndomorphism (t, x) v :=
    A.complexStructure.freeze_apply t x v
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism, hFreeze] at h
  exact h

theorem partialChartFrame_chordVectorField (t : ℝ) {x : M} (hx : x ∈ ψ.source) :
    partialChartFrame ψ x hx (chordVectorField A t x) =
      partialChartHamiltonianVectorField A ψ t (ψ x) := by
  let V (p : M) : E := mfderiv I 𝓘(ℝ, E) ψ p (chordVectorField A t p)
  have h : partialChartFrame ψ x hx (chordVectorField A t x) = V x :=
    DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ x hx) _
  exact h.trans (congrArg V (ψ.left_inv hx).symm)

theorem contDiffOn_partialChartPairStructure [I.Boundaryless] (t : ℝ) :
    ContDiffOn ℝ ∞ (partialChartPairStructure A ψ t) ψ.target :=
  contDiffOn_partialChartStructure (A.complexStructure.freezeSmooth t) ψ

theorem contDiffOn_partialChartHamiltonianVectorField [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) (t : ℝ) :
    ContDiffOn ℝ ∞ (partialChartHamiltonianVectorField A ψ t) ψ.target := by
  let X (x : M) : TangentBundle I M := ⟨x, chordVectorField A t x⟩
  have hX : ContMDiff I I.tangent ∞ X :=
    (chordVectorField_smooth A hσ).comp (contMDiff_const.prodMk contMDiff_id)
  have hψX : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞ (X ∘ ψ.symm) ψ.target :=
    hX.comp_contMDiffOn ψ.symm.contMDiffOn
  have hψ := ψ.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    ψ.open_source.uniqueMDiffOn
  have hMap : MapsTo (X ∘ ψ.symm) ψ.target ((π E (TangentSpace I)) ⁻¹' ψ.source) :=
    fun _ hy ↦ ψ.map_target hy
  have hD := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := ∞)).comp_contMDiffOn
    (hψ.comp hψX hMap)
  apply (contMDiffOn_iff_contDiffOn.1 hD).congr
  intro y hy
  let L : E →L[ℝ] E := mfderivWithin I 𝓘(ℝ, E) ψ ψ.source (ψ.symm y)
  change partialChartHamiltonianVectorField A ψ t y = L (chordVectorField A t (ψ.symm y))
  have hL : L = (mfderiv I 𝓘(ℝ, E) ψ (ψ.symm y) : E →L[ℝ] E) :=
    mfderivWithin_of_mem_nhds (ψ.open_source.mem_nhds (ψ.map_target hy))
  exact (DFunLike.congr_fun hL _).symm

end JainFirst.Floer.V4
