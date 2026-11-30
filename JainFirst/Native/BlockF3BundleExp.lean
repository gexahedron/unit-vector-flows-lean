module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Symplectic.AlmostComplex.StructureVariation
public import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Exponentiation of actual bundle endomorphism sections

Exponentiation commutes with conjugation by the actual bundle frames. Thus a
smooth endomorphism section has a smooth fibrewise exponential. This supplies
the global bundle operation needed to reconstruct compatible strip structures
from relative fields, without choosing a global frame for the sphere product.
-/

public noncomputable section

open Bundle Filter Function NormedSpace TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, CompleteSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- A smooth endomorphism field has a smooth actual fibrewise exponential.
The bundle need not admit a global trivialization. -/
theorem contMDiff_endomorphismExp
    {C : ∀ x, V x →L[ℝ] V x}
    (hC : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) x (C x))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) x (exp (C x))) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  have hc := (contMDiffAt_hom_bundle _).1 (hC x₀)
  refine ⟨hc.1, ?_⟩
  have he : ContDiff ℝ ∞ (exp : (F →L[ℝ] F) → F →L[ℝ] F) :=
    contDiff_iff_contDiffAt.2 fun A ↦ (exp_analytic (𝕂 := ℝ) A).contDiffAt
  have h := he.contMDiff.contMDiffAt.comp x₀ hc.2
  apply h.congr_of_eventuallyEq
  let e := trivializationAt F V x₀
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀)]
    with x hx
  dsimp only [Function.comp_apply]
  rw [ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hx,
    ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hx]
  exact (map_exp (e.continuousLinearEquivAt ℝ x hx).conjContinuousAlgEquiv
    (e.continuousLinearEquivAt ℝ x hx).conjContinuousAlgEquiv.continuous (C x))

/-- The fibrewise exponential, as an actual smooth endomorphism section. -/
@[expose] def bundleSectionExp
    (C : Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯) :
    Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯ :=
  ⟨fun x ↦ exp (C x), contMDiff_endomorphismExp C.contMDiff⟩

/-- The constructed section is the ordinary exponential in each actual fibre. -/
@[simp] theorem bundleSectionExp_apply
    (C : Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯) (x : M) :
    bundleSectionExp C x = exp (C x) := rfl

end JainFirst.Native.Slice.Block.F3
