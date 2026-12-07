module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphAlgebra
public import JainFirst.Floer.ContinuationEnergy
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Source graph derivative and the exact original Floer equation under
a domain-dependent fibre gauge. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

local notation "R2" => (ℝ × ℝ)
local notation "Idom" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- The total derivative of the recovered map separates the source
velocity of the fibre gauge and the genuine vertical tangent derivative. -/
theorem graph_recovery_partial_derivatives {w u : R2 → M} {Φ : R2 × M → M} {z : R2}
    (hw : MDifferentiableAt Idom I w z)
    (hΦ : MDifferentiableAt Ig I Φ (z, w z))
    (hrec : u =ᶠ[𝓝 z] fun q ↦ Φ (q, w q)) (a : R2) :
    (mfderiv Idom I u z a : E) =
      (mfderiv Idom I (fun p ↦ Φ (p, w z)) z a : E) +
      (mfderiv I I (fun y ↦ Φ (z, y)) (w z) (mfderiv Idom I w z a) : E) := by
  have hg : MDifferentiableAt Idom Ig (fun q ↦ (q, w q)) z :=
    mdifferentiableAt_id.prodMk hw
  have h := mfderiv_comp z hΦ hg
  have hm : (mfderiv Idom Ig (fun q ↦ (q, w q)) z a : R2 × E) =
      (a, (mfderiv Idom I w z a : E)) := by
    change (mfderiv Idom Ig (fun q ↦ (id q, w q)) z a : R2 × E) = _
    rw [mfderiv_prodMk mdifferentiableAt_id hw, mfderiv_id]
    rfl
  calc
    _ = (mfderiv Idom I (fun q ↦ Φ (q, w q)) z a : E) :=
      DFunLike.congr_fun (hrec.mfderiv_eq (I := Idom) (I' := I)) a
    _ = (mfderiv Ig I Φ (z, w z) (a, mfderiv Idom I w z a) : E) := by
      have h' := DFunLike.congr_fun h a
      change _ = (mfderiv Ig I Φ (z, w z) (mfderiv Idom Ig (fun q ↦ (q, w q)) z a) : E) at h'
      rwa [hm] at h'
    _ = _ := mfderiv_prod_eq_add_apply hΦ

/-- The graph represents precisely the physical inhomogeneous equation:
both directional velocities of the tapered gauge enter the connection. -/
theorem physical_graph_equation {w u : R2 → M} {Φ : R2 × M → M} {z : R2}
    (hw : MDifferentiableAt Idom I w z)
    (hΦ : MDifferentiableAt Ig I Φ (z, w z))
    (hrec : u =ᶠ[𝓝 z] fun q ↦ Φ (q, w q))
    (J : AlmostComplexStructure E) (F : E ≃ₗ[ℝ] E)
    (hF : ∀ v : E, F v = (mfderiv I I (fun y ↦ Φ (z, y)) (w z) v : E))
    (X : E) (hFloer : Sub.sub (α := E) (mfderiv Idom I u z (0, 1)) X =
      J (mfderiv Idom I u z (1, 0))) :
    (mfderiv Idom Ig (fun q ↦ (q, w q)) z (0, 1) : R2 × E) =
      graphStructure (AlmostComplexStructure.product ℝ) (pulledGraphStructure J F)
        (pulledGraphConnection F (mfderiv Idom I (fun p ↦ Φ (p, w z)) z).toLinearMap
          (LinearMap.snd ℝ ℝ ℝ) X)
        (mfderiv Idom Ig (fun q ↦ (q, w q)) z (1, 0)) := by
  have hread (a : R2) :
      (mfderiv Idom Ig (fun q ↦ (q, w q)) z a : R2 × E) =
      (a, (mfderiv Idom I w z a : E)) := by
    change (mfderiv Idom Ig (fun q ↦ (id q, w q)) z a : R2 × E) = _
    rw [mfderiv_prodMk mdifferentiableAt_id hw, mfderiv_id]
    rfl
  rw [hread (0, 1), hread (1, 0)]
  have hJ : (AlmostComplexStructure.product ℝ) ((1 : ℝ), (0 : ℝ)) = (0, 1) := by
    ext <;> simp [AlmostComplexStructure.product]
  have heq := pulledGraph_equation (AlmostComplexStructure.product ℝ) J F
    (mfderiv Idom I (fun p ↦ Φ (p, w z)) z).toLinearMap
    (LinearMap.snd ℝ ℝ ℝ) X ((1 : ℝ), (0 : ℝ))
    (mfderiv Idom I w z (1, 0)) (mfderiv Idom I w z (0, 1)) rfl
    (by rw [hJ]; rfl) (by
      rw [hJ, hF, hF]
      rw [graph_recovery_partial_derivatives hw hΦ hrec (0, 1),
        graph_recovery_partial_derivatives hw hΦ hrec (1, 0)] at hFloer
      exact hFloer)
  rwa [hJ] at heq

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.physical_graph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.physical_graph_equation
