module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Analysis.Complex.Basic

/-!
# Intrinsic marked evaluation on one retained analytic domain

The domain in this record is the actual domain of evaluation.  For a
constant factor it is the full completed source; for an active or assembled
disc it is the kernel of that section's retained normalization.  The map,
operator and admissible neighbourhood are parameters, so an evaluation
witness cannot silently replace any of them.

The lift is expressed in the original intrinsic brane chart.  Kernel
surjectivity concerns the derivative of this very lifted map, not a
topological parametrization of nonlinear zeros.
-/

@[expose] public noncomputable section

open Function Manifold Set Topology
open scoped Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X Y F H N M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]

/-- Literal intrinsic marked evaluation, with its actual derivative onto
the kernel of the specified operator on the specified source. -/
structure GraphDiscNativeEvaluation (I : ModelWithCorners ℝ F H)
    (embed : N → M) (U : Set X) (map : X → ℂ → M) (A : X →L[ℝ] Y) where
  region : Set X
  open_region : IsOpen region
  zero_mem : (0 : X) ∈ region
  region_subset : region ⊆ U
  centre : N
  centre_map : embed centre = map 0 1
  evaluation : X → F
  evaluation_zero : evaluation 0 = 0
  lift : ∀ x ∈ region, ∃ z : N,
    embed z = map x 1 ∧ z ∈ (extChartAt I centre).source ∧
      evaluation x = extChartAt I centre z - extChartAt I centre centre
  derivative : X →L[ℝ] F
  hasFDerivAt_zero : HasFDerivAt evaluation derivative 0
  kernel_onto : ∀ v : F, ∃ x : X, A x = 0 ∧ derivative x = v

namespace GraphDiscNativeEvaluation

variable {I : ModelWithCorners ℝ F H} {embed : N → M}
  {U : Set X} {map : X → ℂ → M} {A : X →L[ℝ] Y}

/-- The retained derivative is the actual Fréchet derivative of the
literal intrinsic evaluation. -/
theorem derivative_eq_fderiv (d : GraphDiscNativeEvaluation I embed U map A) :
    d.derivative = fderiv ℝ d.evaluation 0 := d.hasFDerivAt_zero.fderiv.symm

/-- The literal Fréchet derivative is onto on the same specified kernel. -/
theorem kernel_fderiv_onto (d : GraphDiscNativeEvaluation I embed U map A) :
    ∀ v : F, ∃ x : X, A x = 0 ∧ fderiv ℝ d.evaluation 0 x = v := by
  simpa only [d.hasFDerivAt_zero.fderiv] using d.kernel_onto

/-- Intersect an evaluation neighbourhood with the neighbourhood of the
same physical section, preserving its map, operator and differential. -/
def restrictBase (d : GraphDiscNativeEvaluation I embed U map A)
    (U' : Set X) (hU' : IsOpen U') (h0 : (0 : X) ∈ U') :
    GraphDiscNativeEvaluation I embed U' map A where
  region := d.region ∩ U'
  open_region := d.open_region.inter hU'
  zero_mem := ⟨d.zero_mem, h0⟩
  region_subset := fun _ hx ↦ hx.2
  centre := d.centre
  centre_map := d.centre_map
  evaluation := d.evaluation
  evaluation_zero := d.evaluation_zero
  lift := fun x hx ↦ d.lift x hx.1
  derivative := d.derivative
  hasFDerivAt_zero := d.hasFDerivAt_zero
  kernel_onto := d.kernel_onto

/-- Applying a fixed physical ambient map changes the embedding and the
physical representative together; the intrinsic brane chart is retained. -/
def mapTarget {M' : Type} (d : GraphDiscNativeEvaluation I embed U map A)
    (f : M → M') : GraphDiscNativeEvaluation I (f ∘ embed) U
      (fun x z ↦ f (map x z)) A where
  region := d.region
  open_region := d.open_region
  zero_mem := d.zero_mem
  region_subset := d.region_subset
  centre := d.centre
  centre_map := congrArg f d.centre_map
  evaluation := d.evaluation
  evaluation_zero := d.evaluation_zero
  lift := by
    intro x hx
    obtain ⟨z, hz, hs, he⟩ := d.lift x hx
    exact ⟨z, congrArg f hz, hs, he⟩
  derivative := d.derivative
  hasFDerivAt_zero := d.hasFDerivAt_zero
  kernel_onto := d.kernel_onto

end GraphDiscNativeEvaluation

end JainFirst.NativeInterface.V2
