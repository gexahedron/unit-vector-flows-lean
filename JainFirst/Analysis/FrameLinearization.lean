module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# The first-jet product rule for an actual change of frame

The vertical Jacobians represent the same physical variation. Their
ordinary derivative identity transports both first-derivative slots and
the full common zeroth-order physical linearization.
-/

public noncomputable section

open Filter
open scoped Topology

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {Z V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A first-order physical operator read in its input and output frames. -/
@[expose] def framedFirstJet (U : Z → V →L[ℝ] W) (R : Z → W →L[ℝ] V)
    (J C : W →L[ℝ] W) (ds dt : Z) (z : Z) (v vs vt : V) : V :=
  R z (U z vs + fderiv ℝ U z ds v +
    J (U z vt + fderiv ℝ U z dt v) + C (U z v))

/-- An actual change of vertical and output frames carries the complete
first jet, including both derivatives of the change-of-frame matrix. -/
theorem framedFirstJet_change
    {U U' : Z → V →L[ℝ] W} {R R' : Z → W →L[ℝ] V}
    {A : Z → V →L[ℝ] V} {z : Z}
    (hU' : DifferentiableAt ℝ U' z) (hA : DifferentiableAt ℝ A z)
    (hU : (fun w ↦ (U' w).comp (A w)) =ᶠ[𝓝 z] U)
    (hR : R' z = (A z).comp (R z))
    (J C : W →L[ℝ] W) (ds dt : Z) (v vs vt : V) :
    framedFirstJet U' R' J C ds dt z (A z v)
        (fderiv ℝ A z ds v + A z vs) (fderiv ℝ A z dt v + A z vt) =
      A z (framedFirstJet U R J C ds dt z v vs vt) := by
  have hv (a : V) : U' z (A z a) = U z a :=
    DFunLike.congr_fun hU.self_of_nhds a
  have hd : fderiv ℝ (fun w ↦ (U' w).comp (A w)) z = fderiv ℝ U z :=
    hU.fderiv_eq
  rw [(hU'.hasFDerivAt.clm_comp hA.hasFDerivAt).fderiv] at hd
  have hjet (d : Z) (a : V) :
      U' z (fderiv ℝ A z d a) + fderiv ℝ U' z d (A z a) = fderiv ℝ U z d a := by
    exact DFunLike.congr_fun (DFunLike.congr_fun hd d) a
  have hsum (d : Z) (a : V) :
      U' z (fderiv ℝ A z d v + A z a) + fderiv ℝ U' z d (A z v) =
        U z a + fderiv ℝ U z d v := by
    rw [map_add, hv, ← hjet d v]
    abel
  unfold framedFirstJet
  rw [hsum ds vs, hsum dt vt, hv, hR]
  rfl

end JainFirst.Analysis
