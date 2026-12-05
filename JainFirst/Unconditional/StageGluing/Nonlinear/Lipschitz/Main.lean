module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Interfaces
public import JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.CompactClass
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-!
# Package L: uniform fibre Lipschitz bounds on the frame class (`FramedFibreLipschitz`)

For every coefficient section (any axes, core, transport, weight) and every point `z` of the
closed strip with `‖background z‖ ≤ Λ`, the pair (retained background at `z`, tangent direction
map of the core) lies in `frameClass Λ`: the background is the true jet (`background_eq`), whose
raw positions are unit vectors and whose frame matrices are the special orthogonal transport
matrices; the direction map is per-dart isometric and its transport is tangent at the position.
The actual principal coefficient and the Hadamard factor of the actual zeroth residual are the
parametric ones at that pair (`principal_eq_param`,
`fiberHadamardFactor_zerothResidual_eq_param`), so the constants of
`exists_frameClass_fibre_lipschitz` (depending on the axes `a`, the stage complex structure and
`Λ` only) bound both coefficient maps of every framed restored preglue. The frozen statement is
`FramedFibreLipschitz` (`Interfaces.lean`); no hypothesis is added.
-/

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Nonlinear

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The retained background of any coefficient section, at any point of the closed strip where it
is bounded by `Λ`, together with the tangent direction map of the core, lies in the frame class. -/
theorem Lipschitz.background_mem_frameClass {axes : Dart E → Vec3} {s : Finset E}
    (u : MixedStageCompatibleCoreMap G s) (T : StripProductTransport (u.straightened axes))
    {A : StripData (sphereProductForm (Dart E))} {δ : ℝ}
    (C : CoefficientSection G φ axes u T A δ) {Λ : ℝ} {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip)
    (hΛ : ‖C.background z‖ ≤ Λ) :
    (C.background z, Lipschitz.coreDirection G axes u) ∈ Lipschitz.frameClass Λ := by
  have hbg := C.background_eq z hz
  refine ⟨hΛ, fun d ↦ ?_, fun d ↦ ?_, fun w d ↦ ?_⟩
  · rw [hbg]
    exact unitSphere_dotProduct_self
      ((u.straightened axes) (stripParameter z.1, chordParameter z.2) d)
  · rw [hbg]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1
      ((T.coords d).orthogonal (stripParameter z.1, chordParameter z.2))).1
  · rw [hbg]
    exact ⟨Lipschitz.coreDirection_norm G axes u w d,
      Lipschitz.coreDirection_orthogonal G axes u T (stripParameter z.1, chordParameter z.2) w d⟩

/-- **Package L (`nonlinear-estimates--proper-stage`, N1a/N1b).** Uniform fibre Lipschitz bounds
of the two actual coefficient maps of every framed restored preglue along its retained background,
with the radius `r ≤ r₀` and the constant `K` chosen from `(P, s, a, Λ, r₀)` alone. -/
theorem framedFibreLipschitz : FramedFibreLipschitz G φ := by
  intro axes ε F aL P δ _hw s a Λ r₀ hr₀
  obtain ⟨r, hr, K, hK, hLip⟩ :=
    Lipschitz.exists_frameClass_fibre_lipschitz G φ a (P.data s).complexStructure Λ
  refine ⟨min r r₀, lt_min hr hr₀, min_le_right _ _, K, hK, ?_⟩
  intro input middle output u v R B hB z hz x hx y hy
  obtain ⟨hA, -, hΛ⟩ := hB
  have hzc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hmem := Lipschitz.background_mem_frameClass G φ
    (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport
    B.coefficientSection hzc (hΛ z hzc)
  have hx' : x ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r :=
    ball_subset_ball (min_le_left _ _) hx
  have hy' : y ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r :=
    ball_subset_ball (min_le_left _ _) hy
  have hPa : Lipschitz.paramPrincipal G φ B.auxiliaryAxes (P.data s).complexStructure =
      Lipschitz.paramPrincipal G φ a (P.data s).complexStructure := by
    rw [hA]
  have hFa : Lipschitz.paramZerothResidual G φ B.auxiliaryAxes (P.data s).complexStructure =
      Lipschitz.paramZerothResidual G φ a (P.data s).complexStructure := by
    rw [hA]
  rw [Lipschitz.principal_eq_param, Lipschitz.principal_eq_param,
    Lipschitz.fiberHadamardFactor_zerothResidual_eq_param,
    Lipschitz.fiberHadamardFactor_zerothResidual_eq_param, hPa, hFa]
  exact hLip _ hmem x hx' y hy'

end JainFirst.Unconditional.StageGluing.Nonlinear
