module

public import JainFirst.Native.BlockC2LowerArea
public import JainFirst.Native.BlockC2UpperArea
public import JainFirst.Native.BlockC2DiscIndices
public import JainFirst.DiscAreaClass
import all JainFirst.Native.BlockC2LowerArea
import all JainFirst.Native.BlockC2UpperArea
import all JainFirst.Native.BlockC2AreaAtlas

/-!
# Sharp actual disc area costs on both block labels

Relative integration agrees with the source integral of every smooth disc.
The exact support monotonicity formulas therefore compute actual disc areas,
and the native Maslov bounds give the sharp two-pi component cost.
-/

public noncomputable section

open TauCeti JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Every smooth disc on the literal lower block support has area pi times its exact Maslov. -/
theorem block_lower_disc_area_eq_pi_mul_maslov (t : ℝ)
    (u : Disc vertexModel (vertexTorus t)) :
    u.area (sphereProductForm (Fin 3)) =
      Real.pi * (Native.BlockG.lowerMaslov t u.relClass : ℝ) := by
  let := lowerSupportCharts t
  let := lowerSupport_isManifold t
  let := lowerSupport_compactSpace t
  rw [DiscAreaComparison.area_eq_relativeArea (lowerSupport_lagrangian t).isSmoothEmbedding
    (sphereProductForm (Fin 3))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Fin 3)).isClosed)
    (lower_form_zero t)]
  exact block_lower_relativeArea_eq_pi_mul_maslov t u.relClass

/-- Every smooth disc on the literal upper block support has area pi times its exact Maslov. -/
theorem block_upper_disc_area_eq_pi_mul_maslov (u : Disc vertexModel trine) :
    u.area (sphereProductForm (Fin 3)) =
      Real.pi * (Native.BlockG.upperMaslov u.relClass : ℝ) := by
  let := upperSupportCharts
  let := upperSupport_isManifold
  let := upperSupport_compactSpace
  rw [DiscAreaComparison.area_eq_relativeArea upperSupport_lagrangian.isSmoothEmbedding
    (sphereProductForm (Fin 3))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Fin 3)).isClosed)
    upper_form_zero]
  exact block_upper_relativeArea_eq_pi_mul_maslov u.relClass

/-- A nonconstant actual lower J0 disc consumes at least two pi of actual area. -/
theorem block_lower_disc_two_pi_le_area {t : ℝ}
    (u : HolomorphicDisc vertexModel (vertexTorus t) (potentialProductStructure (Fin 3)))
    (hu : u.val.Nonconstant) : 2 * Real.pi ≤ u.val.area (sphereProductForm (Fin 3)) := by
  rw [block_lower_disc_area_eq_pi_mul_maslov]
  have h : (2 : ℝ) ≤ Native.BlockG.lowerMaslov t u.val.relClass := by
    exact_mod_cast lower_disc_two_le_maslov u hu
  nlinarith [Real.pi_pos]

/-- A nonconstant actual upper J0 disc consumes at least two pi of actual area. -/
theorem block_upper_disc_two_pi_le_area
    (u : HolomorphicDisc vertexModel trine (potentialProductStructure (Fin 3)))
    (hu : u.val.Nonconstant) : 2 * Real.pi ≤ u.val.area (sphereProductForm (Fin 3)) := by
  rw [block_upper_disc_area_eq_pi_mul_maslov]
  have h : (2 : ℝ) ≤ Native.BlockG.upperMaslov u.val.relClass := by
    exact_mod_cast upper_disc_two_le_maslov u hu
  nlinarith [Real.pi_pos]

end JainFirst.Native.Slice.Block
