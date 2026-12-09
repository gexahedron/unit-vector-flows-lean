module

public import JainFirst.Native.BlockFEnds
public import JainFirst.TiltedTorusEmbeddings
import all JainFirst.Native.BlockFEnds
import all JainFirst.TiltedTorusEmbeddings
import all JainFirst.TiltedTorusTransverse
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Complex.Circle

/-!
# Realization of the block endpoint planes by actual brane maps

The lower map is the existing circle-product parametrization followed by the three
explicit rotations. The upper map is the existing compact regular-level trine
inclusion, read in indexed sphere coordinates. Their ranges are exactly the two
boundary labels. At every corner their actual differential images equal the planes
used in `BlockFEnds`, so that the pair acceptance there uses geometric tangent planes.

These finite-dimensional facts do not assert a nonlinear Sobolev atlas or regularity
of the two-dimensional strip equation.
-/

public noncomputable section

open Function Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

/-- The actual source model of the lower three-torus. -/
abbrev LowerModel := ModelWithCorners.pi (fun _ : Fin 3 ↦ 𝓡 1)

/-- The actual source model of the compact regular-level trine. -/
abbrev UpperModel := 𝓘(ℝ, Fin 3 → ℝ)

/-- The three actual rotations of the circle-product brane parametrization. -/
def lowerParam (t : ℝ) : (Fin 3 → Circle) → (Fin 3 → UnitSphere) :=
  productRotation (fun i ↦ slopeRotation (![0, t, -t] i)) ∘ torusBraneParam

/-- The actual trine inclusion in indexed sphere coordinates. -/
def upperParam (p : TrineLevel) : Fin 3 → UnitSphere := trineLevelCoordinate p

/-- The lower map is smooth for every tilt, without any regularity assumption. -/
theorem contMDiff_lowerParam (t : ℝ) :
    ContMDiff LowerModel vertexModel ∞ (lowerParam t) :=
  (productRotation _).contMDiff.comp contMDiff_torusBraneParam

/-- The upper map is smooth in the existing regular-level atlas. -/
theorem contMDiff_upperParam : ContMDiff UpperModel vertexModel ∞ upperParam :=
  contMDiff_pi_iff.2 contMDiff_trineLevelCoordinate

/-- The lower parametrization covers exactly the actual tilted boundary label. -/
theorem range_lowerParam (t : ℝ) : range (lowerParam t) = vertexTorus t := by
  rw [lowerParam, range_comp, range_torusBraneParam, image_cliffordTorus]
  ext p
  simp [Fin.forall_fin_succ, vertexTorus]

/-- The upper parametrization covers exactly the actual trine boundary label. -/
theorem range_upperParam : range upperParam = trine := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact (trineMomentCoordinates_eq_zero_iff_mem_trine q.val).1 q.property
  · intro hp
    let q : TrineLevel := ⟨(p 0, p 1, p 2),
      (trineMomentCoordinates_eq_zero_iff_mem_trine _).2 (by
        convert hp using 1
        funext i
        fin_cases i <;> rfl)⟩
    refine ⟨q, ?_⟩
    funext i
    fin_cases i <;> rfl

/-- The lower map has injective actual differential. -/
theorem lowerParam_derivative_injective (t : ℝ) (p : Fin 3 → Circle) :
    Injective (mfderiv LowerModel vertexModel (lowerParam t) p) := by
  have hb : Injective (mfderiv LowerModel vertexModel
      (torusBraneParam (D := Fin 3)) p) := by
    intro u w huw
    rw [mfderiv_pi (f := torusBraneParam (D := Fin 3)) (fun _ ↦
      (contMDiff_equatorBraneParam.comp contMDiff_apply).mdifferentiableAt (by simp))] at huw
    funext i
    have happ : MDifferentiableAt LowerModel (𝓡 1) (fun x : Fin 3 → Circle ↦ x i) p :=
      (TauCeti.hasMFDerivAt_apply (I := fun _ : Fin 3 ↦ 𝓡 1) i p).mdifferentiableAt
    have hd := mfderiv_comp (f := fun x : Fin 3 → Circle ↦ x i)
      (g := equatorBraneParam) p (contMDiff_equatorBraneParam.mdifferentiableAt (by simp))
      happ
    have hh := congrFun huw i
    change mfderiv LowerModel (𝓡 2) (equatorBraneParam ∘ fun x ↦ x i) p u =
      mfderiv LowerModel (𝓡 2) (equatorBraneParam ∘ fun x ↦ x i) p w at hh
    rw [hd, TauCeti.mfderiv_apply] at hh
    exact equatorParam_injective_derivative (p i) hh
  rw [lowerParam, mfderiv_comp p ((productRotation _).mdifferentiable (by simp) _)
    (contMDiff_torusBraneParam.mdifferentiableAt (by simp))]
  exact ((productRotation _).isImmersion.mfderiv_injective (by simp) _).comp hb

/-- The upper map has injective actual differential. -/
theorem upperParam_derivative_injective (p : TrineLevel) :
    Injective (mfderiv UpperModel vertexModel upperParam p) := by
  let π : (Fin 3 → UnitSphere) → TrineProduct := fun q ↦ (q 0, q 1, q 2)
  have hπ : ContMDiff vertexModel
      (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) ∞ π :=
    contMDiff_apply.prodMk (contMDiff_apply.prodMk contMDiff_apply)
  have he : π ∘ upperParam = (Subtype.val : TrineLevel → TrineProduct) := rfl
  have hd := mfderiv_comp p (hπ.mdifferentiableAt (by simp))
    (contMDiff_upperParam.mdifferentiableAt (by simp))
  rw [he] at hd
  intro u w huw
  apply isLagrangianEmbedding_trineLevel.isImmersion.mfderiv_injective (by simp) p
  have h := congrArg (mfderiv vertexModel
    (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) π (upperParam p)) huw
  exact (DFunLike.congr_fun hd u).trans (h.trans (DFunLike.congr_fun hd w).symm)

private theorem normalEquations_eq_zero_iff (t : ℝ) (p : Fin 3 → UnitSphere) :
    normalEquations t p = 0 ↔ p ∈ vertexTorus t := by
  rw [funext_iff]
  simp [Fin.forall_fin_succ, normalEquations, normalLinear, vertexTorus, circle,
    sub_eq_zero]

/-- The actual lower differential image lies in the defining-map tangent plane. -/
theorem lowerParam_range_le_tangent (t : ℝ) (p : Fin 3 → Circle) :
    (mfderiv LowerModel vertexModel (lowerParam t) p).range ≤
      lowerTangent t (lowerParam t p) := by
  apply range_le_kernel_of_comp_zero (lowerParam t) (normalEquations t) p
    ((contMDiff_lowerParam t).mdifferentiableAt (by simp))
    (normalEquations_differentiable t _)
  funext q
  apply (normalEquations_eq_zero_iff t _).2
  rw [← range_lowerParam]
  exact mem_range_self q

/-- The actual upper differential image lies in the defining-map tangent plane. -/
theorem upperParam_range_le_tangent (p : TrineLevel) :
    (mfderiv UpperModel vertexModel upperParam p).range ≤ upperTangent (upperParam p) := by
  have hF : MDifferentiableAt vertexModel 𝓘(ℝ, Vec3) vertexSum (upperParam p) := by
    exact MDifferentiableAt.sum (t := Finset.univ)
      fun i _ ↦ sphereRead_differentiable (upperParam p) i
  apply range_le_kernel_of_comp_zero upperParam vertexSum p
    (contMDiff_upperParam.mdifferentiableAt (by simp)) hF
  funext q
  change upperParam q ∈ trine
  rw [← range_upperParam]
  exact mem_range_self q

/-- At each corner, the lower plane is exactly the actual brane tangent image. -/
theorem lowerParam_range_eq_tangent {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Fin 3 → Circle) (hp : lowerParam t p ∈ trine) :
    (mfderiv LowerModel vertexModel (lowerParam t) p).range =
      lowerTangent t (lowerParam t p) := by
  let c : Corner t := ⟨lowerParam t p,
    (range_lowerParam t ▸ mem_range_self p), hp⟩
  apply Submodule.eq_of_le_of_finrank_eq (lowerParam_range_le_tangent t p)
  rw [LinearMap.finrank_range_of_inj (lowerParam_derivative_injective t p),
    (corner_tangent_finrank ht0 ht c).1]
  simp [LowerModel, Module.finrank_pi_fintype]

/-- At each corner, the upper plane is exactly the actual brane tangent image. -/
theorem upperParam_range_eq_tangent {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : TrineLevel) (hp : upperParam p ∈ vertexTorus t) :
    (mfderiv UpperModel vertexModel upperParam p).range = upperTangent (upperParam p) := by
  let c : Corner t := ⟨upperParam p, hp, (range_upperParam ▸ mem_range_self p)⟩
  apply Submodule.eq_of_le_of_finrank_eq (upperParam_range_le_tangent p)
  rw [LinearMap.finrank_range_of_inj (upperParam_derivative_injective p),
    (corner_tangent_finrank ht0 ht c).2]
  simp [UpperModel]

end JainFirst.Native.Slice.Block
