module

public import JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
public import JainFirst.Floer.PolygonFamilyDifferentials
import all JainFirst.NativeInterface.V2.AffineParentFrame
import all JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.Floer.SewingGaugeInverseFamilies

/-! A joint inverse for the literal stable normalizer of the moving affine parent. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.CayleyEnds MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

local notation "B" => SewingParameters T.edges T.bodyCount
local notation "D" => (fun p : B ↦ T.bodyDomains hT (Prod.snd p))
local notation "U" => (fun p : B ↦ T.withComponentDomains (D p))
local notation "hU" => (fun p : B ↦ withComponentDomains_valid hT (D p))

private def normalizedScale (p : B) : ℝ :=
  (triangleCayleyCoordinate normalizedTriangle 2 - triangleCayleyCoordinate normalizedTriangle 1) /
    T.movingAssembledWidth hT D Prod.fst 0 p

private def normalizedShift (p : B) : ℝ :=
  triangleCayleyCoordinate normalizedTriangle 1 -
    T.normalizedScale hT p * (U p).firstFiniteCoordinate (hU p) 0

/-- The exact inverse normalizer on the positive sewn parent of a nontrivial tree. -/
def affineBodyNormalizerInverse (w : B × ℂ) : ℂ :=
  inverseAffineOnDisc (T.normalizedScale hT w.1) (T.normalizedShift hT w.1) w.2

private theorem normalizedScale_pos (p : B) (hp : SewingPositive p) :
    0 < T.normalizedScale hT p :=
  div_pos (sub_pos.mpr (triangleCayleyCoordinate_lt normalizedTriangle))
    (movingAssembledWidth_pos T hT D Prod.fst 0 p (fun e ↦ (hp e).le))

private theorem normalizedSurface_ne_one (p : B) {z : ℂ}
    (hz : z ∈ (T.affineNormalizedBodyParent hT p).val.surface) : z ≠ 1 := by
  have he : (T.affineNormalizedBodyParent hT p).val.puncture 0 = 1 := by
    change Complex.exp ((((T.affineNormalizedBodyParent hT p).val.angle 0 : ℝ) : ℂ) * Complex.I) = 1
    simp only [(T.affineNormalizedBodyParent hT p).property.1, ofReal_zero, zero_mul, Complex.exp_zero]
  intro h
  exact hz.2 ⟨0,he.trans h.symm⟩

/-- The actual inverse automorphism returns normalized surface points to the raw parent. -/
theorem affineBodyNormalizer_inv_mem_surface (p : B) (hp : SewingPositive p) {z : ℂ}
    (hz : z ∈ (T.affineNormalizedBodyParent hT p).val.surface) :
    (stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp)).invFun z ∈
      (T.affineBodyPositiveDomain hT p hp).surface := by
  rw [T.affineNormalizedBodyParent_positive hT p hp] at hz
  exact PolygonDomain.mapsTo_surface_of_punctures
    (stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp)).symm
    (stableNormalizer_inv_puncture (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp)) hz

theorem affineBodyNormalizerInverse_eq_actual (hEdges : 0 < T.edges) (p : B) (hp : SewingPositive p)
    {z : ℂ} (hz : z ∈ (T.affineNormalizedBodyParent hT p).val.surface) :
    T.affineBodyNormalizerInverse hT (p,z) =
      (stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp)).invFun z := by
  let d := T.affineBodyPositiveDomain hT p hp
  let N := stableNormalizer (T.sewnArity_stable hT) d
  let y := N.invFun z
  have hy : y ∈ d.surface := T.affineBodyNormalizer_inv_mem_surface hT p hp hz
  have hO : d.puncture 0 = 1 := by
    rw [← T.affineBodyPositiveRoot_puncture_zero hT p hp]
    exact affineContract_positive_output (U p) (hU p) p hp hEdges
  have hy1 : y ≠ 1 := by
    intro h
    exact hy.2 ⟨0,hO.trans h.symm⟩
  have hCoord : outputHalfPlaneCoordinate d y = halfPlaneCoordinate y := by
    rw [outputHalfPlaneCoordinate, outputFrame_toFun_eq, hO, inv_one, one_mul]
    rfl
  obtain ⟨ha,hW⟩ := T.affineBodyPositiveDomain_anchors hT p hp
  have he := stableNormalizer_eq_normalizeUpperCoordinate (T.sewnArity_stable hT) d hy
  change N.toFun y = _ at he
  rw [N.inverse.2 hz.1, ha, hW, hCoord] at he
  let m := T.normalizedScale hT p
  let b := T.normalizedShift hT p
  let V := (m : ℂ) * halfPlaneCoordinate y + (b : ℂ)
  have he' : z = cayley V := by
    rw [he]
    change cayley (normalizeUpperCoordinate ((U p).firstFiniteCoordinate (hU p) 0)
      ((U p).assembledWidth (hU p) p.1 0) (halfPlaneCoordinate y)) = cayley V
    congr 1
    unfold normalizeUpperCoordinate V b normalizedShift
    change (triangleCayleyCoordinate normalizedTriangle 1 : ℂ) +
      (m : ℂ) * (halfPlaneCoordinate y - ((U p).firstFiniteCoordinate (hU p) 0 : ℂ)) =
      (m : ℂ) * halfPlaneCoordinate y +
      ((triangleCayleyCoordinate normalizedTriangle 1 - m * (U p).firstFiniteCoordinate (hU p) 0 : ℝ) : ℂ)
    push_cast
    ring
  have hV : 0 ≤ V.im := by
    change 0 ≤ ((m : ℂ) * halfPlaneCoordinate y + (b : ℂ)).im
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero]
    exact mul_nonneg (T.normalizedScale_pos hT p hp).le (inverseCayley_im_nonneg hy.1 hy1)
  change inverseAffineOnDisc m b z = y
  apply affineInverse_eq (T.normalizedScale_pos hT p hp) hy1
  rw [he']
  exact inverseCayley_cayley hV

/-- The inverse normalizer formula is ambient-smooth on the actual positive normalized surface. -/
theorem affineBodyNormalizerInverse_contDiffAt (p : B) (hp : SewingPositive p) {z : ℂ}
    (hz : z ∈ (T.affineNormalizedBodyParent hT p).val.surface) :
    ContDiffAt ℝ ∞ (T.affineBodyNormalizerInverse hT) (p,z) := by
  have hw (v : Fin (T.edges + 1)) :=
    movingAssembledWidth_pos T hT D Prod.fst v p (fun e ↦ (hp e).le)
  have hW := contDiffAt_movingAssembledWidth T hT D Prod.fst p
    (affineBody_angleFamily_smooth T hT) (sewingCoordinate_smooth T T.bodyCount) hw 0
  have hM : ContDiffAt ℝ ∞ (T.normalizedScale hT) p :=
    contDiffAt_const.fun_div hW (hw 0).ne'
  let i : Fin (T.arity 0) := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) (hT.1 0)⟩
  have hA : ContDiffAt ℝ ∞ (fun q : B ↦ (U q).firstFiniteCoordinate (hU q) 0) p := by
    change ContDiffAt ℝ ∞ (fun q : B ↦ finiteCoordinate (D q 0) i) p
    exact contDiffAt_finiteCoordinate (affineBody_angleFamily_smooth T hT 0).contDiffAt i
  have hB : ContDiffAt ℝ ∞ (T.normalizedShift hT) p := contDiffAt_const.sub (hM.mul hA)
  exact affineInverse_contDiffAt hM hB (T.normalizedScale_pos hT p hp) hz.1 (T.normalizedSurface_ne_one hT p hz)

theorem affineBodyNormalizerInverse_fderivWithin_actual (hEdges : 0 < T.edges) (p : B) (hp : SewingPositive p)
    {z : ℂ} (hz : z ∈ (T.affineNormalizedBodyParent hT p).val.surface) :
    fderivWithin ℝ (stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp)).invFun
      closedDisc z = fderiv ℝ (fun y ↦ T.affineBodyNormalizerInverse hT (p,y)) z := by
  let N := stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp)
  have hD : ContDiffAt ℝ ∞ (fun y ↦ T.affineBodyNormalizerInverse hT (p,y)) z :=
    (T.affineBodyNormalizerInverse_contDiffAt hT p hp hz).comp z
      ((contDiffAt_const (c := p)).prodMk contDiffAt_id)
  exact discAutomorphism_fderivWithin_eq_formula N.symm
    (fun y hy ↦ (T.affineBodyNormalizerInverse_eq_actual hT hEdges p hp hy).symm)
    hz (hD.differentiableAt (by simp))

end JainFirst.NativeInterface.V2.DomainTree
