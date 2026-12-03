module

public import JainFirst.Pairwise.TrineArcLabels
public import JainFirst.Pairwise.TrineProductReindex
public import JainFirst.Native.BlockClosedDeterminantMaslov
public import JainFirst.Floer.V4.PairExistence.StripProductTangentPlaneCoordinates
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all JainFirst.Pairwise.TrineArcLabels
import all JainFirst.Pairwise.TrineProductReindex
import all JainFirst.Native.BlockTangentDeterminantSections
import all JainFirst.NativeInterface.V2.Data

/-!
# The native analytic traces are the literal block determinant tangents

The tuple/indexed diffeomorphism maps the actual native lower trine and upper
equator supports to the actual block upper trine and zero-slope torus. The
restriction is a smooth diffeomorphism because the two embeddings are smooth.
Its genuine derivative therefore identifies both brane tangent ranges.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 Native.Slice.Block TiltedTorus TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "P" => Fin 3 → UnitSphere
local notation "V" => Fin 3 → EuclideanSpace ℝ (Fin 2)
local notation "F" => Fin 3 → ℂ
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "K" => stripLabels (vertexTorus 0) trine
local notation "B" => trineArcBrane

/-- The actual native derivative of regrouping into the indexed block. -/
def trineMaslovToIndexed (p : TrineProduct) :
    TangentSpace I₃ p ≃L[ℝ] TangentSpace Iπ (toPi p) :=
  coordinateDiffeomorph.symm.mfderivToContinuousLinearEquiv (by simp) p

theorem trineMaslovToIndexed_apply (p : TrineProduct) (v : TangentSpace I₃ p) :
    trineMaslovToIndexed p v = mfderiv I₃ Iπ toPi p v :=
  DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe
    coordinateDiffeomorph.symm (by simp) (x := p)) v

/-- The same actual derivative preserves both native symplectic forms. -/
theorem trineMaslovToIndexed_area (p : TrineProduct) (v w : TangentSpace I₃ p) :
    (sphereProductForm (Fin 3)).eval₂ (toPi p) (trineMaslovToIndexed p v) (trineMaslovToIndexed p w) =
      trineProductForm.eval₂ p v w := by
  have hTuple (a : TangentSpace I₃ p) :
      (mfderiv Iπ I₃ toTuple (toPi p) (trineMaslovToIndexed p a) : TrineArcFibre) = a := by
    rw [trineMaslovToIndexed_apply, toTuple_derivative, toPi_derivative]
    rfl
  have h := toTuple_area (toPi p) (trineMaslovToIndexed p v) (trineMaslovToIndexed p w)
  change trineProductForm.eval₂ (toTuple (toPi p))
    (show TrineArcFibre from mfderiv Iπ I₃ toTuple (toPi p) (trineMaslovToIndexed p v))
    (show TrineArcFibre from mfderiv Iπ I₃ toTuple (toPi p) (trineMaslovToIndexed p w)) = _ at h
  rw [hTuple, hTuple, toTuple_toPi] at h
  exact h.symm

/-- Native strip label `b` is block label `!b`, literally, not after a
relative class equivalence with an unspecified orientation. -/
theorem trineMaslovToIndexed_mem (b : Bool) (p : TrineProduct) :
    toPi p ∈ K (!b) ↔ p ∈ (B b).support := by
  rw [trineArcBrane_support]
  cases b
  · change toPi p ∈ trine ↔ trineMomentCoordinates p = 0
    exact (trineMomentCoordinates_eq_zero_iff_mem_trine p).symm
  · change toPi p ∈ vertexTorus 0 ↔ p ∈ globalEquators
    simp [globalEquators, vertexTorus, circle, toPi]

local instance trineMaslovBlockCharts (j : Bool) : ChartedSpace (Fin 3 → ℝ) (K j) := by
  cases j
  · exact lowerSupportCharts 0
  · exact upperSupportCharts

theorem trineMaslovBlock_smoothEmbedding (j : Bool) :
    IsSmoothEmbedding Iₜ Iπ ∞ (Subtype.val : K j → P) := by
  cases j
  · let : ChartedSpace (Fin 3 → ℝ) (vertexTorus 0 : Set P) := lowerSupportCharts 0
    exact (lowerSupport_lagrangian 0).isSmoothEmbedding
  · let : ChartedSpace (Fin 3 → ℝ) (trine : Set P) := upperSupportCharts
    exact upperSupport_lagrangian.isSmoothEmbedding

/-- The literal native-to-block restriction is a diffeomorphism for the actual
support atlases, even though their chart presentations are different. -/
def trineMaslovSupportDiffeomorph (b : Bool) :
    letI := (B b).charts
    (B b).carrier ≃ₘ⟮(B b).model, Iₜ⟯ K (!b) := by
  let := (B b).charts
  let e (x : (B b).carrier) : K (!b) :=
    ⟨toPi ((B b).embedding x), (trineMaslovToIndexed_mem b _).mpr ⟨x, rfl⟩⟩
  have hs (y : K (!b)) : toTuple y.val ∈ (B b).support :=
    (trineMaslovToIndexed_mem b _).mp (by rw [toPi_toTuple]; exact y.property)
  let g (y : K (!b)) := (hs y).choose
  have hg (y : K (!b)) : (B b).embedding (g y) = toTuple y.val := (hs y).choose_spec
  have hB := trineArcBrane_isSmoothEmbedding b
  refine ⟨⟨e, g, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    apply hB.isEmbedding.injective
    exact (hg (e x)).trans (toTuple_toPi _)
  · intro y
    apply Subtype.ext
    change toPi ((B b).embedding (g y)) = y.val
    rw [hg, toPi_toTuple]
  · apply (trineMaslovBlock_smoothEmbedding (!b)).contMDiff_iff_comp.mpr
    exact contMDiff_toPi.comp hB.contMDiff
  · apply hB.contMDiff_iff_comp.mpr
    exact (contMDiff_toTuple.comp (trineMaslovBlock_smoothEmbedding (!b)).contMDiff).congr
      (fun y ↦ hg y)

/-- This restriction really is the original regrouping on the actual brane. -/
theorem trineMaslovSupportDiffeomorph_apply (b : Bool) (a : (B b).carrier) :
    (trineMaslovSupportDiffeomorph b a).val = toPi ((B b).embedding a) := rfl

/-- The literal block tangent range, before reading its round complex atlas. -/
def trineMaslovBlockTangent (j : Bool) (p : K j) : Submodule ℝ (TangentSpace Iπ p.val) :=
  (mfderiv Iₜ Iπ (Subtype.val : K j → P) p).range

/-- Regrouping reads exactly the tangent range of the actual block support. -/
theorem trineMaslovToIndexed_tangentAt_iff (b : Bool) (p : TrineProduct) (hp : p ∈ (B b).support)
    (v : TangentSpace I₃ p) :
    trineMaslovToIndexed p v ∈ trineMaslovBlockTangent (!b) ⟨toPi p, (trineMaslovToIndexed_mem b p).mpr hp⟩ ↔
      (B b).TangentAt p v := by
  let := (B b).charts
  change p ∈ range (B b).embedding at hp
  obtain ⟨a, rfl⟩ := hp
  let e := trineMaslovSupportDiffeomorph b
  let x := (B b).embedding a
  let y := e a
  let hB := trineArcBrane_isSmoothEmbedding b
  have he : (Subtype.val : K (!b) → P) ∘ e = toPi ∘ (B b).embedding :=
    funext (trineMaslovSupportDiffeomorph_apply b)
  have h₀ := mfderiv_comp a (contMDiff_toPi.mdifferentiableAt (by simp))
    (hB.contMDiff.mdifferentiableAt (by simp))
  have h₁ := mfderiv_comp a ((trineMaslovBlock_smoothEmbedding (!b)).contMDiff.mdifferentiableAt (by simp))
    (e.contMDiff.mdifferentiableAt (by simp))
  rw [he, h₀] at h₁
  have hRange : ((B b).tangent a).map (trineMaslovToIndexed x).toLinearMap =
      trineMaslovBlockTangent (!b) y := by
    change ((mfderiv (B b).model I₃ (B b).embedding a).range).map
      (trineMaslovToIndexed x).toLinearMap = _
    have hp : (trineMaslovToIndexed x).toContinuousLinearMap = mfderiv I₃ Iπ toPi x :=
      ContinuousLinearMap.ext (trineMaslovToIndexed_apply x)
    rw [← LinearMap.range_comp]
    change ((trineMaslovToIndexed x).toContinuousLinearMap.comp
      (mfderiv (B b).model I₃ (B b).embedding a)).range = _
    rw [hp, h₁]
    exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (e.isInvertible_mfderiv (by simp)).surjective)
  change trineMaslovToIndexed x v ∈ trineMaslovBlockTangent (!b) y ↔ _
  rw [← hRange, tangentAt_iff_mem_tangent (B b) hB.isEmbedding.injective a rfl]
  change trineMaslovToIndexed x v ∈ ((B b).tangent a).map (trineMaslovToIndexed x).toLinearMap ↔ _
  exact ⟨fun ⟨z, hz, heq⟩ ↦ (trineMaslovToIndexed x).injective heq ▸ hz,
    fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- The round form vanishes on the literal block support tangent functions. -/
theorem trineMaslovBlockTangent_isotropic (j : Bool) (p : K j)
    (v : TangentSpace Iπ p.val) (hv : v ∈ trineMaslovBlockTangent j p)
    (w : TangentSpace Iπ p.val) (hw : w ∈ trineMaslovBlockTangent j p) :
    (sphereProductForm (Fin 3)).eval₂ p.val v w = 0 := by
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, rfl⟩ := hw
  cases j
  · let : ChartedSpace (Fin 3 → ℝ) (vertexTorus 0 : Set P) := lowerSupportCharts 0
    exact SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp
      (lowerSupport_lagrangian 0).isLagrangianMap.isIsotropicMap p a b
  · let : ChartedSpace (Fin 3 → ℝ) (trine : Set P) := upperSupportCharts
    exact SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp
      upperSupport_lagrangian.isLagrangianMap.isIsotropicMap p a b

/-- Both original block determinant-plane fields, in their literal label
order (false: zero-slope equator torus, true: trine). -/
def trineMaslovBlockComplexPlane (j : Bool) : K j → Submodule ℝ F :=
  match j with
  | false => lowerComplexTangentPlane 0
  | true => upperComplexTangentPlane

theorem trineMaslovBlockComplexPlane_isRealForm (j : Bool) (p : K j) :
    IsComplexRealForm (trineMaslovBlockComplexPlane j p) := by
  cases j
  · exact lowerComplexTangentPlane_isComplexRealForm 0 p
  · exact upperComplexTangentPlane_isComplexRealForm p

theorem trineMaslovBlockComplexPlane_coordinate_map (j : Bool) (p : K j) :
    trineMaslovBlockComplexPlane j p = (trineMaslovBlockTangent j p).map
      (sphereProductComplexCoordinateFrame (Fin 3) p.val).toLinearMap := by
  have h := sphereProductLabelComplexTangentPlane_eq_coordinate_map Iₜ (K j)
    ((trineMaslovBlock_smoothEmbedding j).contMDiff.mdifferentiable (by simp)) p
  cases j <;> exact h

/-- The section used by the canonical Thom winding is in precisely this
actual round tangent determinant ray. -/
theorem trineMaslovBlockDeterminantSection_ray (j : Bool) (p : K j) :
    blockDeterminantSectionVector 0 j p.val ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm (Fin 3))
        (trineMaslovBlockComplexPlane_isRealForm j p) := by
  cases j
  · exact lowerTangentDeterminantSection_ray 0 p
  · exact upperTangentDeterminantSection_ray p

end JainFirst.Pairwise.TrineAmbient
