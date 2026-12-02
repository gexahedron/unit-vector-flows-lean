module

public import JainFirst.Unconditional.Polygon.Index.PolygonPhaseTransport
public import JainFirst.Floer.DeterminantBoundaryDegree
public import JainFirst.Floer.ComplexDiscCap
import all JainFirst.DeterminantSquareSection

/-! Read a squared determinant ray in an extending round frame. -/

public noncomputable section

open Bundle CategoryTheory Complex Metric Set TauCeti
open scoped unitInterval

namespace JainFirst.Unconditional.Polygon.Index

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]

/-- Pull a nonzero squared determinant ray back through a complex frame
and then read its phase after the simultaneous coordinate change. -/
theorem determinantDirection_eq_maslovPhase
    {L₀ L : Submodule ℝ E} (h₀ : IsComplexRealForm L₀) (hL : IsComplexRealForm L)
    {K₀ K : Submodule ℝ F} (hK₀ : IsComplexRealForm K₀) (hK : IsComplexRealForm K)
    (e : E ≃ₗ[ℂ] F) (A : F ≃ₗ[ℂ] F)
    (href : L₀.map (e.toLinearMap.restrictScalars ℝ) = K₀)
    (hmap : (L.map (e.toLinearMap.restrictScalars ℝ)).map (A.toLinearMap.restrictScalars ℝ) = K)
    {z : ℂ} (hz : z ∈ determinantSquareRay hK₀ hK) {c : ℝ} (hc : 0 < c)
    (w : Circle) (hw : z / LinearMap.det A.toLinearMap ^ 2 = c • (w : ℂ)) :
    (w : ℂ) = h₀.maslovPhase hL := by
  let hE := realForm_map_complexEquiv hL e
  have hdiv := div_detSq_mem_determinantSquareRay hK₀ hE hK A hmap hz
  change z / LinearMap.det A.toLinearMap ^ 2 ∈ (fun r : ℝ ↦ r • hK₀.maslovPhase hE) '' Ioi 0 at hdiv
  obtain ⟨d, hd, hdir⟩ := hdiv
  change d • hK₀.maslovPhase hE = z / LinearMap.det A.toLinearMap ^ 2 at hdir
  have hphase : hK₀.maslovPhase hE = h₀.maslovPhase hL :=
    (hK₀.maslovPhase_congr_left (realForm_map_complexEquiv h₀ e) hE href.symm).trans
      (maslovPhase_map_coordinate_equiv h₀ hL e)
  rw [hphase, hw] at hdir
  let p : Circle := ⟨h₀.maslovPhase hL, mem_sphere_zero_iff_norm.mpr (h₀.norm_maslovPhase hL)⟩
  exact congrArg Subtype.val (direction_eq_of_pos_smul hc hd hdir.symm : w = p)

local notation "P₂" => diskBoundaryPair 2

variable [FiniteDimensional ℂ F]

/-- An extending frame gives the winding direction, and a literal boundary
determinant ray identifies it with the phase of the specified real plane. -/
theorem exists_determinantPhase_readback {B ι : Type} [TopologicalSpace B]
    (C : VectorBundleCore ℂ B F ι) (f : C(closedDisc, B))
    (R : closedDisc → F ≃L[ℂ] F)
    (hR : ∀ v, Continuous (fun p ↦ (⟨f p, R p v⟩ : C.TotalSpace)))
    (W : P₂ ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hbase : ∀ z, (TopPair.Hom.fst W z).proj = f (standardToComplexDisc z))
    {L₀ : Submodule ℝ E} (h₀ : IsComplexRealForm L₀)
    {K₀ : Submodule ℝ F} (hK₀ : IsComplexRealForm K₀)
    (e : E ≃ₗ[ℂ] F)
    (href : L₀.map (e.toLinearMap.restrictScalars ℝ) = K₀) :
    ∃ (phase : C(Circle, Circle)),
      complexLineSectionWinding W complexOrientedDiskClass = Circle.degree phase.toBasedLoop ∧
        ∀ (p : discBoundary) {L : Submodule ℝ E} (hL : IsComplexRealForm L)
          {K : Submodule ℝ F} (hK : IsComplexRealForm K),
          (L.map (e.toLinearMap.restrictScalars ℝ)).map
            (((R (boundaryInclusion p)).toLinearEquiv.toLinearMap).restrictScalars ℝ) = K →
          ((TopPair.Hom.fst W (complexToStandardDisc (boundaryInclusion p))).2 : ℂ) ∈
            determinantSquareRay hK₀ hK →
          (phase p : ℂ) = h₀.maslovPhase hL := by
  let D := squaredDeterminantCore C
  let f₀ := f.comp standardToComplexDisc
  let R₀ (z : (P₂).fst) := R (standardToComplexDisc z)
  let v : C((P₂).fst, D.TotalSpace) :=
    ⟨fun z ↦ ⟨f₀ z, (R₀ z).toContinuousLinearMap.det ^ 2⟩,
      continuous_squaredDeterminantFrame C f₀ R₀
        (fun v ↦ (hR v).comp standardToComplexDisc.continuous)⟩
  have hv (z : (P₂).fst) : (v z).2 ≠ 0 := by
    change LinearMap.det (R₀ z).toLinearEquiv.toLinearMap ^ 2 ≠ 0
    rw [← LinearEquiv.coe_det]
    exact pow_ne_zero 2 (LinearEquiv.det (R₀ z).toLinearEquiv).ne_zero
  obtain ⟨phase,hwind,hread⟩ := exists_lineSectionCoordinateDegree D W v hv hbase
  refine ⟨phase,hwind,fun p L hL K hK hmap hray ↦ ?_⟩
  obtain ⟨c,hc,he⟩ := hread p
  let x := boundaryInclusion p
  let z := complexToStandardDisc x
  let z' := (P₂).map (sphereOneIsoCircleUnlifted.inv p)
  let A := (R x).toLinearEquiv
  have hpoint : z' = z := (complexToStandardDisc_boundary p).symm
  have hC : standardToComplexDisc z' = x :=
    (congrArg standardToComplexDisc hpoint).trans (standardToComplexDisc_complexToStandardDisc x)
  have he₁ : @Eq ℂ (TopPair.Hom.fst W z').2 (TopPair.Hom.fst W z).2 :=
    congrArg (fun y : (P₂).fst ↦ ((TopPair.Hom.fst W y).2 : ℂ)) hpoint
  have he₂ : LinearMap.det (R₀ z').toLinearEquiv.toLinearMap ^ 2 = LinearMap.det A.toLinearMap ^ 2 :=
    congrArg (fun y : closedDisc ↦ LinearMap.det (R y).toLinearEquiv.toLinearMap ^ 2) hC
  change @Div.div ℂ inferInstance (TopPair.Hom.fst W z').2
    (LinearMap.det (R₀ z').toLinearEquiv.toLinearMap ^ 2) = c • (phase p : ℂ) at he
  have hquot : @Div.div ℂ inferInstance (TopPair.Hom.fst W z).2 (LinearMap.det A.toLinearMap ^ 2) =
      c • (phase p : ℂ) :=
    (congrArg₂ (fun s t : ℂ ↦ s / t) he₁ he₂).symm.trans he
  exact determinantDirection_eq_maslovPhase h₀ hL hK₀ hK e A href hmap hray hc (phase p) hquot

end JainFirst.Unconditional.Polygon.Index
