module

public import JainFirst.DiscLinearizationTriangle
public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.Floer.Triangle
import all JainFirst.J0TriangleRotations
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
import all TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars

/-! A fixed smooth affine target chart for each axial disc. Its Euclidean
coordinates are the very coordinates used by the weak boundary and
Cauchy–Riemann operators. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3300000

local notation "V" => TrineComplexCoordinates
local notation "Iℂ" => 𝓘(ℂ, ℂ)

private theorem complexAffine_mem (i : Fin 3) :
    triangleProductChart i ∈ IsManifold.maximalAtlas 𝓘(ℂ, V) ∞ RiemannTrineProduct := by
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  have hA : OnePoint.affineChart ∈ IsManifold.maximalAtlas Iℂ ∞ (OnePoint ℂ) :=
    OnePoint.affineChart_mem_maximalAtlas
  have hI : OnePoint.invChart ∈ IsManifold.maximalAtlas Iℂ ∞ (OnePoint ℂ) :=
    OnePoint.invChart_mem_maximalAtlas
  let : IsManifold (ModelWithCorners.prod Iℂ Iℂ) ∞ (OnePoint ℂ × OnePoint ℂ) :=
    IsManifold.prod (I := Iℂ) (I' := Iℂ) (OnePoint ℂ) (OnePoint ℂ)
  fin_cases i
  · exact IsManifold.mem_maximalAtlas_prod hI (IsManifold.mem_maximalAtlas_prod hA hA)
  · exact IsManifold.mem_maximalAtlas_prod hA (IsManifold.mem_maximalAtlas_prod hI hA)
  · exact IsManifold.mem_maximalAtlas_prod hA (IsManifold.mem_maximalAtlas_prod hA hI)

private def complexAffineTriangleChart (i : Fin 3) :
    PartialDiffeomorph 𝓘(ℂ, V) 𝓘(ℂ, V) RiemannTrineProduct V ∞ :=
  { toPartialEquiv := (triangleProductChart i).toPartialEquiv
    open_source := (triangleProductChart i).open_source
    open_target := (triangleProductChart i).open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (complexAffine_mem i)
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (complexAffine_mem i) }

/-- The actual axial target chart is the inverse fixed target rotation
followed by the indicated product Riemann chart. -/
def axialAffineChart (i : Fin 3) :
    PartialDiffeomorph triangleModel 𝓘(ℝ, V) TrineProduct V ∞ :=
  ((triangleProjectiveRotation (normalizeRotation i)).symm.toPartialDiffeomorph.trans
    triangleCoordinates.toPartialDiffeomorph).trans ((complexAffineTriangleChart i).restrictScalars ℝ)

theorem axialAffineChart_target (i : Fin 3) : (axialAffineChart i).target = univ := by
  rw [axialAffineChart, PartialDiffeomorph.trans_target]
  have hu : (((triangleProjectiveRotation (normalizeRotation i)).symm.toPartialDiffeomorph.trans
      triangleCoordinates.toPartialDiffeomorph).target) = univ := by
    simp [Diffeomorph.toPartialDiffeomorph]
  rw [hu, preimage_univ, inter_univ]
  simpa only [PartialDiffeomorph.restrictScalars, complexAffineTriangleChart] using triangleProductChart_target i

private theorem axialAffineChart_source (i : Fin 3) (p : TrineProduct) :
    p ∈ (axialAffineChart i).source ↔
      triangleCoordinates ((triangleProjectiveRotation (normalizeRotation i)).symm p) ∈
        (triangleProductChart i).source := by
  simp [axialAffineChart, Diffeomorph.toPartialDiffeomorph,
    PartialDiffeomorph.restrictScalars, complexAffineTriangleChart]

/-- The entire physical axial disc is in the evaluation's affine chart. -/
theorem axialDisc_mem_axialAffineChart (i : Fin 3) (z : ℂ) :
    (axialDisc i).map.val z ∈ (axialAffineChart i).source := by
  rw [axialAffineChart_source, axialDisc, triangleRotatedReference_apply,
    Diffeomorph.symm_apply_apply, triangleCoordinates_apply, Homeomorph.symm_apply_apply]
  exact rotatedTrineDisc_mem_triangleProductChart i z

/-- Affine readback identifies the actual axial map with the exact
linear coordinate curve, throughout the source. -/
theorem axialAffineChart_axialDisc (i : Fin 3) (z : ℂ) :
    axialAffineChart i ((axialDisc i).map.val z) = triangleDiscCoordinates i z := by
  simp only [axialAffineChart, PartialDiffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.toPartialDiffeomorph_toPartialEquiv,
    PartialDiffeomorph.restrictScalars_toPartialEquiv, complexAffineTriangleChart]
  change triangleProductChart i (triangleCoordinates
    ((triangleProjectiveRotation (normalizeRotation i)).symm ((axialDisc i).map.val z))) = _
  rw [axialDisc, triangleRotatedReference_apply, Diffeomorph.symm_apply_apply,
    triangleCoordinates_apply, Homeomorph.symm_apply_apply, triangleProductChart_rotatedTrineDisc]

/-- The boundary condition in the fixed affine chart is the actual
rotated trine level used by the Sobolev chart. -/
theorem axialAffineChart_symm_mem_triangle (i : Fin 3) (x : V) :
    (axialAffineChart i).symm x ∈ triangle ↔ triangleChartMoment i x = 0 := by
  rw [triangleChartMoment_eq_zero_iff]
  simp only [axialAffineChart, PartialDiffeomorph.symm_toPartialEquiv, complexAffineTriangleChart]
  change triangleProjectiveRotation (normalizeRotation i)
      (triangleCoordinates.symm ((triangleProductChart i).symm x)) ∈ triangle ↔
    trineMomentCoordinates (riemannTrineToRound ((triangleProductChart i).symm x)) = 0
  have he (y : RiemannTrineProduct) : triangleCoordinates.symm y = riemannTrineToRound y := by
    have h := triangleCoordinates_apply (triangleCoordinates.symm y)
    rw [Diffeomorph.apply_symm_apply] at h
    exact ((congrArg riemannTrineToRound h).trans (riemannTrineToRound.apply_symm_apply _)).symm
  rw [he]
  constructor
  · intro h
    have hh := mapsTo_triangleProjectiveRotation_symm (normalizeRotation i) h
    rwa [Diffeomorph.symm_apply_apply] at hh
  · exact fun h ↦ mapsTo_triangleProjectiveRotation (normalizeRotation i) h

end JainFirst.PaperFaithful.Pearl2.Incidence
