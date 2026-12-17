module

public import JainFirst.DiscLinearizationTriangle
public import JainFirst.J0TriangleRotations
public import JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.Floer.Triangle
import all JainFirst.J0TriangleRotations
import all JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation
import all TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Physical trine affine charts after an arbitrary target rotation

The inverse physical rotation carries the entire model disc to its exact
product Riemann coordinates. The chart preserves the literal trine boundary
equation and pushes the actual ambient product complex structure to the
constant coordinate structure. No target-coordinate witness is assumed.
-/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2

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

/-- The actual target chart is the inverse physical target rotation
followed by the indicated product Riemann chart. -/
def trineRotatedAffineChart (i : Fin 3) (g : TriangleRotationGroup) :
    PartialDiffeomorph triangleModel 𝓘(ℝ, V) TrineProduct V ∞ :=
  ((triangleProjectiveRotation g).symm.toPartialDiffeomorph.trans
    triangleCoordinates.toPartialDiffeomorph).trans ((complexAffineTriangleChart i).restrictScalars ℝ)

theorem trineRotatedAffineChart_target (i : Fin 3) (g : TriangleRotationGroup) :
    (trineRotatedAffineChart i g).target = univ := by
  rw [trineRotatedAffineChart, PartialDiffeomorph.trans_target]
  have hu : (((triangleProjectiveRotation g).symm.toPartialDiffeomorph.trans
      triangleCoordinates.toPartialDiffeomorph).target) = univ := by
    simp [Diffeomorph.toPartialDiffeomorph]
  rw [hu, preimage_univ, inter_univ]
  simpa only [PartialDiffeomorph.restrictScalars, complexAffineTriangleChart] using triangleProductChart_target i

private theorem trineRotatedAffineChart_source (i : Fin 3) (g : TriangleRotationGroup) (p : TrineProduct) :
    p ∈ (trineRotatedAffineChart i g).source ↔
      triangleCoordinates ((triangleProjectiveRotation g).symm p) ∈
        (triangleProductChart i).source := by
  simp [trineRotatedAffineChart, Diffeomorph.toPartialDiffeomorph,
    PartialDiffeomorph.restrictScalars, complexAffineTriangleChart]

/-- The entire physically rotated model is in its transported affine chart. -/
theorem rotatedModel_mem_trineRotatedAffineChart (i : Fin 3) (g : TriangleRotationGroup) (z : ℂ) :
    triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z)) ∈
      (trineRotatedAffineChart i g).source := by
  rw [trineRotatedAffineChart_source, Diffeomorph.symm_apply_apply,
    triangleCoordinates_apply, Homeomorph.symm_apply_apply]
  exact rotatedTrineDisc_mem_triangleProductChart i z

/-- The transported chart reads precisely the standard cyclic model coordinates. -/
theorem trineRotatedAffineChart_rotatedModel (i : Fin 3) (g : TriangleRotationGroup) (z : ℂ) :
    trineRotatedAffineChart i g
      (triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z))) =
        triangleDiscCoordinates i z := by
  change triangleProductChart i (triangleCoordinates
    ((triangleProjectiveRotation g).symm
      (triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z))))) = _
  rw [Diffeomorph.symm_apply_apply, triangleCoordinates_apply, Homeomorph.symm_apply_apply,
    triangleProductChart_rotatedTrineDisc]

/-- The boundary condition in the transported affine chart is the actual
rotated trine level used by the Sobolev chart. -/
theorem trineRotatedAffineChart_symm_mem_triangle (i : Fin 3) (g : TriangleRotationGroup) (x : V) :
    (trineRotatedAffineChart i g).symm x ∈ triangle ↔ triangleChartMoment i x = 0 := by
  rw [triangleChartMoment_eq_zero_iff]
  simp only [trineRotatedAffineChart, PartialDiffeomorph.symm_toPartialEquiv, complexAffineTriangleChart]
  change triangleProjectiveRotation g
      (triangleCoordinates.symm ((triangleProductChart i).symm x)) ∈ triangle ↔
    trineMomentCoordinates (riemannTrineToRound ((triangleProductChart i).symm x)) = 0
  have he (y : RiemannTrineProduct) : triangleCoordinates.symm y = riemannTrineToRound y := by
    have h := triangleCoordinates_apply (triangleCoordinates.symm y)
    rw [Diffeomorph.apply_symm_apply] at h
    exact ((congrArg riemannTrineToRound h).trans (riemannTrineToRound.apply_symm_apply _)).symm
  rw [he]
  constructor
  · intro h
    have hh := mapsTo_triangleProjectiveRotation_symm g h
    rwa [Diffeomorph.symm_apply_apply] at hh
  · exact fun h ↦ mapsTo_triangleProjectiveRotation g h

private theorem trineRotatedAffineChart_pseudoholomorphicAt (i : Fin 3) (g : TriangleRotationGroup) {p : TrineProduct}
    (hp : p ∈ (trineRotatedAffineChart i g).source) :
    IsPseudoholomorphicAt triangleProductStructure (SmoothAlmostComplexStructure.ofComplexManifold V V)
      (trineRotatedAffineChart i g) p := by
  let R := triangleProjectiveRotation g
  let J := triangleProductStructure
  have hp' : triangleCoordinates (R.symm p) ∈ (triangleProductChart i).source :=
    (trineRotatedAffineChart_source i g p).1 hp
  have hR : SmoothAlmostComplexStructure.pullback R J = J :=
    pullback_triangleProjectiveRotation_triangleProductStructure _
  have hRs : SmoothAlmostComplexStructure.pullback R.symm J = J := calc
    _ = SmoothAlmostComplexStructure.pullback R.symm (SmoothAlmostComplexStructure.pullback R J) :=
      congrArg (SmoothAlmostComplexStructure.pullback R.symm) hR.symm
    _ = SmoothAlmostComplexStructure.pullback (R.symm.trans R) J :=
      (SmoothAlmostComplexStructure.pullback_trans _ _ _).symm
    _ = J := by rw [Diffeomorph.symm_trans_self, SmoothAlmostComplexStructure.pullback_refl]
  have h₁ : IsPseudoholomorphicAt J J R.symm p := by
    apply isPseudoholomorphicAt_iff_mfderiv.2
    refine ⟨R.symm.mdifferentiable (by simp) p, fun w ↦ ?_⟩
    simpa only [hRs] using SmoothAlmostComplexStructure.mfderiv_pullback_apply R.symm J p w
  let K := SmoothAlmostComplexStructure.ofComplexManifold V RiemannTrineProduct
  have h₂ : IsPseudoholomorphicAt J K triangleCoordinates (R.symm p) :=
    isPseudoholomorphicAt_iff_mfderiv.2 ⟨triangleCoordinates.mdifferentiable (by simp) _,
      SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _⟩
  have h₃ : IsPseudoholomorphicAt K (SmoothAlmostComplexStructure.ofComplexManifold V V)
      (triangleProductChart i) (triangleCoordinates (R.symm p)) :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2 ((contMDiffAt_of_mem_maximalAtlas
      (complexAffine_mem i) hp').mdifferentiableAt (by simp))
  have h : IsPseudoholomorphicAt J (SmoothAlmostComplexStructure.ofComplexManifold V V)
      ((triangleProductChart i) ∘ triangleCoordinates ∘ R.symm) p :=
    IsPseudoholomorphicAt.comp (u := triangleCoordinates ∘ R.symm) h₃ (h₂.comp h₁)
  have hRead : (trineRotatedAffineChart i g : TrineProduct → V) =
      (triangleProductChart i) ∘ triangleCoordinates ∘ R.symm := by
    funext z
    rfl
  rw [hRead]
  exact h

/-- The pushed-forward ambient product structure is standard throughout
the actual affine target chart used by the normalized Sobolev equation. -/
theorem trineRotatedAffineChart_productCoefficient (i : Fin 3) (g : TriangleRotationGroup) (x : V) :
    triangleProductStructure.chartPushforward (trineRotatedAffineChart i g).toOpenPartialHomeomorph x =
      standardComplexEndomorphism := by
  let ψ := trineRotatedAffineChart i g
  have hx : x ∈ ψ.target := by simp [ψ, trineRotatedAffineChart_target]
  have hp := ψ.map_target hx
  have hψ := trineRotatedAffineChart_pseudoholomorphicAt i g hp
  have hD := ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hx
  apply ContinuousLinearMap.ext
  intro w
  rw [← SmoothAlmostComplexStructure.toContMDiff_chartPushforward (n := (⊤ : ℕ∞)),
    ContMDiffAlmostComplexStructure.chartPushforward_apply]
  simp only [SmoothAlmostComplexStructure.toContMDiff_apply,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  let p := ψ.symm.toPartialEquiv x
  let w' := mfderiv 𝓘(ℝ, V) triangleModel ψ.symm x w
  change mfderiv triangleModel 𝓘(ℝ, V) ψ p (triangleProductStructure p w') = _
  have h := hψ.mfderiv_apply_commute w'
  refine h.trans ?_
  have hstd := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := V) (ψ p)
    (mfderiv triangleModel 𝓘(ℝ, V) ψ p w')
  refine hstd.trans ?_
  exact congrArg (fun z : V ↦ Complex.I • z) (hD w)

end JainFirst.PaperFaithful.Pearl2
