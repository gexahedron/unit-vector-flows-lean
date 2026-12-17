module

public import JainFirst.TangentDeterminantSection
public import JainFirst.DeterminantSquareDisk
public import JainFirst.TrineRelativeDisc
public import JainFirst.RiemannSphereRoundTangent
public import JainFirst.TrineMaslovLoop
public import JainFirst.AntidiagonalMaslov
public import JainFirst.AntidiagonalRelative
import all JainFirst.AntidiagonalRelative
import JainFirst.Antidiagonal
import all TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import all TauCeti.Geometry.Symplectic.Transport
import TauCeti.Geometry.Symplectic.Lagrangian.TotallyReal
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

/-!
# The geometric Maslov sections for the two sphere products

The round products carry the complex tangent atlases of the Riemann-sphere products.
The actual trine and antidiagonal tangent planes give nonzero sections of the squared
determinant lines, and those sections give the relative Maslov homomorphisms.
-/

public noncomputable section

open Bundle CategoryTheory Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iℝ₂" => ModelWithCorners.prod Iℝ Iℝ
local notation "Iℝ₃" => ModelWithCorners.prod Iℝ Iℝ₂
local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) I₂
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "SphereProduct" => (UnitSphere × UnitSphere)

/-- The two sphere factors with their complex structures. -/
abbrev RiemannSphereProduct := OnePoint ℂ × OnePoint ℂ

/-- The usual product charts read in the complex coordinate model. -/
@[reducible] instance riemannSphereProductChartedSpace :
    ChartedSpace (ℂ × ℂ) RiemannSphereProduct :=
  prodChartedSpace ℂ (OnePoint ℂ) ℂ (OnePoint ℂ)

/-- The usual triple product charts read in the complex coordinate model. -/
@[reducible] instance riemannTrineProductChartedSpace :
    ChartedSpace TrineComplexCoordinates RiemannTrineProduct :=
  prodChartedSpace ℂ (OnePoint ℂ) (ModelProd ℂ ℂ) RiemannSphereProduct

local notation "Iℂ" => 𝓘(ℂ, ℂ)
local notation "Iℂ₂" => ModelWithCorners.prod Iℂ Iℂ

private theorem isManifold_riemannSphereProduct_prod :
    IsManifold Iℂ₂ ∞ RiemannSphereProduct :=
  IsManifold.prod (I := Iℂ) (I' := Iℂ) (OnePoint ℂ) (OnePoint ℂ)

/-- The two-sphere product has its product complex manifold structure. -/
instance riemannSphereProductIsManifold : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ RiemannSphereProduct := by
  rw [modelWithCornersSelf_prod]
  exact isManifold_riemannSphereProduct_prod

/-- The trine ambient product has its product complex manifold structure. -/
instance riemannTrineProductIsManifold :
    IsManifold 𝓘(ℂ, TrineComplexCoordinates) ∞ RiemannTrineProduct := by
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  let : IsManifold Iℂ₂ ∞ RiemannSphereProduct := isManifold_riemannSphereProduct_prod
  exact IsManifold.prod (I := Iℂ) (I' := Iℂ₂) (OnePoint ℂ) RiemannSphereProduct

private def sphereDiffeomorph : OnePoint ℂ ≃ₘ⟮Iℝ, 𝓡 2⟯ UnitSphere where
  toEquiv := roundRiemannSphere.toEquiv
  contMDiff_toFun := roundRiemannSphere.contMDiff.of_le (by simp)
  contMDiff_invFun := roundRiemannSphere.symm.contMDiff.of_le (by simp)

private def sphereDiffeomorph₂ : RiemannSphereProduct ≃ₘ⟮Iℝ₂, I₂⟯ SphereProduct where
  toEquiv := sphereDiffeomorph.toEquiv.prodCongr sphereDiffeomorph.toEquiv
  contMDiff_toFun := sphereDiffeomorph.contMDiff.prodMap sphereDiffeomorph.contMDiff
  contMDiff_invFun := sphereDiffeomorph.symm.contMDiff.prodMap sphereDiffeomorph.symm.contMDiff

private def sphereDiffeomorph₃ : RiemannTrineProduct ≃ₘ⟮Iℝ₃, I₃⟯ TrineProduct where
  toEquiv := sphereDiffeomorph.toEquiv.prodCongr sphereDiffeomorph₂.toEquiv
  contMDiff_toFun := sphereDiffeomorph.contMDiff.prodMap sphereDiffeomorph₂.contMDiff
  contMDiff_invFun := sphereDiffeomorph.symm.contMDiff.prodMap sphereDiffeomorph₂.symm.contMDiff

/-- The complex sphere coordinates on the ambient trine product. -/
def trineRiemannCoordinates : C(trinePair.fst, RiemannTrineProduct) :=
  ⟨sphereDiffeomorph₃.symm, sphereDiffeomorph₃.symm.continuous⟩

/-- The complex sphere coordinates on the ambient antidiagonal product. -/
def antidiagonalRiemannCoordinates : C(antidiagonalPair.fst, RiemannSphereProduct) :=
  ⟨sphereDiffeomorph₂.symm, sphereDiffeomorph₂.symm.continuous⟩

/-- The trine coordinates are given by the inverse sphere homeomorphism on each factor. -/
theorem trineRiemannCoordinates_apply (p : TrineProduct) :
    trineRiemannCoordinates p =
      (OnePoint.homeomorphSphere.symm p.1, OnePoint.homeomorphSphere.symm p.2.1,
        OnePoint.homeomorphSphere.symm p.2.2) := by
  change (roundRiemannSphere.symm p.1, roundRiemannSphere.symm p.2.1,
    roundRiemannSphere.symm p.2.2) = _
  simp only [roundRiemannSphere_symm_apply]

/-- The antidiagonal coordinates are given by the inverse sphere homeomorphism on each factor. -/
theorem antidiagonalRiemannCoordinates_apply (p : SphereProduct) :
    antidiagonalRiemannCoordinates p =
      (OnePoint.homeomorphSphere.symm p.1, OnePoint.homeomorphSphere.symm p.2) := by
  change (roundRiemannSphere.symm p.1, roundRiemannSphere.symm p.2) = _
  simp only [roundRiemannSphere_symm_apply]

private def sphereForm : SmoothTwoForm Iℝ (OnePoint ℂ) :=
  (4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm

private theorem sphereForm_nonDegenerate : sphereForm.IsNondegenerate :=
  OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.smul _
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)

private theorem sphereDiffeomorph_pullback :
    SmoothForm.mpullback sphereDiffeomorph sphereDiffeomorph.contMDiff sphereAreaForm =
      sphereForm := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback]
  exact mpullback_roundRiemannSphere_sphereAreaForm

private theorem sphereDiffeomorph₂_pullback :
    SmoothForm.mpullback sphereDiffeomorph₂ sphereDiffeomorph₂.contMDiff
      (sphereAreaForm.prod sphereAreaForm) = sphereForm.prod sphereForm := by
  change SmoothForm.mpullback (Prod.map sphereDiffeomorph sphereDiffeomorph)
    (sphereDiffeomorph.contMDiff.prodMap sphereDiffeomorph.contMDiff)
    (sphereAreaForm.prod sphereAreaForm) = _
  rw [SmoothTwoForm.mpullback_prodMap_prod sphereDiffeomorph.contMDiff
    sphereDiffeomorph.contMDiff, sphereDiffeomorph_pullback]

private theorem sphereDiffeomorph₃_pullback :
    SmoothForm.mpullback sphereDiffeomorph₃ sphereDiffeomorph₃.contMDiff trineProductForm =
      sphereForm.prod (sphereForm.prod sphereForm) := by
  change SmoothForm.mpullback (Prod.map sphereDiffeomorph sphereDiffeomorph₂)
    (sphereDiffeomorph.contMDiff.prodMap sphereDiffeomorph₂.contMDiff)
    (sphereAreaForm.prod (sphereAreaForm.prod sphereAreaForm)) = _
  rw [SmoothTwoForm.mpullback_prodMap_prod sphereDiffeomorph.contMDiff
    sphereDiffeomorph₂.contMDiff, sphereDiffeomorph_pullback, sphereDiffeomorph₂_pullback]

private theorem sphereForm_tames (p : OnePoint ℂ) :
    (sphereForm_nonDegenerate.symplecticFormAt p).Tames
      (AlmostComplexStructure.ofComplexModule ℂ) := by
  intro v hv
  rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  let w : ℂ := v
  change 0 < ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm).eval₂ p w (Complex.I * w)
  rw [SmoothForm.eval₂_smul, smul_eq_mul, OnePoint.eval₂_fubiniStudyForm_I_mul,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (mul_pos (OnePoint.fubiniStudyDensity_pos _) (Complex.normSq_pos.mpr (show w ≠ 0 from hv)))

private theorem prodForm_tames {F G H K M N : Type} [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℂ F] [NormedSpace ℂ G]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {J₁ : ModelWithCorners ℝ F H} {J₂ : ModelWithCorners ℝ G K}
    [IsManifold J₁ ∞ M] [IsManifold J₂ ∞ N]
    {form₁ : SmoothTwoForm J₁ M} {form₂ : SmoothTwoForm J₂ N}
    (hσ : form₁.IsNondegenerate) (hτ : form₂.IsNondegenerate) (p : M × N)
    (h₁ : (hσ.symplecticFormAt p.1).Tames (AlmostComplexStructure.ofComplexModule F))
    (h₂ : (hτ.symplecticFormAt p.2).Tames (AlmostComplexStructure.ofComplexModule G)) :
    ((hσ.prod hτ).symplecticFormAt p).Tames (AlmostComplexStructure.ofComplexModule (F × G)) := by
  let e := (Manifold.tangentSpaceProdEquiv (I := J₁) (J := J₂) p).toLinearEquiv
  let J := AlmostComplexStructure.ofComplexModule (F × G)
  let sympl := (hσ.prod hτ).symplecticFormAt p
  have hω : sympl.transport e = (hσ.symplecticFormAt p.1).prod (hτ.symplecticFormAt p.2) :=
    SmoothTwoForm.IsNondegenerate.symplecticFormAt_prod hσ hτ p
  have hJ : J.transport e =
      (AlmostComplexStructure.ofComplexModule F).prod
        (AlmostComplexStructure.ofComplexModule G) := by
    ext z <;> rfl
  apply (SymplecticForm.tames_transport_iff sympl J e).mp
  rw [hω, hJ]
  exact SymplecticForm.prod_tames h₁ h₂

/-- The trine inclusion expressed in the product complex atlas is real-smooth. -/
theorem contMDiff_trineRiemannEmbedding :
    ContMDiff Iₜ 𝓘(ℝ, TrineComplexCoordinates) ∞
      (fun x : TrineLevel => trineRiemannCoordinates x.val) := by
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  exact sphereDiffeomorph₃.symm.contMDiff.comp
    isLagrangianEmbedding_trineLevel.isImmersion.contMDiff

/-- The antidiagonal inclusion expressed in the product complex atlas is real-smooth. -/
theorem contMDiff_antidiagonalRiemannEmbedding :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun x : UnitSphere => antidiagonalRiemannCoordinates (x, -x)) := by
  rw [modelWithCornersSelf_prod]
  exact sphereDiffeomorph₂.symm.contMDiff.comp
    isLagrangianEmbedding_antidiagonal.isImmersion.contMDiff

/-- The trine tangent plane in the preferred complex tangent coordinates. -/
def trineRiemannTangentPlane (x : TrineLevel) : Submodule ℝ TrineComplexCoordinates :=
  (mfderiv Iₜ 𝓘(ℝ, TrineComplexCoordinates)
    (fun y : TrineLevel => trineRiemannCoordinates y.val) x).toLinearMap.range

/-- The antidiagonal tangent plane in the preferred complex tangent coordinates. -/
def antidiagonalRiemannTangentPlane (x : UnitSphere) : Submodule ℝ (ℂ × ℂ) :=
  (mfderiv (𝓡 2) 𝓘(ℝ, ℂ × ℂ)
    (fun y : UnitSphere => antidiagonalRiemannCoordinates (y, -y)) x).toLinearMap.range

/-- Every trine tangent plane is a real form of the ambient complex tangent space. -/
theorem trineRiemannTangentPlane_isComplexRealForm (x : TrineLevel) :
    IsComplexRealForm (trineRiemannTangentPlane x) := by
  let h₂ := sphereForm_nonDegenerate.prod sphereForm_nonDegenerate
  let h₃ := sphereForm_nonDegenerate.prod h₂
  have hLag : h₃.IsLagrangianMap Iₜ
      (sphereDiffeomorph₃.symm ∘ (Subtype.val : TrineLevel → TrineProduct)) := by
    apply (h₃.isLagrangianMap_diffeomorph_comp_iff
      (hσ₂ := isSymplectic_trineProductForm.isNondegenerate) sphereDiffeomorph₃
      sphereDiffeomorph₃_pullback).mp
    convert isLagrangianEmbedding_trineLevel.isLagrangianMap using 1
    funext y
    exact sphereDiffeomorph₃.apply_symm_apply y.val
  let p := trineRiemannCoordinates x.val
  have ht := prodForm_tames sphereForm_nonDegenerate h₂ p (sphereForm_tames p.1)
    (prodForm_tames sphereForm_nonDegenerate sphereForm_nonDegenerate p.2
      (sphereForm_tames p.2.1) (sphereForm_tames p.2.2))
  unfold trineRiemannTangentPlane
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  have hpoint := SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp hLag x
  exact hpoint.isMaximalTotallyReal_of_tames ht

/-- Every antidiagonal tangent plane is a real form of the ambient complex tangent space. -/
theorem antidiagonalRiemannTangentPlane_isComplexRealForm (x : UnitSphere) :
    IsComplexRealForm (antidiagonalRiemannTangentPlane x) := by
  let h₂ := sphereForm_nonDegenerate.prod sphereForm_nonDegenerate
  have hLag : h₂.IsLagrangianMap (𝓡 2)
      (sphereDiffeomorph₂.symm ∘ fun y : UnitSphere => (y, -y)) := by
    apply (h₂.isLagrangianMap_diffeomorph_comp_iff
      (hσ₂ := isSymplectic_sphereProduct.isNondegenerate) sphereDiffeomorph₂
      sphereDiffeomorph₂_pullback).mp
    convert isLagrangianEmbedding_antidiagonal.isLagrangianMap using 1
    funext y
    exact sphereDiffeomorph₂.apply_symm_apply (y, -y)
  let p := antidiagonalRiemannCoordinates (x, -x)
  have ht := prodForm_tames sphereForm_nonDegenerate sphereForm_nonDegenerate p
    (sphereForm_tames p.1) (sphereForm_tames p.2)
  unfold antidiagonalRiemannTangentPlane
  rw [modelWithCornersSelf_prod]
  have hpoint := SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp hLag x
  exact hpoint.isMaximalTotallyReal_of_tames ht

private theorem trineRiemann_injective_derivative (x : TrineLevel) :
    Function.Injective (mfderiv Iₜ 𝓘(ℝ, TrineComplexCoordinates)
      (fun y : TrineLevel => trineRiemannCoordinates y.val) x) := by
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  exact (sphereDiffeomorph₃.symm.mfderiv_diffeomorph_comp_injective_iff
    (K := Iₜ) (by simp)).2
    (isLagrangianEmbedding_trineLevel.isImmersion.mfderiv_injective (by simp) x)

private theorem antidiagonalRiemann_injective_derivative (x : UnitSphere) :
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ × ℂ)
      (fun y : UnitSphere => antidiagonalRiemannCoordinates (y, -y)) x) := by
  rw [modelWithCornersSelf_prod]
  exact (sphereDiffeomorph₂.symm.mfderiv_diffeomorph_comp_injective_iff
    (K := 𝓡 2) (by simp)).2
    (isLagrangianEmbedding_antidiagonal.isImmersion.mfderiv_injective (by simp) x)

/-- The squared determinant line of the trine product's complex tangent bundle. -/
abbrev trineDeterminantSquareCore :=
  squaredDeterminantCore (pairComplexTangentCore (P := trinePair) (F := TrineComplexCoordinates)
    trineRiemannCoordinates)

/-- The squared determinant line of the two-sphere product's complex tangent bundle. -/
abbrev antidiagonalDeterminantSquareCore :=
  squaredDeterminantCore (pairComplexTangentCore (P := antidiagonalPair) (F := ℂ × ℂ)
    antidiagonalRiemannCoordinates)

open scoped unitInterval in
/-- The reference real form for the trine determinant coordinates. -/
theorem trineDeterminantReference : IsComplexRealForm (trineDiscMaslovLoop 0) :=
  trineDiscMaslovLoop.isMaximalTotallyReal 0

private theorem exists_trineDeterminantSquareSection :
    ∃ sec : ∀ p : TrineProduct, trineDeterminantSquareCore.Fiber p,
      Continuous (fun p => (⟨p, sec p⟩ : trineDeterminantSquareCore.TotalSpace)) ∧
        ∀ x : TrineLevel, (sec x.val : ℂ) ∈ determinantSquareRay trineDeterminantReference
          (trineRiemannTangentPlane_isComplexRealForm x) := by
  let : ChartedSpace (Fin 3 → ℝ) trinePair.snd :=
    inferInstanceAs (ChartedSpace (Fin 3 → ℝ) TrineLevel)
  let : IsManifold Iₜ ∞ trinePair.snd := inferInstanceAs (IsManifold Iₜ ∞ TrineLevel)
  let : CompactSpace trinePair.snd := inferInstanceAs (CompactSpace TrineLevel)
  let : T2Space trinePair.fst := inferInstanceAs (T2Space TrineProduct)
  let : NormalSpace trinePair.fst := inferInstanceAs (NormalSpace TrineProduct)
  let : ParacompactSpace trinePair.fst := inferInstanceAs (ParacompactSpace TrineProduct)
  let : NormalSpace trinePair.snd := inferInstanceAs (NormalSpace TrineLevel)
  let : ParacompactSpace trinePair.snd := inferInstanceAs (ParacompactSpace TrineLevel)
  exact exists_tangentDeterminantSquareSection (P := trinePair) (F := TrineComplexCoordinates)
    (J := Iₜ) trineRiemannCoordinates
    (isCompact_range trinePair.map.hom.continuous).isClosed contMDiff_trineRiemannEmbedding
    trineRiemann_injective_derivative trineRiemannTangentPlane_isComplexRealForm
    trineDeterminantReference

private theorem exists_antidiagonalDeterminantSquareSection :
    ∃ sec : ∀ p : SphereProduct, antidiagonalDeterminantSquareCore.Fiber p,
      Continuous (fun p => (⟨p, sec p⟩ : antidiagonalDeterminantSquareCore.TotalSpace)) ∧
        ∀ x : UnitSphere, (sec (x, -x) : ℂ) ∈ determinantSquareRay
          isMaximalTotallyReal_antidiagonalChartPlane
          (antidiagonalRiemannTangentPlane_isComplexRealForm x) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) antidiagonalPair.snd :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) UnitSphere)
  let : IsManifold (𝓡 2) ∞ antidiagonalPair.snd :=
    inferInstanceAs (IsManifold (𝓡 2) ∞ UnitSphere)
  let : CompactSpace antidiagonalPair.snd := inferInstanceAs (CompactSpace UnitSphere)
  let : T2Space antidiagonalPair.fst := inferInstanceAs (T2Space SphereProduct)
  let : NormalSpace antidiagonalPair.fst := inferInstanceAs (NormalSpace SphereProduct)
  let : ParacompactSpace antidiagonalPair.fst := inferInstanceAs (ParacompactSpace SphereProduct)
  let : NormalSpace antidiagonalPair.snd := inferInstanceAs (NormalSpace UnitSphere)
  let : ParacompactSpace antidiagonalPair.snd := inferInstanceAs (ParacompactSpace UnitSphere)
  exact exists_tangentDeterminantSquareSection (P := antidiagonalPair) (F := ℂ × ℂ) (J := 𝓡 2)
    antidiagonalRiemannCoordinates
    (isCompact_range antidiagonalPair.map.hom.continuous).isClosed
    contMDiff_antidiagonalRiemannEmbedding
    antidiagonalRiemann_injective_derivative antidiagonalRiemannTangentPlane_isComplexRealForm
    isMaximalTotallyReal_antidiagonalChartPlane

/-- The trine section as a map of pairs to the Thom pair of the squared determinant line. -/
def trineDeterminantSquareSection : trinePair ⟶ thomPair ℂ trineDeterminantSquareCore.Fiber :=
  determinantSquareSectionPairMap (C := trineDeterminantSquareCore)
    exists_trineDeterminantSquareSection.choose
    exists_trineDeterminantSquareSection.choose_spec.1
    (fun x => ne_zero_of_mem_determinantSquareRay
      (exists_trineDeterminantSquareSection.choose_spec.2 x))

/-- The antidiagonal section as a map of pairs to the Thom pair of the squared determinant line. -/
def antidiagonalDeterminantSquareSection :
    antidiagonalPair ⟶ thomPair ℂ antidiagonalDeterminantSquareCore.Fiber :=
  determinantSquareSectionPairMap (C := antidiagonalDeterminantSquareCore)
    exists_antidiagonalDeterminantSquareSection.choose
    exists_antidiagonalDeterminantSquareSection.choose_spec.1
    (fun x => ne_zero_of_mem_determinantSquareRay
      (exists_antidiagonalDeterminantSquareSection.choose_spec.2 x))

/-- In preferred tangent coordinates the trine section lies in the ray of the tangent frame. -/
theorem trineDeterminantSquareSection_ray (x : TrineLevel) :
    (TopPair.Hom.fst trineDeterminantSquareSection x.val).2 ∈
      determinantSquareRay trineDeterminantReference
        (trineRiemannTangentPlane_isComplexRealForm x) :=
  exists_trineDeterminantSquareSection.choose_spec.2 x

/-- The antidiagonal section lies in the tangent determinant ray in preferred coordinates. -/
theorem antidiagonalDeterminantSquareSection_ray (x : UnitSphere) :
    (TopPair.Hom.fst antidiagonalDeterminantSquareSection (x, -x)).2 ∈
      determinantSquareRay isMaximalTotallyReal_antidiagonalChartPlane
        (antidiagonalRiemannTangentPlane_isComplexRealForm x) :=
  exists_antidiagonalDeterminantSquareSection.choose_spec.2 x

/-- The trine Thom pair map is a section over the identity of the round product. -/
theorem trineDeterminantSquareSection_proj (p : TrineProduct) :
    (TopPair.Hom.fst trineDeterminantSquareSection p).proj = p := by
  rw [trineDeterminantSquareSection, determinantSquareSectionPairMap_fst_apply]

/-- The antidiagonal Thom pair map is a section over the identity of the round product. -/
theorem antidiagonalDeterminantSquareSection_proj (p : SphereProduct) :
    (TopPair.Hom.fst antidiagonalDeterminantSquareSection p).proj = p := by
  rw [antidiagonalDeterminantSquareSection, determinantSquareSectionPairMap_fst_apply]

/-- The integral relative Maslov homomorphism of the trine. -/
def trineRelativeMaslov : trinePair.singularHomology Zₘ 2 ⟶ Zₘ :=
  complexLineSectionWinding (E := trineDeterminantSquareCore.Fiber) trineDeterminantSquareSection

/-- The integral relative Maslov homomorphism of the antidiagonal. -/
def antidiagonalRelativeMaslov : antidiagonalPair.singularHomology Zₘ 2 ⟶ Zₘ :=
  complexLineSectionWinding (E := antidiagonalDeterminantSquareCore.Fiber)
    antidiagonalDeterminantSquareSection

end JainFirst
