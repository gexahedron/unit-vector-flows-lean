module

public import JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
public import JainFirst.Unconditional.CrossBlock.Energy.SliceCore
public import JainFirst.Unconditional.CrossBlock.Energy.PairMonotoneDiscs
public import JainFirst.Pairwise.MixedStageCobordismRelativeLowerSection
public import JainFirst.Pairwise.MixedStageCobordismDiscClassPlanarReduction
public import JainFirst.Native.BlockC2RelativeNaturality
import all JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore
import all JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore
import all JainFirst.Native.BlockC2RelativeNaturality
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair

/-!
# The lower label: the planar graph factor contributes nothing

On the literal product the lower label is `L₀ = Γ × range P`, the planar test graph `Γ` times the factor brane
`range P ⊂ Pair × Rest`. Every relative class of `(Xₘ, L₀)` is the image of the relative class of `(Pair × Rest,
range P)` obtained by projection, under the inclusion `ι` at the graph point over `0`
(`mixedStageCobordismLowerProjectionPair_comp_inclusion_homology`). Along `ι`:

* the native product form pulls back to the factor form (`mpullback_lowerInclusion_nativeForm`), so the pair area of
  `ι_* B'` is the factor area of `B'` (`relativeArea_naturality`);
* the full determinant line has the transitions of the factor determinant line (`lineCoreAlong_sliceNested`), and the
  tangent plane of the lower brane at `ι x` is the image of `T Γ × T_x(range P)` under the regrouping of factors
  (`lowerEmbeddedTangent_eq`), whose Maslov phase relative to the full reference is a constant times the phase of
  `T_x(range P)` (`maslovPhase_map_modelEquiv`, `maslovPhase_prod`); hence the disc Maslov number of `ι_* B'` is the
  factor Maslov number of `B'`.

So monotonicity of the factor brane (`LowerFactorMaslovArea`) gives the lower half of `PairDiscMonotone`
(`pairDiscMonotone_lower`).
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable (D : Type) [Fintype D]
local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Rest" => (D → UnitSphere)
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Iₖ" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "hPair" => (isSymplectic_sphereAreaForm.isNondegenerate.prod
  isSymplectic_sphereAreaForm.isNondegenerate)
local notation "F₂" => (ℂ × ℂ)
local notation "Fᵣ" => (D → ℂ)
local notation "Fₘ" => ((ℂ × F₂) × Fᵣ)
local notation "Fₖ" => (F₂ × Fᵣ)
local notation "Yₘ" => ((ℂ × RiemannSphereProduct) × (D → OnePoint ℂ))
local notation "Yₖ" => (RiemannSphereProduct × (D → OnePoint ℂ))
local notation "Yₐ" => (ℂ × (RiemannSphereProduct × (D → OnePoint ℂ)))
local notation "Iᵣ" => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)) 𝓘(ℝ, D → ℂ))
local notation "Iₐ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ)
  (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)) 𝓘(ℝ, D → ℂ)))
local notation "Iₘ'" => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ))) 𝓘(ℝ, D → ℂ))

local instance lowerFactorAmbientCharts : ChartedSpace Fₘ Yₘ :=
  prodChartedSpace (ℂ × F₂) (ℂ × RiemannSphereProduct) Fᵣ (D → OnePoint ℂ)

local instance lowerFactorAmbientManifold : IsManifold 𝓘(ℂ, Fₘ) ∞ Yₘ := by
  rw [modelWithCornersSelf_prod (E := ℂ × F₂) (F := Fᵣ)]
  exact IsManifold.prod (I := 𝓘(ℂ, ℂ × F₂)) (I' := 𝓘(ℂ, Fᵣ))
    (ℂ × RiemannSphereProduct) (D → OnePoint ℂ)

local instance lowerFactorCharts : ChartedSpace Fₖ Yₖ :=
  prodChartedSpace F₂ RiemannSphereProduct Fᵣ (D → OnePoint ℂ)

local instance lowerFactorManifold : IsManifold 𝓘(ℂ, Fₖ) ∞ Yₖ := by
  rw [modelWithCornersSelf_prod (E := F₂) (F := Fᵣ)]
  exact IsManifold.prod (I := 𝓘(ℂ, F₂)) (I' := 𝓘(ℂ, Fᵣ)) RiemannSphereProduct (D → OnePoint ℂ)

/-! ### The lower factor statement -/

/-- The natural complex coordinates of `Pair × Rest`: the round inverse stereographic map on every sphere. -/
def lowerFactorCoordinates : C(Pair × Rest, Yₖ) :=
  ⟨mixedStageCobordismRelativeCompactCoordinates D, (mixedStageCobordismRelativeCompactCoordinates D).continuous⟩

/-- The actual product form of `Pair × Rest`. -/
def lowerFactorForm : SmoothTwoForm Iₖ (Pair × Rest) :=
  (sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)

theorem lowerFactorForm_closed : mextDeriv (lowerFactorForm D).val = 0 :=
  (SmoothForm.isClosed_def _).mp
    ((isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm).prod (sphereProductForm_isSymplectic D)).isClosed

variable {Bₚ Hₚ Nₚ : Type} [NormedAddCommGroup Bₚ] [NormedSpace ℝ Bₚ] [FiniteDimensional ℝ Bₚ]
  [TopologicalSpace Hₚ] {Iₚ : ModelWithCorners ℝ Bₚ Hₚ} [Iₚ.Boundaryless]
  [TopologicalSpace Nₚ] [ChartedSpace Hₚ Nₚ] [IsManifold Iₚ ∞ Nₚ]

/-- **Monotonicity of the lower factor brane** `range P ⊂ Pair × Rest`, read with its product form and the
natural sphere-product determinant core (`FactorMaslovArea`). Not proved here. -/
def LowerFactorMaslovArea (P : SmoothEmbedding Iₚ Iₖ ∞ Nₚ (Pair × Rest))
    (hLag : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap Iₚ
      (P : Nₚ → Pair × Rest)) : Prop :=
  FactorMaslovArea (F := Fₖ) (lowerFactorForm D) (lowerFactorForm_closed D) (lowerFactorCoordinates D) P
    (mpullback_eq_zero_of_isLagrangianMap _ hLag)

/-! ### The tangent plane of the literal lower embedding -/

private def lowerRegroup : Yₐ ≃ₘ⟮Iₐ, Iₘ'⟯ Yₘ :=
  (Diffeomorph.prodAssocOfModels 𝓘(ℝ, ℂ) (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fᵣ) ℂ
    RiemannSphereProduct (D → OnePoint ℂ) ∞).symm

private theorem lowerRegroup_derivative (p : Yₐ) (v : TangentSpace Iₐ p) :
    (mfderiv Iₐ Iₘ' (lowerRegroup D) p v : Fₘ) = ((v.1, v.2.1), v.2.2) := by
  have hg : (lowerRegroup D : Yₐ → Yₘ) =
      fun x ↦ ((x.1, (Prod.fst ∘ Prod.snd) x), (Prod.snd ∘ Prod.snd) x) :=
    funext fun x ↦ Diffeomorph.prodAssocOfModels_symm_apply 𝓘(ℝ, ℂ)
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fᵣ) ℂ RiemannSphereProduct (D → OnePoint ℂ) ∞ x
  rw [hg]
  rw [mfderiv_prodMk (mdifferentiableAt_fst.prodMk
      (mdifferentiableAt_fst.comp p mdifferentiableAt_snd))
    (mdifferentiableAt_snd.comp p mdifferentiableAt_snd),
    mfderiv_prodMk mdifferentiableAt_fst (mdifferentiableAt_fst.comp p mdifferentiableAt_snd)]
  apply Prod.ext
  · apply Prod.ext
    · change mfderiv Iₐ 𝓘(ℝ, ℂ) Prod.fst p v = v.1
      rw [mfderiv_fst]
      rfl
    · change mfderiv Iₐ (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)) (Prod.fst ∘ Prod.snd) p v = v.2.1
      rw [mfderiv_comp_apply p mdifferentiableAt_fst mdifferentiableAt_snd,
        mfderiv_fst, mfderiv_snd]
      rfl
  · change mfderiv Iₐ 𝓘(ℝ, Fᵣ) (Prod.snd ∘ Prod.snd) p v = v.2.2
    rw [mfderiv_comp_apply p mdifferentiableAt_snd mdifferentiableAt_snd,
      mfderiv_snd, mfderiv_snd]
    rfl

/-- The tangent line of the planar test graph. -/
abbrev lowerGraphLine (profile : ℝ → ℝ) (s : ℝ) : Submodule ℝ ℂ :=
  ((mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarParam profile) s : ℝ →L[ℝ] ℂ)).range

/-- The regrouping of complex factors `ℂ × ((ℂ × ℂ) × (D → ℂ)) ≃ (ℂ × (ℂ × ℂ)) × (D → ℂ)`. -/
def lowerRegroupEquiv : (ℂ × Fₖ) ≃L[ℂ] Fₘ := (ContinuousLinearEquiv.prodAssoc ℂ ℂ F₂ Fᵣ).symm

/-- **The tangent plane of the literal lower embedding** is the regrouped product of the tangent line of the
planar graph and the factor plane of `P`. -/
theorem lowerEmbeddedTangent_eq {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (P : SmoothEmbedding Iₚ Iₖ ∞ Nₚ (Pair × Rest)) (p : ℝ × Nₚ) :
    mixedStageCobordismRelativeEmbeddedTangent D (cobordismFixedBoundaryLowerEmbedding hprofile P) p =
      ((lowerGraphLine profile p.1).prod (factorPlane (F := Fₖ) (lowerFactorCoordinates D) P p.2)).map
          ((lowerRegroupEquiv D).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
  let f : ℝ → ℂ := cobordismFixedPlanarParam profile
  let g : Nₚ → Yₖ := mixedStageCobordismRelativeCompactCoordinates D ∘ P
  let f₀ := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f p.1
  let f₁ := mfderiv Iₚ Iᵣ g p.2
  let S := lowerRegroupEquiv D
  have hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ f :=
    (contDiff_cobordismFixedPlanarParam hprofile).contMDiff
  have hg : ContMDiff Iₚ Iᵣ ∞ g :=
    (mixedStageCobordismRelativeCompactCoordinates D).contMDiff.comp P.contMDiff
  have he : mixedStageCobordismRelativeComplexCoordinates D ∘
      (cobordismFixedBoundaryLowerEmbedding hprofile P) = (lowerRegroup D) ∘ Prod.map f g := by
    funext x
    simp only [Function.comp_apply, mixedStageCobordismRelativeComplexCoordinates_apply,
      cobordismFixedBoundaryLowerEmbedding_apply, cylindricalTraceRiemannCoordinates_apply, lowerRegroup,
      Diffeomorph.prodAssocOfModels_symm_apply, Prod.map, f, g,
      mixedStageCobordismRelativeCompactCoordinates_apply]
  have hd : (mfderiv (ModelWithCorners.prod 𝓘(ℝ) Iₚ) 𝓘(ℝ, Fₘ)
      (mixedStageCobordismRelativeComplexCoordinates D ∘ (cobordismFixedBoundaryLowerEmbedding hprofile P))
      p : (ℝ × Bₚ) →L[ℝ] Fₘ) =
      (S.toContinuousLinearMap.restrictScalars ℝ).comp (f₀.prodMap f₁) := by
    rw [he, modelWithCornersSelf_prod (E := ℂ × F₂) (F := Fᵣ),
      modelWithCornersSelf_prod (E := ℂ) (F := F₂), modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    apply ContinuousLinearMap.ext
    intro x
    rw [mfderiv_comp_apply p ((lowerRegroup D).mdifferentiable (by simp) _)
      ((hf.prodMap hg).mdifferentiableAt (by simp)),
      mfderiv_prodMap (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
    exact lowerRegroup_derivative D (Prod.map f g p) ((f₀.prodMap f₁) x)
  rw [mixedStageCobordismRelativeEmbeddedTangent, hd]
  change ((S.toLinearMap.restrictScalars ℝ).comp (f₀.toLinearMap.prodMap f₁.toLinearMap)).range = _
  rw [LinearMap.range_comp, LinearMap.range_prodMap]
  congr 2

/-! ### The factor planes and sections -/

theorem lowerFactorPlane_isRealForm (P : SmoothEmbedding Iₚ Iₖ ∞ Nₚ (Pair × Rest))
    (hLag : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap Iₚ
      (P : Nₚ → Pair × Rest)) (x : Nₚ) :
    IsComplexRealForm (factorPlane (F := Fₖ) (lowerFactorCoordinates D) P x) := by
  have h := mixedStageCobordismRelativeCompactTangent_isRealForm D P hLag x
  unfold factorPlane
  rw [modelWithCornersSelf_prod (E := F₂) (F := Fᵣ), modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  exact h

theorem contMDiff_lowerFactorCoordinates :
    ContMDiff Iₖ 𝓘(ℝ, Fₖ) ∞ (lowerFactorCoordinates D) := by
  rw [modelWithCornersSelf_prod (E := F₂) (F := Fᵣ), modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  exact (mixedStageCobordismRelativeCompactCoordinates D).contMDiff

theorem lowerFactor_mfderiv_injective (P : SmoothEmbedding Iₚ Iₖ ∞ Nₚ (Pair × Rest)) (x : Nₚ) :
    Function.Injective (mfderiv Iₚ 𝓘(ℝ, Fₖ) (lowerFactorCoordinates D ∘ P) x) := by
  rw [modelWithCornersSelf_prod (E := F₂) (F := Fᵣ), modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  exact ((mixedStageCobordismRelativeCompactCoordinates D).mfderiv_diffeomorph_comp_injective_iff
    (K := Iₚ) (by simp)).2 (P.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x)

/-- A fixed real form of the factor model, used as reference for the factor sections. -/
def lowerFactorReference : Submodule ℝ Fₖ :=
  ((ℝ ∙ (1 : ℂ)).prod (ℝ ∙ (1 : ℂ))).prod (sphereProductComplexRealReference D)

theorem lowerFactorReference_isRealForm : IsComplexRealForm (lowerFactorReference D) :=
  (isMaximalTotallyReal_span_one.isMaximalTotallyReal_prod isMaximalTotallyReal_span_one).isMaximalTotallyReal_prod
    (sphereProductComplexRealReference_isComplexRealForm D)

/-! ### Pullback of the native form along the lower inclusion -/

omit [Fintype D] in
theorem mpullback_prodMk_twoForm
    {E H E' H' F K : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {B : ModelWithCorners ℝ F K}
    {L N X : Type} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [TopologicalSpace X] [ChartedSpace K X]
    {f : X → L} {g : X → N} (hf : ContMDiff B I ∞ f) (hg : ContMDiff B J ∞ g)
    (σ : SmoothTwoForm I L) (τ : SmoothTwoForm J N) :
    mpullback B (I.prod J) (fun x ↦ (f x, g x)) (σ.prod τ).val =
      mpullback B I f σ.val + mpullback B J g τ.val := by
  have h := (hf.prodMk hg).mdifferentiable (by simp)
  rw [SmoothTwoForm.prod_def, SmoothForm.add_toRoughForm, SmoothForm.coe_mpullback,
    SmoothForm.coe_mpullback, mpullback_add]
  rw [← mpullback_comp h mdifferentiable_fst, ← mpullback_comp h mdifferentiable_snd]
  rfl

omit [Fintype D] in
theorem mpullback_const_twoForm'
    {E H E' H' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {L N : Type} [TopologicalSpace L] [ChartedSpace H L] [TopologicalSpace N] [ChartedSpace H' N]
    (φ : RoughForm J N ℝ 2) (p : N) :
    mpullback I J (fun _ : L ↦ p) φ = 0 := by
  funext x
  ext v
  rw [mpullback_apply, mfderiv_const]
  exact (φ p).map_zero

/-- The inclusion of the factor at the actual graph point over `0`. -/
def lowerInclusionMap (profile : ℝ → ℝ) : C(Pair × Rest, Xₘ D) :=
  ⟨fun z ↦ ((cobordismFixedPlanarParam profile 0, z.1), z.2), by fun_prop⟩

theorem contMDiff_lowerInclusionMap (profile : ℝ → ℝ) :
    ContMDiff Iₖ (Iₘ D) ∞ (lowerInclusionMap D profile) :=
  (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd

/-- **The native form restricts to the factor form along the lower inclusion.** -/
theorem mpullback_lowerInclusion_nativeForm (profile : ℝ → ℝ) :
    mpullback Iₖ (Iₘ D) (lowerInclusionMap D profile) (nativeForm D).val = (lowerFactorForm D).val := by
  have hι₁ : ContMDiff Iₖ (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) ∞
      (fun z : Pair × Rest ↦ (cobordismFixedPlanarParam profile 0, z.1)) :=
    contMDiff_const.prodMk contMDiff_fst
  change mpullback Iₖ (Iₘ D) (fun z : Pair × Rest ↦ ((cobordismFixedPlanarParam profile 0, z.1), z.2))
    (nativeLiftedCollarForm.prod (sphereProductForm D)).val = _
  rw [mpullback_prodMk_twoForm hι₁ contMDiff_snd, nativeLiftedCollarForm,
    mpullback_prodMk_twoForm contMDiff_const contMDiff_fst, mpullback_const_twoForm', zero_add]
  have hid := mpullback_prodMk_twoForm
    (contMDiff_fst : ContMDiff Iₖ (ModelWithCorners.prod (𝓡 2) (𝓡 2)) ∞ (Prod.fst : Pair × Rest → Pair))
    (contMDiff_snd : ContMDiff Iₖ (sphereProductModel D) ∞ (Prod.snd : Pair × Rest → Rest))
    (sphereAreaForm.prod sphereAreaForm) (sphereProductForm D)
  rw [show (fun x : Pair × Rest ↦ (x.1, x.2)) = id from rfl, mpullback_id] at hid
  exact hid.symm

/-! ### The lower label -/

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

/-- **The lower half of `PairDiscMonotone`, from monotonicity of the factor brane `range P`.** For every relative
class of the literal lower label `Γ × range P`, its pair area is `π` times its disc Maslov number, for sections `C`
carrying the tangent planes of the lower support. -/
theorem pairDiscMonotone_lower {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (P : SmoothEmbedding Iₚ Iₖ ∞ Nₚ (Pair × Rest)) (hClosedP : IsClosed (range P))
    (hLagP : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap Iₚ
      (P : Nₚ → Pair × Rest))
    {L₁ : Set (Xₘ D)} (hj₀ : range j₀ = cobordismFixedBoundaryLower profile (range P))
    (hj₁ : range j₁ = L₁)
    (C : MixedStageCobordismRelativeSections D (stripLabels (cobordismFixedBoundaryLower profile (range P)) L₁))
    (hC₀ : ∀ x (hx : j₀ x ∈ cobordismFixedBoundaryLower profile (range P)),
      C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hP : LowerFactorMaslovArea D P hLagP)
    (B : DiscClass (M := Xₘ D) (stripLabels (cobordismFixedBoundaryLower profile (range P)) L₁ false)) :
    pairDiscArea D j₀ j₁ hj₀ hj₁ hL₀ hL₁ false B = Real.pi * (C.discMaslov false B : ℝ) := by
  let L₀ := cobordismFixedBoundaryLower profile (range P)
  let ιp := mixedStageCobordismLowerInclusionPair profile (range P)
  let πp := mixedStageCobordismLowerProjectionPair profile (range P)
  have h1 : TopPair.singularHomologyMap ιp Zₘ 2 (TopPair.singularHomologyMap πp Zₘ 2 B) = B := by
    rw [← ModuleCat.comp_apply,
      mixedStageCobordismLowerProjectionPair_comp_inclusion_homology profile (range P) hprofile.continuous 2]
    rfl
  obtain ⟨B', rfl⟩ : ∃ B' : DiscClass (M := Pair × Rest) (range P),
      B = TopPair.singularHomologyMap ιp Zₘ 2 B' := ⟨_, h1.symm⟩
  have hvan := mpullback_eq_zero_of_isLagrangianMap _ hLagP
  let ι := lowerInclusionMap D profile
  have hmem (x : range P) : ι x.val ∈ L₀ := mixedStageCobordismLowerInclusion_mapsTo profile (range P) x.property
  -- Area.
  have harea : pairDiscArea D j₀ j₁ hj₀ hj₁ hL₀ hL₁ false (TopPair.singularHomologyMap ιp Zₘ 2 B') =
      factorArea (lowerFactorForm D) (lowerFactorForm_closed D) P hvan B' := by
    let c₀ := pairLabelCharts D j₀ j₁ hj₀ hj₁ 0
    have := pairLabel_isManifold D j₀ j₁ hj₀ hj₁ 0
    have := pairLabel_sigmaCompact D j₀ j₁ hj₀ hj₁ 0
    let cP := factorCharts P
    have := factor_isManifold P
    have := factor_sigmaCompact P
    let gfun : range P → nativeTwoLabels L₀ L₁ 0 := fun x ↦ ⟨ι x.val, hmem x⟩
    have hg : ContMDiff Iₚ (pairBrane D j₀ j₁ 0).model ∞ gfun :=
      (pairLabel_isSmoothEmbedding D j₀ j₁ hj₀ hj₁ 0).contMDiff_iff_comp.mpr
        ((contMDiff_lowerInclusionMap D profile).comp (factor_contMDiff_val P))
    have hnat := relativeArea_naturality (factor_contMDiff_val P) IsEmbedding.subtypeVal
      (pairLabel_isSmoothEmbedding D j₀ j₁ hj₀ hj₁ 0).contMDiff IsEmbedding.subtypeVal
      (contMDiff_lowerInclusionMap D profile) hg (g := gfun) rfl
      (lowerFactorForm D) (lowerFactorForm_closed D) (factor_pullback_zero P _ hvan)
      (nativeForm D) (nativeForm_closed D) (pairLabel_pullback_zero D j₀ j₁ hj₀ hj₁ hL₀ hL₁ 0)
      (mpullback_lowerInclusion_nativeForm D profile)
    have hmap : ιp ≫ TopPair.ofSubsetMap (𝟙 (TopCat.of (Xₘ D))) (stripLabel_mapsTo_nativeTwoLabels D false) =
        continuousRelativePairMap (factor_contMDiff_val P) IsEmbedding.subtypeVal
          (pairLabel_isSmoothEmbedding D j₀ j₁ hj₀ hj₁ 0).contMDiff IsEmbedding.subtypeVal
          (contMDiff_lowerInclusionMap D profile) hg (g := gfun) rfl :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
    have h2 := ConcreteCategory.congr_hom hnat B'
    rw [ModuleCat.comp_apply, ← hmap, TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] at h2
    exact h2
  -- Maslov number.
  let e := lowerFactorCoordinates D
  have hReal := lowerFactorPlane_isRealForm D P hLagP
  obtain ⟨sP, hsP, hrayP⟩ := exists_factorSection e P hClosedP (contMDiff_lowerFactorCoordinates D)
    (lowerFactor_mfderiv_injective D P) hReal (lowerFactorReference_isRealForm D)
  have hpt (x : range P) : ∃ y, P y = x.val := x.property
  choose pre hpre using hpt
  have hnzP : ∀ p : range P, sP p.val ≠ 0 := fun p ↦ by
    rw [← hpre p]
    exact ne_zero_of_mem_determinantSquareRay (hrayP (pre p))
  have hfac := hP _ (lowerFactorReference_isRealForm D) hReal sP hsP hnzP hrayP B'
  let s := determinantSquareSectionPairMap (P := TopPair.ofSubset (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁ false))
    (C := mixedStageCobordismRelativeDeterminantCore D)
    (C.value false) (C.continuous_value false) (C.ne_zero false)
  have hdisc : C.discMaslov false (TopPair.singularHomologyMap ιp Zₘ 2 B') =
      complexLineSectionWinding (ιp ≫ s) B' := by
    change complexLineSectionWinding s (TopPair.singularHomologyMap ιp Zₘ 2 B') = _
    rw [← complexLineSectionWinding_comp s ιp, ModuleCat.comp_apply]
    rfl
  -- The line cores agree along the inclusion.
  have hline : LineCoreAlong (mixedStageCobordismRelativeDeterminantCore D) (coordDetCore (F := Fₖ) e) ι :=
    lineCoreAlong_sliceNested (EW := ℂ) (W := ℂ) (E₁ := F₂) (M₁ := RiemannSphereProduct) (E₂ := Fᵣ)
      (M₂ := D → OnePoint ℂ) (cobordismFixedPlanarParam profile 0)
      ⟨mixedStageCobordismRelativeComplexCoordinates D,
        (mixedStageCobordismRelativeComplexCoordinates D).continuous⟩ e ι (fun x ↦ by
          change mixedStageCobordismRelativeComplexCoordinates D ((cobordismFixedPlanarParam profile 0, x.1), x.2) =
            ((cobordismFixedPlanarParam profile 0, (mixedStageCobordismRelativeCompactCoordinates D x).1),
              (mixedStageCobordismRelativeCompactCoordinates D x).2)
          rw [mixedStageCobordismRelativeComplexCoordinates_apply, cylindricalTraceRiemannCoordinates_apply,
            mixedStageCobordismRelativeCompactCoordinates_apply])
  -- The planes.
  have hℓ : IsComplexRealForm (lowerGraphLine profile 0) :=
    mixedStageCobordismRelativePlanarTangent_isRealForm hprofile 0
  let S := lowerRegroupEquiv D
  have hSR := JainFirst.Native.StripAnalysis.isComplexRealForm_map_modelEquiv S
    (hℓ.isMaximalTotallyReal_prod (lowerFactorReference_isRealForm D))
  let c := (mixedStageCobordismRelativeReference_isRealForm D).maslovPhase hSR
  have hc : c ≠ 0 := IsMaximalTotallyReal.maslovPhase_ne_zero _ _
  have hplane (x : range P) : C.plane false ⟨ι x.val, hmem x⟩ =
      ((lowerGraphLine profile 0).prod (factorPlane (F := Fₖ) e P (pre x))).map
        (S.toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
    have hx₀ : ι x.val ∈ range j₀ := hj₀ ▸ hmem x
    obtain ⟨y, hy⟩ := hx₀
    have hsub : (⟨ι x.val, hmem x⟩ : stripLabels L₀ L₁ false) = ⟨j₀ y, hy ▸ hmem x⟩ := Subtype.ext hy.symm
    rw [hsub, hC₀ y]
    have hlow : j₀ y = cobordismFixedBoundaryLowerEmbedding hprofile P (0, pre x) := by
      rw [hy, cobordismFixedBoundaryLowerEmbedding_apply, hpre x]
      rfl
    have hG := range_mfderiv_comp_eq_of_range_eq j₀.isSmoothEmbedding
      (cobordismFixedBoundaryLowerEmbedding hprofile P).isSmoothEmbedding
      (hj₀.trans (cobordismFixedBoundaryLowerEmbedding_range hprofile P).symm)
      (mixedStageCobordismRelativeComplexCoordinates D).contMDiff hlow
    unfold mixedStageCobordismRelativeEmbeddedTangent
    rw [hG]
    exact lowerEmbeddedTangent_eq D hprofile P (0, pre x)
  have hphase (x : range P) : c * (lowerFactorReference_isRealForm D).maslovPhase (hReal (pre x)) =
      (mixedStageCobordismRelativeReference_isRealForm D).maslovPhase (C.realForm false ⟨ι x.val, hmem x⟩) := by
    have hSV := JainFirst.Native.StripAnalysis.isComplexRealForm_map_modelEquiv S
      (hℓ.isMaximalTotallyReal_prod (hReal (pre x)))
    rw [(mixedStageCobordismRelativeReference_isRealForm D).maslovPhase_congr
      (C.realForm false ⟨ι x.val, hmem x⟩) hSV (hplane x),
      ← (mixedStageCobordismRelativeReference_isRealForm D).maslovPhase_mul_maslovPhase hSR hSV,
      maslovPhase_map_modelEquiv S (hℓ.isMaximalTotallyReal_prod (lowerFactorReference_isRealForm D))
        (hℓ.isMaximalTotallyReal_prod (hReal (pre x))),
      IsMaximalTotallyReal.maslovPhase_prod hℓ (lowerFactorReference_isRealForm D) hℓ (hReal (pre x)),
      IsMaximalTotallyReal.maslovPhase_self, one_mul]
  have hw : complexLineSectionWinding (ιp ≫ s) =
      complexLineSectionWinding (determinantSquareSectionPairMap
        (P := TopPair.ofSubset (X := TopCat.of (Pair × Rest)) (range P)) (C := coordDetCore (F := Fₖ) e)
        sP hsP hnzP) :=
    complexLineSectionWinding_eq_of_lineCoreAlong hline (ιp ≫ s) (fun _ ↦ rfl) _ (fun _ ↦ rfl)
      (mixedStageCobordismRelativeReference_isRealForm D) (lowerFactorReference_isRealForm D)
      (fun x ↦ C.plane false ⟨ι x.val, hmem x⟩) (fun x ↦ C.realForm false ⟨ι x.val, hmem x⟩)
      (fun x ↦ factorPlane (F := Fₖ) e P (pre x)) (fun x ↦ hReal (pre x)) c hc hphase
      (fun x ↦ C.ray false ⟨ι x.val, hmem x⟩)
      (fun x ↦ by
        change (sP x.val : ℂ) ∈ _
        rw [← hpre x]
        exact hrayP (pre x))
  rw [harea, hfac, hdisc, hw]

end JainFirst.Unconditional.CrossBlock
