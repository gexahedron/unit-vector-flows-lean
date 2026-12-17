module

public import JainFirst.Native.BlockF2Branes
public import JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.DeterminantSquareSection
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import TauCeti.Geometry.Symplectic.Lagrangian.TotallyReal
import all TauCeti.Topology.VectorBundle.EulerClass
import JainFirst.TrineGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import all Mathlib.Geometry.Manifold.Instances.Sphere
import all Mathlib.Topology.Category.TopPair
import all Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# The native block tangent determinant sections

The native tilted torus and trine parametrizations give sections of the same
round squared determinant line. The line and its bundle topology are those of
the complex tangent core pulled back to the actual sphere product.
-/

public noncomputable section

open Bundle CategoryTheory Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open JainFirst.Unconditional.Polygon.Index
open scoped BigOperators ContDiff Manifold Matrix RealInnerProductSpace TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "M₃" => (Fin 3 → UnitSphere)
local notation "F₃" => (Fin 3 → ℂ)
local notation "I₀" => sphereProductModel (Fin 3)
local notation "Iℝ" => 𝓘(ℝ, F₃)
local notation "e₀" => potentialSphereCoordinates (Fin 3)
local notation "C₃" => roundComplexTangentCore (Fin 3)
local notation "K₃" => roundDeterminantCore (Fin 3)

/-- The target pair of the native lower and upper squared determinant sections. -/
abbrev blockDeterminantPair := thomPair ℂ (K₃).Fiber

section Parametrized

variable {W H N : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] [TopologicalSpace N] {J : ModelWithCorners ℝ W H}
  [ChartedSpace H N] [IsManifold J ∞ N]

omit [IsManifold J ∞ N] in
private theorem complexPlane_isRealForm {f : N → M₃}
    (hLag : blockNondegenerate.IsLagrangianEmbedding J f) (p : N) :
    IsComplexRealForm (show Submodule ℝ F₃ from
      (mfderiv J Iℝ (e₀ ∘ f) p).toLinearMap.range) := by
  let e := (e₀).mfderivToContinuousLinearEquiv (by simp) (f p)
  let J₀ := potentialProductStructure (Fin 3)
  have ht := blockNondegenerate.tames_iff.mp
    (productStructure_compatible (Fin 3)).tames (f p)
  have hLagAt := blockNondegenerate.isLagrangianMap_iff_forall.mp hLag.isLagrangianMap p
  have h := hLagAt.isMaximalTotallyReal_of_tames ht
  have he :
      ((LinearMap.lsmul ℂ F₃ Complex.I).restrictScalars ℝ) ∘ₗ e.toLinearMap =
        e.toLinearMap ∘ₗ (J₀.almostComplexStructureAt (f p)).toLinearMap := by
    apply LinearMap.ext
    intro v
    have hv (w : TangentSpace I₀ (f p)) :
        e.toLinearEquiv.toLinearMap w = mfderiv I₀ Iℝ e₀ (f p) w := by
      rw [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
      exact DFunLike.congr_fun ((e₀).mfderivToContinuousLinearEquiv_coe
        (by simp) (x := f p)) w
    change ((LinearMap.lsmul ℂ F₃ Complex.I).restrictScalars ℝ)
        (e.toLinearEquiv.toLinearMap v) =
      e.toLinearEquiv.toLinearMap ((J₀.almostComplexStructureAt (f p)).toLinearMap v)
    rw [hv, hv, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    exact (roundComplexCoordinates_mfderiv_I (Fin 3) (f p) v).symm
  rw [(e₀).range_mfderiv_diffeomorph_comp (by simp)]
  exact (e.toLinearEquiv.isMaximalTotallyReal_map_iff he).2 h

private theorem continuous_complexTangent {f : N → M₃} (hf : ContMDiff J I₀ ∞ f)
    {X : Type} [TopologicalSpace X] (u : C(X, N)) (v : ∀ z, TangentSpace J (u z))
    (hv : Continuous (fun z ↦ (⟨u z, v z⟩ : TangentBundle J N))) :
    Continuous (fun z ↦ (⟨f (u z), mfderiv J Iℝ (e₀ ∘ f) (u z) (v z)⟩ : (C₃).TotalSpace)) := by
  let g : C(X, M₃) := ⟨f ∘ u, hf.continuous.comp u.continuous⟩
  let w (z : X) : TangentSpace I₀ (g z) := mfderiv J I₀ f (u z) (v z)
  have hw : Continuous (fun z ↦ (⟨g z, w z⟩ : TangentBundle I₀ M₃)) :=
    (hf.continuous_tangentMap (by simp)).comp hv
  refine (roundComplexTangentCore_continuous_mfderiv (Fin 3) g w hw).congr fun z ↦ ?_
  rw [mfderiv_comp _ ((e₀).mdifferentiable (by simp) _) (hf.mdifferentiableAt (by simp))]
  rfl

private theorem exists_complexChartFrame {f : N → M₃}
    (hLag : blockNondegenerate.IsLagrangianEmbedding J f) (p₀ : N) :
    ∃ U : Set N, IsOpen U ∧ p₀ ∈ U ∧
      ∃ A : U → W →L[ℝ] F₃,
        (∀ p, Injective (A p)) ∧
        (∀ p, (A p).toLinearMap.range = (mfderiv J Iℝ (e₀ ∘ f) p.val).toLinearMap.range) ∧
        ∀ v, Continuous (fun p ↦ (⟨f p.val, A p v⟩ : (C₃).TotalSpace)) := by
  let n := trivializationAt W (TangentSpace J) p₀
  let A (p : n.baseSet) := (mfderiv J Iℝ (e₀ ∘ f) p.val).comp (n.symmL ℝ p.val)
  have hi (p : N) : Injective (mfderiv J Iℝ (e₀ ∘ f) p) :=
    ((e₀).mfderiv_diffeomorph_comp_injective_iff (by simp)).2
      (hLag.isImmersion.mfderiv_injective (by simp) p)
  refine ⟨n.baseSet, n.open_baseSet, mem_baseSet_trivializationAt _ _ _, A, ?_, ?_, ?_⟩
  · intro p
    change Injective ((mfderiv J Iℝ (e₀ ∘ f) p.val) ∘ n.symmL ℝ p.val)
    rw [← n.symm_continuousLinearEquivAt_eq p.property]
    exact (hi p.val).comp (n.continuousLinearEquivAt ℝ p.val p.property).symm.injective
  · intro p
    let d := mfderiv J Iℝ (e₀ ∘ f) p.val
    have hsurj : Surjective (n.symmL ℝ p.val) := by
      rw [← n.symm_continuousLinearEquivAt_eq p.property]
      exact (n.continuousLinearEquivAt ℝ p.val p.property).symm.surjective
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨n.symmL ℝ p.val v, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hsurj v
      exact ⟨w, congrArg d hw⟩
  · intro v
    exact continuous_complexTangent hLag.isImmersion.contMDiff
      ⟨Subtype.val, continuous_subtype_val⟩ (fun p ↦ n.symmL ℝ p.val v)
      (continuousOn_iff_continuous_domRestrict.mp (Trivialization.continuousOn_mk_symmL n v))

omit [IsManifold J ∞ N] in
private abbrev blockParameterPair {f : N → M₃}
    (hLag : blockNondegenerate.IsLagrangianEmbedding J f) : TopPair.{0} :=
  TopPair.of (A := TopCat.of N) (X := TopCat.of M₃)
    (TopCat.ofHom ⟨f, hLag.isImmersion.contMDiff.continuous⟩) hLag.isEmbedding

private theorem exists_blockDeterminantPairMap [FiniteDimensional ℝ W]
    [CompactSpace N] [T2Space N] {f : N → M₃} {L : Set M₃}
    (hLag : blockNondegenerate.IsLagrangianEmbedding J f) (hRange : range f = L) :
    ∃ s : TopPair.ofSubset (X := TopCat.of M₃) L ⟶ blockDeterminantPair,
      (∀ x : M₃, (TopPair.Hom.fst s x).proj = x) ∧
        ∀ p : N, ((TopPair.Hom.fst s (f p)).2 : ℂ) ∈
          determinantSquareRay (roundReferencePlane_isRealForm (Fin 3))
            (complexPlane_isRealForm hLag p) := by
  have hf := hLag.isImmersion.contMDiff
  let : ChartedSpace H (blockParameterPair hLag).snd := inferInstanceAs (ChartedSpace H N)
  let : IsManifold J ∞ (blockParameterPair hLag).snd := inferInstanceAs (IsManifold J ∞ N)
  let : NormalSpace (blockParameterPair hLag).snd := inferInstanceAs (NormalSpace N)
  let : ParacompactSpace (blockParameterPair hLag).snd := inferInstanceAs (ParacompactSpace N)
  let : NormalSpace (blockParameterPair hLag).fst := inferInstanceAs (NormalSpace M₃)
  let : ParacompactSpace (blockParameterPair hLag).fst := inferInstanceAs (ParacompactSpace M₃)
  let e : C(M₃, Fin 3 → OnePoint ℂ) := ⟨e₀, (e₀).continuous⟩
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hs : ContMDiff J Iℝ ∞ (e₀ ∘ f) := (e₀).contMDiff.comp hf
  have hi (x : N) : Injective (mfderiv J Iℝ (e₀ ∘ f) x) :=
    ((e₀).mfderiv_diffeomorph_comp_injective_iff (by simp)).2
      (hLag.isImmersion.mfderiv_injective (by simp) x)
  obtain ⟨sec, hc, hr⟩ := exists_tangentDeterminantSquareSection
    (P := blockParameterPair hLag) (F := F₃) (J := J) e hclosed hs hi
      (complexPlane_isRealForm hLag) (roundReferencePlane_isRealForm (Fin 3))
  change (∀ p : N, (sec (f p) : ℂ) ∈ determinantSquareRay
    (roundReferencePlane_isRealForm (Fin 3)) (complexPlane_isRealForm hLag p)) at hr
  have hn (x : L) : sec x.val ≠ 0 := by
    have hx : x.val ∈ range f := hRange ▸ x.property
    obtain ⟨p, hp⟩ := hx
    rw [← hp]
    exact ne_zero_of_mem_determinantSquareRay (hr p)
  refine ⟨determinantSquareSectionPairMap (P := TopPair.ofSubset (X := TopCat.of M₃) L)
      (C := K₃) sec hc hn, ?_, ?_⟩
  · intro x
    rw [determinantSquareSectionPairMap_fst_apply]
  · intro p
    rw [determinantSquareSectionPairMap_fst_apply]
    exact hr p

end Parametrized

/-- The actual lower tangent image, in the round complex coordinates. -/
@[expose] def blockLowerComplexPlane (t : ℝ) (p : Fin 3 → Circle) : Submodule ℝ F₃ :=
  (mfderiv LowerModel Iℝ (e₀ ∘ lowerParam t) p).toLinearMap.range

/-- The actual upper tangent image, in the round complex coordinates. -/
@[expose] def blockUpperComplexPlane (p : TrineLevel) : Submodule ℝ F₃ :=
  (mfderiv UpperModel Iℝ (e₀ ∘ upperParam) p).toLinearMap.range

theorem blockLowerComplexPlane_isRealForm (t : ℝ) (p : Fin 3 → Circle) :
    IsComplexRealForm (blockLowerComplexPlane t p) :=
  complexPlane_isRealForm (lowerParam_lagrangian t) p

theorem blockUpperComplexPlane_isRealForm (p : TrineLevel) :
    IsComplexRealForm (blockUpperComplexPlane p) :=
  complexPlane_isRealForm upperParam_lagrangian p

/-- Continuous lower tangent columns along any continuous family of native parameters. -/
theorem continuous_blockLowerComplexTangent (t : ℝ) {X : Type} [TopologicalSpace X]
    (u : C(X, Fin 3 → Circle)) (v : ∀ z, TangentSpace LowerModel (u z))
    (hv : Continuous (fun z ↦ (⟨u z, v z⟩ : TangentBundle LowerModel (Fin 3 → Circle)))) :
    Continuous (fun z ↦ (⟨lowerParam t (u z),
      mfderiv LowerModel Iℝ (e₀ ∘ lowerParam t) (u z) (v z)⟩ : (C₃).TotalSpace)) :=
  continuous_complexTangent (contMDiff_lowerParam t) u v hv

/-- Continuous upper tangent columns along any continuous family of native parameters. -/
theorem continuous_blockUpperComplexTangent {X : Type} [TopologicalSpace X]
    (u : C(X, TrineLevel)) (v : ∀ z, TangentSpace UpperModel (u z))
    (hv : Continuous (fun z ↦ (⟨u z, v z⟩ : TangentBundle UpperModel TrineLevel))) :
    Continuous (fun z ↦ (⟨upperParam (u z),
      mfderiv UpperModel Iℝ (e₀ ∘ upperParam) (u z) (v z)⟩ : (C₃).TotalSpace)) :=
  continuous_complexTangent contMDiff_upperParam u v hv

private theorem sphereDerivative_range (x : UnitSphere) :
    (sphereDerivative x).range = (ℝ ∙ (x : Vec3))ᗮ := by
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  exact range_mvfderiv_subtypeVal (n := 2) x

private theorem torusDifferential_surjective {t : ℝ} {x : M₃} (hx : x ∈ vertexTorus t) :
    Surjective (torusDifferential t x) := by
  intro b
  let a : Fin 3 → ℝ := ![0, t, -t]
  let n (i : Fin 3) : Vec3 := WithLp.toLp 2 ![-a i, 0, 1]
  have hcircle (i : Fin 3) : (x i : Vec3) 2 = a i * (x i : Vec3) 0 := by
    fin_cases i
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2
  have hn (i : Fin 3) : n i ∈ (ℝ ∙ (x i : Vec3))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.vec3_dotProduct]
    change (-a i) * (x i : Vec3) 0 + 0 * (x i : Vec3) 1 + 1 * (x i : Vec3) 2 = 0
    rw [hcircle i]
    ring
  have hread (i : Fin 3) : normalLinear (a i) (n i) = 1 + (a i) ^ 2 := by
    change 1 - a i * (-a i) = 1 + (a i) ^ 2
    ring
  have hw (i : Fin 3) : ∃ v, sphereDerivative (x i) v = (b i / (1 + (a i) ^ 2)) • n i := by
    change (b i / (1 + (a i) ^ 2)) • n i ∈ (sphereDerivative (x i)).range
    rw [sphereDerivative_range]
    exact Submodule.smul_mem _ _ (hn i)
  choose v hv using hw
  refine ⟨v, funext fun i ↦ ?_⟩
  change normalLinear (a i) (sphereDerivative (x i) (v i)) = b i
  rw [hv, map_smul, hread, smul_eq_mul, div_mul_cancel₀ _ (by positivity)]

private theorem vertexDifferential_surjective {x : M₃} (hx : x ∈ trine) :
    Surjective (vertexDifferential x) := by
  classical
  apply LinearMap.range_eq_top.mp
  rw [← Submodule.orthogonal_eq_bot_iff]
  apply bot_unique
  intro z hz
  have hspan (i : Fin 3) : z ∈ ℝ ∙ (x i : Vec3) := by
    have hz' : z ∈ (sphereDerivative (x i)).rangeᗮ := by
      apply (Submodule.mem_orthogonal _ _).2
      rintro _ ⟨v, rfl⟩
      apply (Submodule.mem_orthogonal _ _).1 hz
      let w : ∀ j : Fin 3, TangentSpace (𝓡 2) (x j) := Pi.single i v
      refine ⟨w, ?_⟩
      change (∑ j, sphereDerivative (x j) (w j)) = sphereDerivative (x i) v
      dsimp only [w]
      rw [Fintype.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j hj
        rw [Pi.single_eq_of_ne hj, map_zero]
    rwa [sphereDerivative_range, Submodule.orthogonal_orthogonal] at hz'
  have hcross (i : Fin 3) : WithLp.ofLp z ⨯₃ WithLp.ofLp (x i : Vec3) = 0 := by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hspan i)
    rw [← hr, WithLp.ofLp_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  have hs : (x 0 : Vec3) + (x 1 : Vec3) + (x 2 : Vec3) = 0 := by
    change ∑ i, (x i : Vec3) = 0 at hx
    rwa [Fin.sum_univ_three] at hx
  apply (Submodule.mem_bot ℝ).2
  apply WithLp.ofLp_injective (p := 2)
  rw [WithLp.ofLp_zero]
  exact axis_eq_zero_of_trine _ _ _ _ hs (hcross 0) (hcross 1)

private theorem kernel_finrank_three {x : M₃} {E : Type}
    [AddCommGroup E] [Module ℝ E] (D : TangentSpace I₀ x →ₗ[ℝ] E)
    (hD : Surjective D) (hE : Module.finrank ℝ E = 3) :
    Module.finrank ℝ D.ker = 3 := by
  have h := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hD, finrank_top, hE] at h
  have hdim : Module.finrank ℝ (TangentSpace I₀ x) = 6 := by
    simp [sphereProductModel, Module.finrank_pi_fintype]
  omega

/-- The lower brane differential realizes the defining tangent kernel along the whole torus. -/
theorem blockLowerParam_range_eq_tangent (t : ℝ) (p : Fin 3 → Circle) :
    (mfderiv LowerModel I₀ (lowerParam t) p).range = lowerTangent t (lowerParam t p) := by
  have hp : lowerParam t p ∈ vertexTorus t := range_lowerParam t ▸ mem_range_self p
  apply Submodule.eq_of_le_of_finrank_eq (lowerParam_range_le_tangent t p)
  rw [lowerTangent_eq, kernel_finrank_three _ (torusDifferential_surjective hp) (by simp),
    LinearMap.finrank_range_of_inj (lowerParam_derivative_injective t p)]
  simp [LowerModel, Module.finrank_pi_fintype]

/-- The upper brane differential realizes the defining tangent kernel along the whole trine. -/
theorem blockUpperParam_range_eq_tangent (p : TrineLevel) :
    (mfderiv UpperModel I₀ upperParam p).range = upperTangent (upperParam p) := by
  have hp : upperParam p ∈ trine := range_upperParam ▸ mem_range_self p
  apply Submodule.eq_of_le_of_finrank_eq (upperParam_range_le_tangent p)
  rw [upperTangent_eq, kernel_finrank_three _ (vertexDifferential_surjective hp) (by simp),
    LinearMap.finrank_range_of_inj (upperParam_derivative_injective p)]
  simp [UpperModel]

/-- The lower real form is the coordinate image of the native defining tangent kernel. -/
theorem blockLowerComplexPlane_eq_map_lowerTangent (t : ℝ) (p : Fin 3 → Circle) :
    blockLowerComplexPlane t p = (lowerTangent t (lowerParam t p)).map
      (mfderiv I₀ Iℝ e₀ (lowerParam t p)).toLinearMap := by
  rw [blockLowerComplexPlane, mfderiv_comp _ ((e₀).mdifferentiable (by simp) _)
    ((contMDiff_lowerParam t).mdifferentiableAt (by simp)), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, blockLowerParam_range_eq_tangent]

/-- The upper real form is the coordinate image of the native defining tangent kernel. -/
theorem blockUpperComplexPlane_eq_map_upperTangent (p : TrineLevel) :
    blockUpperComplexPlane p = (upperTangent (upperParam p)).map
      (mfderiv I₀ Iℝ e₀ (upperParam p)).toLinearMap := by
  rw [blockUpperComplexPlane, mfderiv_comp _ ((e₀).mdifferentiable (by simp) _)
    (contMDiff_upperParam.mdifferentiableAt (by simp)), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, blockUpperParam_range_eq_tangent]

/-- A continuous real frame of the lower complex tangent image near every native parameter. -/
theorem exists_blockLowerComplexFrame (t : ℝ) (p₀ : Fin 3 → Circle) :
    ∃ U : Set (Fin 3 → Circle), IsOpen U ∧ p₀ ∈ U ∧
      ∃ A : U → (Fin 3 → EuclideanSpace ℝ (Fin 1)) →L[ℝ] F₃,
        (∀ p, Injective (A p)) ∧
        (∀ p, (A p).toLinearMap.range = blockLowerComplexPlane t p.val) ∧
        ∀ v, Continuous (fun p ↦ (⟨lowerParam t p.val, A p v⟩ : (C₃).TotalSpace)) :=
  exists_complexChartFrame (lowerParam_lagrangian t) p₀

/-- A continuous real frame of the upper complex tangent image near every native parameter. -/
theorem exists_blockUpperComplexFrame (p₀ : TrineLevel) :
    ∃ U : Set TrineLevel, IsOpen U ∧ p₀ ∈ U ∧
      ∃ A : U → (Fin 3 → ℝ) →L[ℝ] F₃,
        (∀ p, Injective (A p)) ∧
        (∀ p, (A p).toLinearMap.range = blockUpperComplexPlane p.val) ∧
        ∀ v, Continuous (fun p ↦ (⟨upperParam p.val, A p v⟩ : (C₃).TotalSpace)) :=
  exists_complexChartFrame upperParam_lagrangian p₀

/-- The lower tangent determinant section on the actual tilted torus pair. -/
def blockLowerDeterminantPairMap (t : ℝ) :
    TopPair.ofSubset (X := TopCat.of M₃) (vertexTorus t) ⟶ blockDeterminantPair :=
  (exists_blockDeterminantPairMap (lowerParam_lagrangian t) (range_lowerParam t)).choose

/-- The upper tangent determinant section on the actual trine pair. -/
def blockUpperDeterminantPairMap :
    TopPair.ofSubset (X := TopCat.of M₃) trine ⟶ blockDeterminantPair :=
  (exists_blockDeterminantPairMap upperParam_lagrangian range_upperParam).choose

theorem blockLowerDeterminantPairMap_proj (t : ℝ) (x : M₃) :
    (TopPair.Hom.fst (blockLowerDeterminantPairMap t) x).proj = x :=
  (exists_blockDeterminantPairMap (lowerParam_lagrangian t) (range_lowerParam t)).choose_spec.1 x

theorem blockUpperDeterminantPairMap_proj (x : M₃) :
    (TopPair.Hom.fst blockUpperDeterminantPairMap x).proj = x :=
  (exists_blockDeterminantPairMap upperParam_lagrangian range_upperParam).choose_spec.1 x

theorem blockLowerDeterminantPairMap_ray (t : ℝ) (p : Fin 3 → Circle) :
    ((TopPair.Hom.fst (blockLowerDeterminantPairMap t) (lowerParam t p)).2 : ℂ) ∈
      determinantSquareRay (roundReferencePlane_isRealForm (Fin 3))
        (blockLowerComplexPlane_isRealForm t p) :=
  (exists_blockDeterminantPairMap (lowerParam_lagrangian t) (range_lowerParam t)).choose_spec.2 p

theorem blockUpperDeterminantPairMap_ray (p : TrineLevel) :
    ((TopPair.Hom.fst blockUpperDeterminantPairMap (upperParam p)).2 : ℂ) ∈
      determinantSquareRay (roundReferencePlane_isRealForm (Fin 3))
        (blockUpperComplexPlane_isRealForm p) :=
  (exists_blockDeterminantPairMap upperParam_lagrangian range_upperParam).choose_spec.2 p

end JainFirst.Native.Slice.Block
