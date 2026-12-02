module

public import JainFirst.TangentDeterminantSection
import all JainFirst.DeterminantSquareSection
public import JainFirst.DeterminantSquareDisk
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
public import JainFirst.Native.SliceBlockGeometry
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import TauCeti.Geometry.Symplectic.Lagrangian.TotallyReal
import TauCeti.Topology.VectorBundle.Smul
import all TauCeti.Topology.VectorBundle.EulerClass

/-!
# Determinant sections of the decorated graph branes

The fixed round complex structure gives one squared determinant line on the sphere product.
Each decorated label has a nonzero section in the determinant rays of its actual tangent
planes. Scaling an extension of that section gives a homotopy from the zero section.
-/

public noncomputable section

open Bundle CategoryTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Unconditional.Polygon.Index

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (D : Type) [Fintype D]

/-- The round complex tangent coordinates on the actual sphere product. -/
@[expose] def roundComplexTangentCore :=
  pullbackBundleCore (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ))
    (⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩ :
      C(D → UnitSphere, D → OnePoint ℂ))

/-- The squared determinant line on the sphere product with its fixed round complex structure. -/
abbrev roundDeterminantCore :=
  squaredDeterminantCore (roundComplexTangentCore D)

/-- The reference real subspace for the product complex coordinate model. -/
def roundReferencePlane : Submodule ℝ (D → ℂ) where
  carrier := {x | ∀ j, (x j).im = 0}
  add_mem' := fun ha hb j ↦ by
    change ( _ + _ : ℂ).im = 0
    rw [Complex.add_im, ha j, hb j, add_zero]
  zero_mem' := fun j ↦ rfl
  smul_mem' := fun c x hx j ↦ by
    change (c • x j : ℂ).im = 0
    rw [Complex.smul_im, hx j, smul_zero]

theorem roundReferencePlane_isRealForm : IsComplexRealForm (roundReferencePlane D) := by
  change IsMaximalTotallyReal ((LinearMap.lsmul ℂ (D → ℂ) Complex.I).restrictScalars ℝ)
    (roundReferencePlane D)
  rw [isMaximalTotallyReal_iff]
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ hu ⟨v, hv, rfl⟩
    funext j
    change Complex.I * v j = 0
    have hr : (Complex.I * v j).im = 0 := hu j
    have hi : (v j).im = 0 := hv j
    apply Complex.ext
    · simp [Complex.mul_re, hi]
    · exact hr
  · rw [codisjoint_iff, eq_top_iff]
    intro u _
    have hreal (v : D → ℝ) : (fun i ↦ (v i : ℂ)) ∈ roundReferencePlane D :=
      fun i ↦ Complex.ofReal_im (v i)
    refine Submodule.mem_sup.2 ⟨_, hreal (fun i ↦ (u i).re), _,
      ⟨_, hreal (fun i ↦ (u i).im), rfl⟩, funext fun i ↦ ?_⟩
    change ((u i).re : ℂ) + (Complex.I * (u i).im) = u i
    rw [mul_comm Complex.I, Complex.re_add_im]

/-- The complex coordinate differential intertwines the round structure and (i). -/
theorem roundComplexCoordinates_mfderiv_I (x : D → UnitSphere)
    (v : TangentSpace (sphereProductModel D) x) :
    (show D → ℂ from mfderiv (sphereProductModel D) 𝓘(ℝ, D → ℂ)
      (potentialSphereCoordinates D) x (potentialProductStructure D x v)) =
    (Complex.I • (show D → ℂ from mfderiv (sphereProductModel D) 𝓘(ℝ, D → ℂ)
      (potentialSphereCoordinates D) x v) : D → ℂ) := by
  simpa only [potentialProductStructure, SmoothAlmostComplexStructure.ofComplexManifold_apply]
    using (SmoothAlmostComplexStructure.mfderiv_pullback_apply (potentialSphereCoordinates D)
      (SmoothAlmostComplexStructure.ofComplexManifold (D → ℂ) (D → OnePoint ℂ)) x v)

section Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dₑ" => Dart E
local notation "M" => (Dₑ → UnitSphere)
local notation "L" => V2.decoratedLabels G
local notation "I₀" => sphereProductModel Dₑ
local notation "Iℝ" => 𝓘(ℝ, Dₑ → ℂ)
local notation "B" a => NativeInterface.V2.graphBranes G φ (V2.decoration a)
local notation "J₀" => potentialProductStructure Dₑ

/-- The graph brane pair using its actual smooth parameter manifold. -/
@[expose] def graphBranePair (a : Option V2.Label) : TopPair.{0} :=
  TopPair.of (A := TopCat.of (B a).carrier) (X := TopCat.of M)
    (TopCat.ofHom ⟨(B a).embedding, (NativeInterface.V2.graphBranes_embedded G φ (V2.decoration a)).1.continuous⟩)
    (NativeInterface.V2.graphBranes_embedded G φ (V2.decoration a)).2.1

theorem graphBranePair_range (a : Option V2.Label) :
    range (graphBranePair G φ a).map = L a :=
  NativeInterface.V2.graphBranes_support G φ (V2.decoration a)

/-- The actual tangent image in the round complex coordinates. -/
def graphBraneComplexPlane (a : Option V2.Label) (p : (B a).carrier) : Submodule ℝ (Dₑ → ℂ) :=
  (mfderiv (B a).model Iℝ (potentialSphereCoordinates Dₑ ∘ (B a).embedding) p).toLinearMap.range

theorem graphBraneComplexPlane_isRealForm (a : Option V2.Label) (p : (B a).carrier) :
    IsComplexRealForm (graphBraneComplexPlane G φ a p) := by
  let : IsManifold (B a).model ∞ (B a).carrier :=
    (graphBranes_valid G φ (V2.decoration a)).1
  let e := (potentialSphereCoordinates Dₑ).mfderivToContinuousLinearEquiv
    (by simp) ((B a).embedding p)
  let hσ := (sphereProductForm_isSymplectic Dₑ).isNondegenerate
  have ht := hσ.tames_iff.mp
    (Native.Slice.Block.productStructure_compatible Dₑ).tames ((B a).embedding p)
  have hLag := hσ.isLagrangianMap_iff_forall.mp
    ((graphLagrangianObligation G φ (V2.decoration a)).isLagrangianMap) p
  have h := hLag.isMaximalTotallyReal_of_tames ht
  have he :
      ((LinearMap.lsmul ℂ (Dₑ → ℂ) Complex.I).restrictScalars ℝ) ∘ₗ e.toLinearMap =
        e.toLinearMap ∘ₗ ((J₀).almostComplexStructureAt ((B a).embedding p)).toLinearMap := by
    apply LinearMap.ext
    intro v
    have hc (w : TangentSpace I₀ ((B a).embedding p)) :
        e w = mfderiv I₀ Iℝ (potentialSphereCoordinates Dₑ) ((B a).embedding p) w :=
      DFunLike.congr_fun ((potentialSphereCoordinates Dₑ).mfderivToContinuousLinearEquiv_coe
        (by simp) (x := (B a).embedding p)) w
    have hv (w : TangentSpace I₀ ((B a).embedding p)) :
        e.toLinearEquiv.toLinearMap w =
          (mfderiv I₀ Iℝ (potentialSphereCoordinates Dₑ) ((B a).embedding p)) w := by
      rw [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
      exact hc w
    change ((LinearMap.lsmul ℂ (Dₑ → ℂ) Complex.I).restrictScalars ℝ)
        (e.toLinearEquiv.toLinearMap v) =
      e.toLinearEquiv.toLinearMap
        (((J₀).almostComplexStructureAt ((B a).embedding p)).toLinearMap v)
    rw [hv, hv, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    exact (roundComplexCoordinates_mfderiv_I Dₑ ((B a).embedding p) v).symm
  have hr := (e.toLinearEquiv.isMaximalTotallyReal_map_iff he).2 h
  unfold graphBraneComplexPlane
  rw [(potentialSphereCoordinates Dₑ).range_mfderiv_diffeomorph_comp (by simp)]
  exact hr

private theorem exists_graphBraneDeterminantSection (a : Option V2.Label) :
    ∃ sec : ∀ p : M, (roundDeterminantCore Dₑ).Fiber p,
      Continuous (fun p => (⟨p, sec p⟩ : (roundDeterminantCore Dₑ).TotalSpace)) ∧
        ∀ x : (B a).carrier, (sec ((B a).embedding x) : ℂ) ∈
          determinantSquareRay (roundReferencePlane_isRealForm Dₑ)
            (graphBraneComplexPlane_isRealForm G φ a x) := by
  let P := graphBranePair G φ a
  let : ChartedSpace (B a).chartSpace P.snd := (B a).charts
  let : IsManifold (B a).model ∞ P.snd := (graphBranes_valid G φ (V2.decoration a)).1
  have hcompact : IsCompact (range P.map) :=
    (NativeInterface.V2.graphBranes_embedded G φ (V2.decoration a)).2.2
  let : T2Space P.fst := inferInstanceAs (T2Space M)
  let : CompactSpace P.snd := ⟨(P.isEmbedding_map.isCompact_iff (s := Set.univ)).mpr
    (by simpa only [Set.image_univ] using hcompact)⟩
  let : T2Space P.snd := P.isEmbedding_map.t2Space
  let : NormalSpace P.snd := inferInstance
  let : ParacompactSpace P.snd := inferInstance
  let : NormalSpace P.fst := inferInstanceAs (NormalSpace M)
  let : ParacompactSpace P.fst := inferInstanceAs (ParacompactSpace M)
  let e : C(P.fst, Dₑ → OnePoint ℂ) :=
    ⟨potentialSphereCoordinates Dₑ, (potentialSphereCoordinates Dₑ).continuous⟩
  have hclosed : IsClosed (range P.map) := hcompact.isClosed
  have hs : ContMDiff (B a).model Iℝ ∞ (fun x : P.snd ↦ e (P.map x)) :=
    (potentialSphereCoordinates Dₑ).contMDiff.comp
      (NativeInterface.V2.graphBranes_embedded G φ (V2.decoration a)).1
  have hi : ∀ x : P.snd, Function.Injective
      (mfderiv (B a).model Iℝ (fun y : P.snd ↦ e (P.map y)) x) :=
    fun x ↦ ((potentialSphereCoordinates Dₑ).mfderiv_diffeomorph_comp_injective_iff
      (by simp)).2
      ((graphLagrangianObligation G φ (V2.decoration a)).isImmersion.mfderiv_injective (by simp) x)
  exact exists_tangentDeterminantSquareSection (P := P) (F := Dₑ → ℂ) (J := (B a).model)
    e hclosed hs hi (graphBraneComplexPlane_isRealForm G φ a) (roundReferencePlane_isRealForm Dₑ)

/-- The extension of the brane tangent determinant section to the whole ambient manifold. -/
def graphBraneDeterminantSection (a : Option V2.Label) (p : M) :
    (roundDeterminantCore Dₑ).Fiber p :=
  (exists_graphBraneDeterminantSection G φ a).choose p

theorem graphBraneDeterminantSection_continuous (a : Option V2.Label) :
    Continuous (fun p : M ↦ ⟨p, graphBraneDeterminantSection G φ a p⟩ :
      M → (roundDeterminantCore Dₑ).TotalSpace) :=
  (exists_graphBraneDeterminantSection G φ a).choose_spec.1

theorem graphBraneDeterminantSection_ray (a : Option V2.Label) (p : (B a).carrier) :
    (graphBraneDeterminantSection G φ a ((B a).embedding p) : ℂ) ∈
      determinantSquareRay (roundReferencePlane_isRealForm Dₑ)
        (graphBraneComplexPlane_isRealForm G φ a p) :=
  (exists_graphBraneDeterminantSection G φ a).choose_spec.2 p

private theorem graphBraneDeterminantSection_ne_zero (a : Option V2.Label) (p : L a) :
    graphBraneDeterminantSection G φ a p.val ≠ 0 := by
  have hp : p.val ∈ range (graphBranePair G φ a).map := by
    rw [graphBranePair_range]
    exact p.property
  obtain ⟨x, hx⟩ := hp
  change (B a).embedding x = p.val at hx
  rw [← hx]
  exact ne_zero_of_mem_determinantSquareRay (graphBraneDeterminantSection_ray G φ a x)

/-- A single target pair for the determinant sections of all four decorated branes. -/
abbrev roundDeterminantPair :=
  thomPair ℂ (roundDeterminantCore Dₑ).Fiber

/-- The extension of the brane determinant section, as a map into the Thom pair. -/
def graphBraneDeterminantPairMap (a : Option V2.Label) :
    TopPair.ofSubset (X := TopCat.of M) (L a) ⟶ roundDeterminantPair (E := E) :=
  determinantSquareSectionPairMap (P := TopPair.ofSubset (X := TopCat.of M) (L a))
    (C := roundDeterminantCore Dₑ) (graphBraneDeterminantSection G φ a)
    (graphBraneDeterminantSection_continuous G φ a)
    (graphBraneDeterminantSection_ne_zero G φ a)

theorem graphBraneDeterminantPairMap_fst_apply (a : Option V2.Label) (p : M) :
    TopPair.Hom.fst (graphBraneDeterminantPairMap G φ a) p =
      (⟨p, graphBraneDeterminantSection G φ a p⟩ : (roundDeterminantCore Dₑ).TotalSpace) := by
  rw [graphBraneDeterminantPairMap, determinantSquareSectionPairMap_fst_apply]

local instance : ∀ p : M, Module ℝ ((roundDeterminantCore Dₑ).Fiber p) :=
  fun _ ↦ inferInstanceAs (Module ℝ ℂ)

local instance : ∀ p : M, IsScalarTower ℝ ℂ ((roundDeterminantCore Dₑ).Fiber p) :=
  fun _ ↦ inferInstanceAs (IsScalarTower ℝ ℂ ℂ)

local instance : VectorBundle ℝ ℂ (roundDeterminantCore Dₑ).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- The zero section of the common determinant line. -/
def roundDeterminantZero : TopCat.of M ⟶ (roundDeterminantPair (E := E)).fst :=
  zeroSectionHom ℂ (roundDeterminantCore Dₑ).Fiber

/-- The homotopy from the zero section to the chosen brane section over the full ambient space. -/
def graphBraneDeterminantHomotopy (a : Option V2.Label) :
    TopCat.Homotopy (roundDeterminantZero (E := E))
      (TopPair.Hom.fst (graphBraneDeterminantPairMap G φ a)) :=
  zeroSectionHomotopy (graphBraneDeterminantSection_continuous G φ a)

/-- The boundary section is connected to the zero section through the same fibre at each point. -/
def graphBraneDeterminantBoundaryHomotopy (a : Option V2.Label) :
    TopCat.Homotopy
      (TopCat.ofHom (ContinuousMap.subtypeVal (L a)) ≫ roundDeterminantZero (E := E))
      (TopPair.Hom.snd (graphBraneDeterminantPairMap G φ a) ≫
        (roundDeterminantPair (E := E)).map) :=
  (graphBraneDeterminantHomotopy G φ a).comp
    (ContinuousMap.Homotopy.refl (ContinuousMap.subtypeVal (L a)))

theorem graphBraneDeterminantHomotopy_apply (a : Option V2.Label)
    (t : Set.Icc (0 : ℝ) 1) (p : M) :
    graphBraneDeterminantHomotopy G φ a (t, p) =
      (⟨p, (t : ℝ) • graphBraneDeterminantSection G φ a p⟩ :
        (roundDeterminantCore Dₑ).TotalSpace) := by
  unfold graphBraneDeterminantHomotopy zeroSectionHomotopy
  rfl

theorem graphBraneDeterminantBoundaryHomotopy_apply (a : Option V2.Label)
    (t : Set.Icc (0 : ℝ) 1) (p : L a) :
    graphBraneDeterminantBoundaryHomotopy G φ a (t, p) =
      graphBraneDeterminantHomotopy G φ a (t, p.val) := by
  unfold graphBraneDeterminantBoundaryHomotopy
  rfl

/-- The winding-normalized Thom class on the common determinant line. -/
abbrev roundDeterminantThomClass :=
  complexLineWindingThomClass (E := (roundDeterminantCore Dₑ).Fiber)

end Graph

section RoundTangent

variable (D : Type) [Fintype D]
variable {X : Type} [TopologicalSpace X]

/-- Passing a continuous round tangent field through the fixed sphere coordinate differential
gives a continuous field in the complex tangent core. -/
theorem roundComplexTangentCore_continuous_mfderiv
    (u : C(X, D → UnitSphere))
    (v : ∀ z, TangentSpace (sphereProductModel D) (u z))
    (hv : Continuous (fun z ↦ (⟨u z, v z⟩ :
      TangentBundle (sphereProductModel D) (D → UnitSphere)))) :
    Continuous (fun z ↦ (⟨u z,
      mfderiv (sphereProductModel D) 𝓘(ℝ, D → ℂ) (potentialSphereCoordinates D) (u z) (v z)⟩ :
      (roundComplexTangentCore D).TotalSpace)) := by
  let e : C(D → UnitSphere, D → OnePoint ℂ) :=
    ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩
  let C := tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ)
  let w (z : X) : D → ℂ := mfderiv (sphereProductModel D) 𝓘(ℝ, D → ℂ)
    (potentialSphereCoordinates D) (u z) (v z)
  let r := TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ) (E := D → ℂ) (D → OnePoint ℂ)
  have hc := (potentialSphereCoordinates D).contMDiff.continuous_tangentMap (by simp)
  have hC : Continuous (fun z ↦ (⟨e (u z), w z⟩ : C.TotalSpace)) := by
    apply (r.symm.continuous.comp (hc.comp hv)).congr
    intro z
    change r.symm ⟨e (u z), w z⟩ = _
    rw [TangentBundle.restrictScalarsHomeomorph_symm_apply]
    rfl
  change Continuous (fun z ↦ (⟨u z, w z⟩ : (pullbackBundleCore C e).TotalSpace))
  apply continuous_iff_continuousAt.2
  intro z
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨u.continuous.continuousAt, ?_⟩
  have ht := ((FiberBundle.continuousAt_totalSpace (D → ℂ)
    (fun z ↦ (⟨e (u z), w z⟩ : C.TotalSpace)) (x₀ := z)).mp hC.continuousAt).2
  let C' := pullbackBundleCore C e
  have h₁ : trivializationAt (D → ℂ) C'.Fiber (u z) = C'.localTriv (C'.indexAt (u z)) := rfl
  have h₂ : trivializationAt (D → ℂ) C.Fiber (e (u z)) = C.localTriv (C.indexAt (e (u z))) := rfl
  change ContinuousAt (fun x ↦ ((trivializationAt (D → ℂ) C'.Fiber (u z))
    (⟨u x, w x⟩ : C'.TotalSpace)).2) z
  change ContinuousAt (fun x ↦ ((trivializationAt (D → ℂ) C.Fiber (e (u z)))
    (⟨e (u x), w x⟩ : C.TotalSpace)).2) z at ht
  simp only [h₁, VectorBundleCore.localTriv_apply]
  simp only [h₂, VectorBundleCore.localTriv_apply] at ht
  exact ht

end RoundTangent

end JainFirst.Unconditional.Polygon.Index
