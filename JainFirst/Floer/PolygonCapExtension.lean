module

public import JainFirst.DeterminantSquareDisk
public import TauCeti.Topology.VectorBundle.Extension
public import TauCeti.Topology.VectorBundle.Smul
import all JainFirst.TangentDeterminantSection

/-!
# Extend a prescribed determinant boundary section

A continuous nonzero boundary section over a fixed map into the ambient space
gives a map into the Thom pair. The radial homotopy restricts to the prescribed
radial homotopy on the boundary, with its exact values.
-/

public noncomputable section

open Bundle CategoryTheory Set TauCeti
open scoped unitInterval

namespace JainFirst.Floer

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Glue boundary sections on a finite cover by embedded compact arcs. -/
theorem exists_continuousMap_glue_arcs {ι X Y T : Type} [Finite ι] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] [TopologicalSpace T] [CompactSpace T]
    (arc : ι → C(T, X)) (value : ι → C(T, Y)) (hinj : ∀ i, Function.Injective (arc i))
    (hcover : ∀ z, ∃ i t, arc i t = z)
    (hagree : ∀ i j t u, arc i t = arc j u → value i t = value j u) :
    ∃ b : C(X, Y), ∀ i, b.comp (arc i) = value i := by
  classical
  choose i₀ t₀ h₀ using hcover
  let v (z : X) := value (i₀ z) (t₀ z)
  have he (i : ι) (t : T) : v (arc i t) = value i t :=
    hagree _ _ _ _ (h₀ (arc i t))
  have hc : (⋃ i, range (arc i)) = univ := eq_univ_of_forall fun z ↦
    mem_iUnion.mpr ⟨i₀ z, mem_range.mpr ⟨t₀ z, h₀ z⟩⟩
  have hclosed (i : ι) : IsClosed (range (arc i)) := (isCompact_range (arc i).continuous).isClosed
  have hlocal (i : ι) : ContinuousOn v (range (arc i)) := by
    let e := ((arc i).continuous.isClosedEmbedding (hinj i)).isEmbedding.toHomeomorph
    apply continuousOn_iff_continuous_domRestrict.mpr
    refine ((value i).continuous.comp e.symm.continuous).congr ?_
    intro z
    have h := he i (e.symm z)
    have hz : arc i (e.symm z) = z.val := congrArg Subtype.val (e.apply_symm_apply z)
    change value i (e.symm z) = v z.val
    simpa only [hz] using h.symm
  let b : C(X, Y) := ⟨v, (locallyFinite_of_finite _).continuous hc hclosed hlocal⟩
  exact ⟨b, fun i ↦ ContinuousMap.ext (he i)⟩

section Frame

variable {B X E ι : Type} [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (C : VectorBundleCore ℂ B E ι) (F : C(X, B))

/-- The determinant squared of a continuous family of complex tangent frames
is continuous as a vector in the squared determinant bundle. -/
theorem continuous_squaredDeterminantFrame (R : X → E ≃L[ℂ] E)
    (hR : ∀ v, Continuous (fun x ↦ (⟨F x, R x v⟩ : C.TotalSpace))) :
    Continuous (fun x ↦ (⟨F x, (R x).toContinuousLinearMap.det ^ 2⟩ :
      (squaredDeterminantCore C).TotalSpace)) := by
  let D := squaredDeterminantCore C
  let q (x : X) : D.TotalSpace := ⟨F x, (R x).toContinuousLinearMap.det ^ 2⟩
  apply continuous_iff_continuousAt.2
  intro x₀
  let i := C.indexAt (F x₀)
  let U := F ⁻¹' C.baseSet i
  have hU₀ : x₀ ∈ U := C.mem_baseSet_at (F x₀)
  have hU : IsOpen U := (C.isOpen_baseSet i).preimage F.continuous
  let A (x : X) := (C.coordChange (C.indexAt (F x)) i (F x)).comp (R x).toContinuousLinearMap
  have hA (v : E) : ContinuousOn (fun x ↦ A x v) U := by
    refine (((C.localTriv i).continuousOn.comp (hR v).continuousOn ?_).snd).congr ?_
    · intro x hx
      exact (C.localTriv i).mem_source.2 hx
    · intro x hx
      rfl
  have hAct : ContinuousOn A U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_clm_of_basis (Module.finBasis ℂ E) (fun x : U ↦ A x)
      (fun j ↦ continuousOn_iff_continuous_domRestrict.mp (hA _))
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨F.continuous.continuousAt, ?_⟩
  change ContinuousAt (fun x ↦ ((D.localTriv i) (q x)).2) x₀
  apply (((ContinuousLinearMap.continuous_det.comp_continuousOn hAct).pow 2).continuousAt
    (hU.mem_nhds hU₀)).congr_of_eventuallyEq
  filter_upwards with x
  change (C.coordChange (C.indexAt (F x)) i (F x)).det ^ 2 *
    (R x).toContinuousLinearMap.det ^ 2 = (A x).det ^ 2
  rw [ContinuousLinearMap.det_comp, mul_pow]

/-- By a positive rescaling, the determinant-square section of a framed
real-plane path can take any prescribed values in its two endpoint rays. -/
theorem exists_determinantBoundaryPath
    (f : C(I, B)) (R : I → E ≃L[ℂ] E)
    (hR : ∀ v, Continuous (fun t ↦ (⟨f t, R t v⟩ : C.TotalSpace)))
    {L : Submodule ℝ E} (hL : IsComplexRealForm L)
    (v₀ v₁ : ℂ)
    (h₀ : v₀ ∈ determinantSquareRay hL (hL.map_linearEquiv (R 0).toLinearEquiv))
    (h₁ : v₁ ∈ determinantSquareRay hL (hL.map_linearEquiv (R 1).toLinearEquiv)) :
    let D := squaredDeterminantCore C
    ∃ b : C(I, ↥(zeroSectionCompl ℂ D.Fiber)),
      (∀ t, (b t).val.proj = f t) ∧ (b 0).val.2 = v₀ ∧ (b 1).val.2 = v₁ ∧
      ∀ t, ((b t).val.2 : ℂ) ∈ determinantSquareRay hL (hL.map_linearEquiv (R t).toLinearEquiv) := by
  let D := squaredDeterminantCore C
  have hre (t : I) (v : ℂ) :
      v ∈ determinantSquareRay hL (hL.map_linearEquiv (R t).toLinearEquiv) ↔
        ∃ a : ℝ, 0 < a ∧ a • (R t).toContinuousLinearMap.det ^ 2 = v := by
    rw [determinantSquareRay_map]
    rfl
  obtain ⟨a₀, ha₀, hv₀⟩ := (hre 0 v₀).mp h₀
  obtain ⟨a₁, ha₁, hv₁⟩ := (hre 1 v₁).mp h₁
  let a (t : I) : ℝ := (1 - (t : ℝ)) * a₀ + (t : ℝ) * a₁
  have ha (t : I) : 0 < a t := by
    calc
      0 < min a₀ a₁ := lt_min ha₀ ha₁
      _ = (1 - (t : ℝ)) * min a₀ a₁ + (t : ℝ) * min a₀ a₁ := by ring
      _ ≤ a t := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (sub_nonneg.mpr t.property.2)) (mul_le_mul_of_nonneg_left (min_le_right _ _) t.property.1)
  have hc : Continuous a := by
    dsimp [a]
    fun_prop
  let s (t : I) : D.Fiber (f t) := a t • (R t).toContinuousLinearMap.det ^ 2
  have hs (t : I) : (s t : ℂ) ∈ determinantSquareRay hL (hL.map_linearEquiv (R t).toLinearEquiv) :=
    (hre t (s t)).mpr ⟨a t, ha t, rfl⟩
  let : ∀ x, Module ℝ (D.Fiber x) := fun _ ↦ inferInstanceAs (Module ℝ ℂ)
  let : ∀ x, IsScalarTower ℝ ℂ (D.Fiber x) := fun _ ↦ inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
  let : VectorBundle ℝ ℂ D.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ _
  have hsv : Continuous (fun t ↦ (⟨f t, s t⟩ : D.TotalSpace)) :=
    hc.smul_totalSpace (continuous_squaredDeterminantFrame C f R hR)
  have hn (t : I) : (⟨f t, s t⟩ : D.TotalSpace) ∈ zeroSectionCompl ℂ D.Fiber :=
    mem_zeroSectionCompl.mpr (ne_zero_of_mem_determinantSquareRay (hs t))
  refine ⟨⟨fun t ↦ ⟨⟨f t, s t⟩, hn t⟩, hsv.subtype_mk _⟩, fun _ ↦ rfl, ?_, ?_, hs⟩
  · have he : a 0 = a₀ := by simp [a]
    change a 0 • (R 0).toContinuousLinearMap.det ^ 2 = v₀
    rw [he, hv₀]
  · have he : a 1 = a₁ := by simp [a]
    change a 1 • (R 1).toContinuousLinearMap.det ^ 2 = v₁
    rw [he, hv₁]

/-- An extending frame reads the winding of the prescribed boundary section
as the Maslov index of its plane loop. -/
theorem determinantBoundaryWinding_eq_maslov
    (f : C((diskBoundaryPair.{0} 2).fst, B))
    (R : (diskBoundaryPair.{0} 2).fst → E ≃L[ℂ] E)
    (hR : ∀ v, Continuous (fun z ↦ (⟨f z, R z v⟩ : C.TotalSpace)))
    (w : diskBoundaryPair.{0} 2 ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hbase : ∀ z, (TopPair.Hom.fst w z).proj = f z)
    (Λ : TotallyRealLoop E) {L₀ : Submodule ℝ E} (h₀ : IsComplexRealForm L₀)
    (hplane : ∀ t : I, let z := (diskBoundaryPair.{0} 2).map (maslovDiskBoundaryPoint t)
      ((TopPair.Hom.fst w z).2 : ℂ) ∈ determinantSquareRay h₀
        ((Λ.isMaximalTotallyReal t).map_linearEquiv (R z).toLinearEquiv)) :
    complexLineSectionWinding w complexOrientedDiskClass = Λ.maslovIndex := by
  let D := squaredDeterminantCore C
  let P := diskBoundaryPair.{0} 2
  let v : C(P.fst, D.TotalSpace) :=
    ⟨fun z ↦ ⟨f z, (R z).toContinuousLinearMap.det ^ 2⟩,
      continuous_squaredDeterminantFrame C f R hR⟩
  have hv (z : P.fst) : (v z).2 ≠ 0 := by
    change (R z).toContinuousLinearMap.det ^ 2 ≠ 0
    apply pow_ne_zero
    change LinearMap.det (R z).toLinearEquiv.toLinearMap ≠ 0
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det (R z).toLinearEquiv).ne_zero
  have hproj (z : P.fst) : (TopPair.Hom.fst (𝟙 P ≫ w) z).proj = (v z).proj := by
    change (TopPair.Hom.fst (𝟙 P ≫ w) z).proj = f z
    rw [Category.id_comp]
    exact hbase z
  have hm (t : I) : let z := P.map (maslovDiskBoundaryPoint t)
      @Div.div ℂ inferInstance (TopPair.Hom.fst (𝟙 P ≫ w) z).2 (v z).2 ∈
        determinantSquareRay h₀ (Λ.isMaximalTotallyReal t) := by
    dsimp only
    rw [Category.id_comp]
    exact div_detSq_mem_determinantSquareRay h₀ (Λ.isMaximalTotallyReal t) _ _ rfl (hplane t)
  obtain ⟨_, _, _, hw⟩ := determinantSquareSection_diskCoordinates (P := P) (C := D) (F := E)
    w (𝟙 P) v hv hproj Λ h₀ hm
  have hid := TopPair.singularHomologyMap_id P (ModuleCat.of ℤ ℤ) 2
  have he := ConcreteCategory.congr_hom hid complexOrientedDiskClass
  rw [ModuleCat.id_apply] at he
  exact (congrArg (complexLineSectionWinding w) he.symm).trans hw

end Frame

variable {B X ι : Type} [TopologicalSpace B] [TopologicalSpace X]
  [NormalSpace X] [ParacompactSpace X]
  (C : VectorBundleCore ℂ B ℂ ι) (F : C(X, B)) {A : Set X}

local notation "P" => thomPair ℂ C.Fiber
local notation "Q" => TopPair.ofSubset (X := TopCat.of X) A

local instance : ∀ x, Module ℝ (C.Fiber x) := fun _ ↦ inferInstanceAs (Module ℝ ℂ)
local instance : ∀ x, IsScalarTower ℝ ℂ (C.Fiber x) :=
  fun _ ↦ inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
local instance : VectorBundle ℝ ℂ C.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- Fill a prescribed boundary section of a pullback determinant line, keeping
the boundary homotopies literally equal to fibrewise radial scaling. -/
theorem exists_windingPairMap_of_boundarySection (hA : IsClosed A) (b : (Q).snd ⟶ (P).snd)
    (hb : ∀ x : (Q).snd, (b x).val.proj = F x.val) :
    ∃ (w : Q ⟶ P) (h : TopCat.Homotopy (TopCat.ofHom F ≫ zeroSectionHom ℂ C.Fiber)
        (TopPair.Hom.fst w)),
      TopPair.Hom.snd w = b ∧
        (∀ x, (TopPair.Hom.fst w x).proj = F x) ∧
        ∀ (t : I) (x : X), h (t, x) =
          TotalSpace.mk' ℂ (F x) ((t : ℝ) • (TopPair.Hom.fst w x).2) := by
  let D := pullbackBundleCore C F
  let i : C(A, X) := ContinuousMap.subtypeVal A
  let β (x : A) : D.Fiber x.val := (b x).val.2
  have hb₀ : Continuous (fun x : A ↦
      TotalSpace.mk' ℂ (E := C.Fiber) (F x.val) (β x)) := by
    refine (continuous_subtype_val.comp b.hom.continuous).congr ?_
    intro x
    exact congrArg (fun y : B ↦ TotalSpace.mk' ℂ y ((b x).val.2 : ℂ)) (hb x)
  have hβ : Continuous (fun x : A ↦ (⟨x.val, β x⟩ : D.TotalSpace)) := by
    apply (continuous_pullbackBundleCore_mk_iff D i β).mp
    exact (continuous_pullbackBundleCore_mk_iff C (F.comp i) β).mpr hb₀
  let : ∀ x, Module ℝ (D.Fiber x) := fun _ ↦ inferInstanceAs (Module ℝ ℂ)
  let : ∀ x, IsScalarTower ℝ ℂ (D.Fiber x) :=
    fun _ ↦ inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
  let : VectorBundle ℝ ℂ D.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ _
  let : TietzeExtension.{0, 0} ℂ := .of_tvs ℝ
  obtain ⟨s, hs, hsEq⟩ := exists_continuous_extension_of_subtype hA β hβ
  let v : C(X, C.TotalSpace) :=
    ⟨fun x ↦ ⟨F x, s x⟩, (continuous_pullbackBundleCore_mk_iff C F s).mp hs⟩
  have hv (x : A) : v x.val = (b x).val := by
    change TotalSpace.mk' ℂ (E := C.Fiber) (F x.val) (s x.val) = _
    rw [hsEq x]
    exact (congrArg (fun y : B ↦ TotalSpace.mk' ℂ y ((b x).val.2 : ℂ)) (hb x)).symm
  let w : Q ⟶ P := TopPair.ofHom (TopCat.ofHom v) b (TopCat.ext fun x ↦ (hv x).symm)
  let h : TopCat.Homotopy (TopCat.ofHom F ≫ zeroSectionHom ℂ C.Fiber) (TopPair.Hom.fst w) :=
    { toFun := fun p ↦ TotalSpace.mk' ℂ (F p.2) ((p.1 : ℝ) • s p.2)
      continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul_totalSpace
        (v.continuous.comp continuous_snd)
      map_zero_left := fun x ↦ by
        change TotalSpace.mk' ℂ (E := C.Fiber) (F x) ((0 : ℝ) • s x) =
          zeroSectionHom ℂ C.Fiber (F x)
        rw [zeroSectionHom_apply, zero_smul]
        rfl
      map_one_left := fun x ↦ by
        change TotalSpace.mk' ℂ (E := C.Fiber) (F x) ((1 : ℝ) • s x) =
          TotalSpace.mk' ℂ (E := C.Fiber) (F x) (s x)
        rw [one_smul] }
  exact ⟨w, h, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

end JainFirst.Floer
