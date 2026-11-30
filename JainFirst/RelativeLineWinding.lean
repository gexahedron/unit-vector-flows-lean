module

public import JainFirst.DiscMaslov
public import JainFirst.RelativeEulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.Topology.VectorBundle.Smul

/-!
# The relative winding pairing of a complex line

A section nonzero on the subspace induces a map into the Thom pair. The Thom
class is normalized by counterclockwise winding in a complex fibre. A frame
extending across a disk reads the pairing as winding of the boundary section.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory CategoryTheory.Limits Metric Module Set TauCeti
open TauCeti.VectorBundleOrientation
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

local instance : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear

private theorem isZero_complexPuncturedPair_homology_one :
    IsZero (complexPuncturedPair.singularHomology Zₘ 1) := by
  have := isIso_homologyMap_diskToComplexLocalPair 1
  exact (isZero_singularHomology_diskBoundaryPair_of_ne Zₘ (n := 2) (k := 1) (by decide)).of_iso
    (asIso (TopPair.singularHomologyMap diskToComplexLocalPair Zₘ 1)).symm

private def windingKroneckerEquiv :
    complexPuncturedPair.singularCohomology Zₘ ℤ Zₘ 2 ≃ₗ[ℤ]
      (complexPuncturedPair.singularHomology Zₘ 2 ⟶ Zₘ) := by
  let := isZero_complexPuncturedPair_homology_one.projective
  exact LinearEquiv.ofBijective (complexPuncturedPair.singularKronecker ℤ 2)
    (complexPuncturedPair.singularKronecker_bijective_succ_of_projective_homology Zₘ Zₘ 1)

/-- The fibre cohomology class dual to counterclockwise winding in the punctured plane. -/
def complexWindingClass : complexPuncturedPair.singularCohomology Zₘ ℤ Zₘ 2 :=
  windingKroneckerEquiv.symm complexRelativeWinding

/-- The integral Kronecker pairing with the winding class is relative winding. -/
@[simp]
theorem singularKronecker_complexWindingClass :
    complexPuncturedPair.singularKronecker ℤ 2 complexWindingClass = complexRelativeWinding := by
  unfold complexWindingClass
  exact windingKroneckerEquiv.apply_symm_apply _

variable {B : Type} [TopologicalSpace B] {E : B → Type}
  [TopologicalSpace (TotalSpace ℂ E)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, IsScalarTower ℝ ℂ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

local instance : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E

private def complexWindingClassRank :
    complexPuncturedPair.singularCohomology Zₘ ℤ Zₘ (finrank ℝ ℂ) :=
  cast (congrArg (fun n : ℕ ↦ ↥(complexPuncturedPair.singularCohomology Zₘ ℤ Zₘ n))
    Complex.finrank_real_complex.symm) complexWindingClass

private def windingThomClassRank :
    (thomPair ℂ E).singularCohomology Zₘ ℤ Zₘ (finrank ℝ ℂ) :=
  (VectorBundleOrientation.complex ℂ E).thomClassOfModel
    (by simp [Complex.finrank_real_complex]) (complexOrientation ℂ) complexWindingClassRank

/-- The Thom class of a complex line bundle with the positive winding normalization. -/
def complexLineWindingThomClass :
    (thomPair ℂ E).singularCohomology Zₘ ℤ Zₘ 2 :=
  cast (congrArg (fun n : ℕ ↦ ↥((thomPair ℂ E).singularCohomology Zₘ ℤ Zₘ n))
    Complex.finrank_real_complex) windingThomClassRank

/-- Pairing with the winding-normalized Thom class of a complex line bundle. -/
def complexLineThomWinding : (thomPair ℂ E).singularHomology Zₘ 2 ⟶ Zₘ :=
  (thomPair ℂ E).singularKronecker ℤ 2 complexLineWindingThomClass

/-- Inclusion of a fibre in its complex coordinate chart into the Thom pair. -/
def complexLineFibrePairMap (b : B) : complexPuncturedPair ⟶ thomPair ℂ E :=
  ((trivializationAt ℂ E b).continuousLinearEquivAt ℝ b
    (FiberBundle.mem_baseSet_trivializationAt' b)).complZeroPairIso.inv ≫
      fiberThomPairMap ℂ E b

/-- On every fibre the Thom pairing is winding in its complex coordinate. -/
theorem complexLineThomWinding_fibre (b : B) :
    TopPair.singularHomologyMap (complexLineFibrePairMap (E := E) b) Zₘ 2 ≫
      complexLineThomWinding = complexRelativeWinding := by
  let e := trivializationAt ℂ E b
  let hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  let j := (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso
  have h₀ := singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
      (VectorBundleOrientation.complex ℂ E)
      (hι := by simp [Complex.finrank_real_complex]) (ω := complexOrientation ℂ)
      (g := complexWindingClassRank)
      e hb (VectorBundleOrientation.mapOrientation_complex ℂ E e hb)
  have h :
      TopPair.singularCohomologyMap (fiberThomPairMap ℂ E b) 2
        (complexLineWindingThomClass (E := E)) =
      TopPair.singularCohomologyMap j.hom 2 complexWindingClass := by
    have hnat (n : ℕ) (h : finrank ℝ ℂ = n) (x : (thomPair ℂ E).singularCohomology Zₘ ℤ Zₘ
        (finrank ℝ ℂ)) (y : complexPuncturedPair.singularCohomology Zₘ ℤ Zₘ (finrank ℝ ℂ))
        (he : TopPair.singularCohomologyMap (fiberThomPairMap ℂ E b) _ x =
          TopPair.singularCohomologyMap j.hom _ y) :
        TopPair.singularCohomologyMap (fiberThomPairMap ℂ E b) n
            (cast (congrArg (fun k : ℕ ↦ ↥((thomPair ℂ E).singularCohomology Zₘ ℤ Zₘ k)) h) x) =
          TopPair.singularCohomologyMap j.hom n
            (cast (congrArg (fun k : ℕ ↦ ↥(complexPuncturedPair.singularCohomology Zₘ ℤ Zₘ k)) h)
              y) := by
      subst n
      exact he
    have he := hnat 2 Complex.finrank_real_complex (windingThomClassRank (E := E))
      complexWindingClassRank h₀
    simpa only [complexLineWindingThomClass, complexWindingClassRank, cast_cast, cast_eq] using he
  rw [complexLineThomWinding, ← TopPair.singularKronecker_naturality]
  have hf : TopPair.singularCohomologyMap (complexLineFibrePairMap (E := E) b) 2
      complexLineWindingThomClass = complexWindingClass := by
    change TopPair.singularCohomologyMap (j.inv ≫ fiberThomPairMap ℂ E b) 2
      complexLineWindingThomClass = _
    rw [TopPair.singularCohomologyMap_comp_apply, h,
      ← TopPair.singularCohomologyMap_comp_apply, Iso.inv_hom_id,
      TopPair.singularCohomologyMap_id]
    rfl
  rw [hf, singularKronecker_complexWindingClass]

/-- The relative Euler pairing of a complex line with a section nonzero on the subspace. -/
def complexLineSectionWinding {P : TopPair.{0}} (s : P ⟶ thomPair ℂ E) :
    P.singularHomology Zₘ 2 ⟶ Zₘ :=
  TopPair.singularHomologyMap s Zₘ 2 ≫ complexLineThomWinding

/-- Winding of a section restricted through any map of pairs is the induced relative pairing. -/
theorem complexLineSectionWinding_comp {P Q : TopPair.{0}}
    (s : P ⟶ thomPair ℂ E) (u : Q ⟶ P) :
    TopPair.singularHomologyMap u Zₘ 2 ≫ complexLineSectionWinding s =
      complexLineSectionWinding (u ≫ s) := by
  rw [complexLineSectionWinding, complexLineSectionWinding, TopPair.singularHomologyMap_comp,
    Category.assoc]

/-- The ambient complex coordinate of a map into the plane and punctured plane. -/
@[expose]
def puncturedPairCoordinate {Q : TopPair.{0}} (f : Q ⟶ complexPuncturedPair) : C(Q.fst, ℂ) :=
  (TopPair.Hom.fst f).hom

private theorem nonzero_boundary {Q : TopPair.{0}} (f : Q ⟶ complexPuncturedPair) (z : Q.snd) :
    puncturedPairCoordinate f (Q.map z) ≠ 0 := by
  unfold puncturedPairCoordinate
  erw [← TopPair.Hom.w_apply f z]
  exact (TopPair.Hom.snd f z).property

/-- A complex-valued map nonzero on the subspace, times a nowhere-zero frame in a complex
line bundle, defines a map into the Thom pair. -/
def scaleFramePairMap {Q : TopPair.{0}} (f : Q ⟶ complexPuncturedPair)
    (v : C(Q.fst, TotalSpace ℂ E)) (hv : ∀ z, (v z).2 ≠ 0) : Q ⟶ thomPair ℂ E := by
  let g : C(Q.fst, TotalSpace ℂ E) :=
    ⟨fun z ↦ TotalSpace.mk' ℂ (v z).proj (puncturedPairCoordinate f z • (v z).2),
      (puncturedPairCoordinate f).continuous.smul_totalSpace v.continuous⟩
  have hg (z : Q.snd) : g (Q.map z) ∈ zeroSectionCompl ℂ E := by
    apply mem_zeroSectionCompl.2
    exact smul_ne_zero (nonzero_boundary f z) (hv _)
  exact TopPair.ofHom (TopCat.ofHom g) (TopCat.ofHom
    ⟨fun z ↦ ⟨g (Q.map z), hg z⟩, (g.continuous.comp Q.map.hom.continuous).subtype_mk _⟩)
    (TopCat.ext fun _ ↦ rfl)

omit [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)] in
/-- In the ambient component the map scales the frame by the complex-valued map. -/
theorem scaleFramePairMap_fst_apply {Q : TopPair.{0}} (f : Q ⟶ complexPuncturedPair)
    (v : C(Q.fst, TotalSpace ℂ E)) (hv : ∀ z, (v z).2 ≠ 0) (z : Q.fst) :
    TopPair.Hom.fst (scaleFramePairMap f v hv) z =
      TotalSpace.mk' ℂ (v z).proj (puncturedPairCoordinate f z • (v z).2) := by
  unfold scaleFramePairMap
  rfl

private def scaleFrameHomotopy {Q : TopPair.{0}} (f : Q ⟶ complexPuncturedPair)
    {v w : C(Q.fst, TotalSpace ℂ E)} (hv : ∀ z, (v z).2 ≠ 0) (hw : ∀ z, (w z).2 ≠ 0)
    (h : v.Homotopy w) (hn : ∀ p, (h p).2 ≠ 0) :
    TopPair.Homotopy (scaleFramePairMap f v hv) (scaleFramePairMap f w hw) := by
  let F (p : I × Q.fst) := TotalSpace.mk' ℂ (h p).proj (puncturedPairCoordinate f p.2 • (h p).2)
  have hF : Continuous F :=
    ((puncturedPairCoordinate f).continuous.comp continuous_snd).smul_totalSpace h.continuous
  have hb (p : I × Q.snd) : F (p.1, Q.map p.2) ∈ zeroSectionCompl ℂ E := by
    apply mem_zeroSectionCompl.2
    exact smul_ne_zero (nonzero_boundary f p.2) (hn _)
  have h₀ (z : Q.fst) : F (0, z) = TopPair.Hom.fst (scaleFramePairMap f v hv) z := by
    rw [scaleFramePairMap_fst_apply]
    exact congrArg (fun p : TotalSpace ℂ E ↦
      TotalSpace.mk' ℂ p.proj (puncturedPairCoordinate f z • p.2)) (h.apply_zero z)
  have h₁ (z : Q.fst) : F (1, z) = TopPair.Hom.fst (scaleFramePairMap f w hw) z := by
    rw [scaleFramePairMap_fst_apply]
    exact congrArg (fun p : TotalSpace ℂ E ↦
      TotalSpace.mk' ℂ p.proj (puncturedPairCoordinate f z • p.2)) (h.apply_one z)
  exact {
    fst := ⟨⟨F, hF⟩, h₀, h₁⟩
    snd := ⟨⟨fun p ↦ ⟨F (p.1, Q.map p.2), hb p⟩,
      (hF.comp (continuous_fst.prodMk (Q.map.hom.continuous.comp continuous_snd))).subtype_mk _⟩,
      fun z ↦ Subtype.ext ((h₀ (Q.map z)).trans (TopPair.Hom.w_apply _ z).symm),
      fun z ↦ Subtype.ext ((h₁ (Q.map z)).trans (TopPair.Hom.w_apply _ z).symm)⟩ }

private def mulComplexPairMap (c : ℂ) (hc : c ≠ 0) : complexPuncturedPair ⟶ complexPuncturedPair :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨(c * ·), continuous_const.mul continuous_id⟩)
    (fun _ hz ↦ mul_ne_zero hc hz)

private theorem homologyMap_mulComplexPairMap (c : ℂ) (hc : c ≠ 0) :
    TopPair.singularHomologyMap (mulComplexPairMap c hc) Zₘ 2 = 𝟙 _ := by
  let : PathConnectedSpace (sphere (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← finrank_eq_rank, Complex.finrank_real_complex]; norm_num) 0 (by norm_num))
  let : PathConnectedSpace ↥({(0 : ℂ)}ᶜ : Set ℂ) :=
    (complSingletonHomotopyEquivSphere (0 : ℂ)).symm.pathConnectedSpace
  let p : Path (⟨c, hc⟩ : ↥({(0 : ℂ)}ᶜ : Set ℂ)) ⟨1, one_ne_zero⟩ :=
    (PathConnectedSpace.joined _ _).somePath
  let f : TopCat.of ℂ ⟶ TopCat.of ℂ :=
    TopPair.Hom.fst (mulComplexPairMap c hc)
  let H : f.hom.Homotopy (TopCat.Hom.hom (𝟙 (TopCat.of ℂ))) :=
    { toFun := fun q ↦ ((p q.1 : complexPuncturedPair.snd) : ℂ) * q.2
      continuous_toFun := (continuous_subtype_val.comp (p.continuous.comp continuous_fst)).mul
        continuous_snd
      map_zero_left z := by
        rw [p.source]
        simp [f, mulComplexPairMap, TopPair.ofSubsetMap_fst]
      map_one_left z := by rw [p.target]; exact one_mul z }
  let H' := TopPair.ofSubsetHomotopy
    (B := ({0}ᶜ : Set (TopCat.of ℂ))) (B' := ({0}ᶜ : Set (TopCat.of ℂ))) H
    (fun t z hz ↦ show ((p t : complexPuncturedPair.snd) : ℂ) * z ≠ 0 from
      mul_ne_zero (p t).property hz)
  have hm : TopPair.Homotopy (mulComplexPairMap c hc) (𝟙 complexPuncturedPair) := by
    convert H' using 1
    · exact TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm
    · exact TopPair.hom_ext_of_fst _ ((TopPair.Hom.fst_id _).trans
        (TopPair.ofSubsetMap_fst _ _).symm)
  rw [hm.congr_singularHomologyMap Zₘ 2, TopPair.singularHomologyMap_id]

/-- Over a contractible ambient space, the Thom evaluation of a section in an extending
complex line frame is the relative winding of its complex coordinate. -/
theorem complexLineSectionWinding_scaleFramePairMap {Q : TopPair.{0}} [ContractibleSpace Q.fst]
    (f : Q ⟶ complexPuncturedPair) (v : C(Q.fst, TotalSpace ℂ E)) (hv : ∀ z, (v z).2 ≠ 0) :
    complexLineSectionWinding (scaleFramePairMap f v hv) =
      TopPair.singularHomologyMap f Zₘ 2 ≫ complexRelativeWinding := by
  obtain ⟨z₀, ⟨h⟩⟩ := id_nullhomotopic Q.fst
  let w : C(Q.fst, TotalSpace ℂ E) := ContinuousMap.const _ (v z₀)
  let H : v.Homotopy w :=
    { toFun := fun p ↦ v (h p)
      continuous_toFun := v.continuous.comp h.continuous
      map_zero_left z := by rw [h.apply_zero]; rfl
      map_one_left z := by rw [h.apply_one]; rfl }
  have hw (z : Q.fst) : (w z).2 ≠ 0 := hv z₀
  have he := (scaleFrameHomotopy f hv hw H (fun p ↦ hv (h p))).congr_singularHomologyMap Zₘ 2
  let b := (v z₀).proj
  let e := trivializationAt ℂ E b
  let hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  let equiv := e.continuousLinearEquivAt ℂ b hb
  let c := equiv (v z₀).2
  have hc : c ≠ 0 := (map_ne_zero_iff equiv equiv.injective).2 (hv z₀)
  have hfactor : scaleFramePairMap f w hw =
      f ≫ mulComplexPairMap c hc ≫ complexLineFibrePairMap (E := E) b := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    rw [scaleFramePairMap_fst_apply, TopPair.Hom.fst_comp, TopCat.comp_app,
      TopPair.Hom.fst_comp, TopCat.comp_app]
    rw [mulComplexPairMap, TopPair.ofSubsetMap_fst_apply]
    change TotalSpace.mk' ℂ b (puncturedPairCoordinate f z • (v z₀).2) =
      TopPair.Hom.fst (complexLineFibrePairMap b) (c * puncturedPairCoordinate f z)
    rw [complexLineFibrePairMap, TopPair.Hom.fst_comp, TopCat.comp_app,
      fiberThomPairMap_fst_apply, ContinuousLinearEquiv.complZeroPairIso_inv_fst_apply]
    have hl (z : ℂ) : (e.continuousLinearEquivAt ℝ b hb).symm z = equiv.symm z := rfl
    rw [hl, mul_comm c, ← smul_eq_mul, map_smul, ContinuousLinearEquiv.symm_apply_apply]
  rw [complexLineSectionWinding, he, hfactor, TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyMap_comp, Category.assoc, Category.assoc,
    complexLineThomWinding_fibre, homologyMap_mulComplexPairMap, Category.id_comp]

/-- A Thom pairing written in an extending complex line frame computes the determinant-phase
Maslov index of the boundary loop. -/
theorem complexLineSectionWinding_disk_eq_maslovIndex {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : diskBoundaryPair.{0} 2 ⟶ complexPuncturedPair)
    (v : C((diskBoundaryPair.{0} 2).fst, TotalSpace ℂ E)) (hv : ∀ z, (v z).2 ≠ 0)
    (Λ : TotallyRealLoop F) {L₀ : Submodule ℝ F}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ F Complex.I).restrictScalars ℝ) L₀)
    (hphase : ∀ t : I,
      (puncturedComplexDirection (TopPair.Hom.snd f
        (sphereOneIsoCircleUnlifted.inv (Circle.expLoop t))) : ℂ) =
      hL₀.maslovPhase (Λ.isMaximalTotallyReal t)) :
    complexLineSectionWinding (scaleFramePairMap f v hv) complexOrientedDiskClass =
      Λ.maslovIndex := by
  rw [complexLineSectionWinding_scaleFramePairMap, ModuleCat.comp_apply]
  exact complexRelativeWinding_disk_eq_maslovIndex f Λ hL₀ hphase

/-- Restricting a relative line pairing along a disc map computes the boundary Maslov index
when the extending line frame reads the section as the phase of the prescribed plane loop. -/
theorem complexLineSectionWinding_push_disk_eq_maslovIndex {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {P : TopPair.{0}} (s : P ⟶ thomPair ℂ E)
    (u : diskBoundaryPair.{0} 2 ⟶ P) (f : diskBoundaryPair.{0} 2 ⟶ complexPuncturedPair)
    (v : C((diskBoundaryPair.{0} 2).fst, TotalSpace ℂ E)) (hv : ∀ z, (v z).2 ≠ 0)
    (hframe : u ≫ s = scaleFramePairMap f v hv)
    (Λ : TotallyRealLoop F) {L₀ : Submodule ℝ F}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ F Complex.I).restrictScalars ℝ) L₀)
    (hphase : ∀ t : I,
      (puncturedComplexDirection (TopPair.Hom.snd f
        (sphereOneIsoCircleUnlifted.inv (Circle.expLoop t))) : ℂ) =
      hL₀.maslovPhase (Λ.isMaximalTotallyReal t)) :
    complexLineSectionWinding s (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass) =
      Λ.maslovIndex := by
  have h := complexLineSectionWinding_comp s u
  rw [hframe] at h
  exact (ConcreteCategory.congr_hom h complexOrientedDiskClass).trans
    (complexLineSectionWinding_disk_eq_maslovIndex f v hv Λ hL₀ hphase)

end JainFirst
