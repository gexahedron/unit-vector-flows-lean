module

public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.Pairwise.NativeGraphCoefficientTopology
import all JainFirst.Pairwise.NativeGraphCoefficientTopology
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.EquatorRelativeArea
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# The actual common inactive torus of every partial graph stage

SOURCE-ONLY, UNCOMPILED. Fix every active antidiagonal pair at one fixed
equatorial antipodal pair and retain all inactive circles. The resulting
embedded carrier lies in both literal supports. Its inclusion into the actual
stage is surjective on H₁, derived from product fundamental groups and degree-one
Hurewicz. The original pair LES then makes the relative H₂ map surjective.
No homology-surjectivity, numerical Maslov, degree or index equality is a premise.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeStageCommonTorus

open Floer Floer.V4 GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

section ConstantLeft

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- The literal constant-left inclusion of one factor. -/
def constantLeft (a : A) : C(B, A × B) :=
  ⟨fun b ↦ (a, b), continuous_const.prodMk continuous_id⟩

/-- A trivial first-factor fundamental group contributes no missing loops. -/
theorem constantLeft_fundamentalGroup_surjective (a : A) (b : B)
    [Subsingleton (FundamentalGroup A a)] :
    Function.Surjective (FundamentalGroup.map (constantLeft (B := B) a) b) := by
  let e := FundamentalGroup.prodMulEquiv a b
  intro γ
  let δ := (e γ).2
  refine ⟨δ, ?_⟩
  apply e.injective
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · change ((FundamentalGroup.prodMulEquiv a b)
      (FundamentalGroup.map (constantLeft (B := B) a) b δ)).2 = δ
    rw [FundamentalGroup.prodMulEquiv_apply]
    have h : (FundamentalGroup.map (ContinuousMap.snd : C(A × B, B)) (a, b)).comp
        (FundamentalGroup.map (constantLeft (B := B) a) b) = MonoidHom.id _ := by
      erw [← FundamentalGroup.map_comp]
      change FundamentalGroup.map (ContinuousMap.id B) b = MonoidHom.id _
      exact FundamentalGroup.map_id b
    exact congrArg (fun f ↦ f δ) h

/-- Naturality of degree-one Hurewicz transfers the actual surjection on
fundamental groups to integral first homology. -/
theorem constantLeft_homologyOne_surjective [PathConnectedSpace A]
    [PathConnectedSpace B] (a : A) (b : B)
    [Subsingleton (FundamentalGroup A a)] :
    Function.Surjective
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (constantLeft (B := B) a))) Zₘ 1) := by
  change Function.Surjective
    (HomologicalComplex.homologyMap
      ((singularChains ℤ).map (TopCat.ofHom (constantLeft (B := B) a))) 1).hom
  intro q
  obtain ⟨z, rfl⟩ :=
    (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of (A × B)) (a, b)).surjective q
  obtain ⟨γ, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of z
  obtain ⟨δ, hδ⟩ := constantLeft_fundamentalGroup_surjective a b γ
  refine ⟨HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of B) b
    (Additive.ofMul (Group.Abelianization.of δ)), ?_⟩
  rw [HurewiczOne.homologyMap_hurewiczHomologyAddEquiv
    (X := TopCat.of B) (Y := TopCat.of (A × B))
    (TopCat.ofHom (constantLeft (B := B) a)) (x := b)]
  simp only [toMul_ofMul, TopCat.hom_ofHom, Group.Abelianization.map_of, hδ]
  rfl

end ConstantLeft

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The same fixed physical equator point is used at every active edge. -/
def fixedActivePoint : UnitSphere := equatorBraneParam 1

theorem fixedActivePoint_height : (fixedActivePoint : Vec3) 2 = 0 := by
  exact (Set.ext_iff.mp range_equatorBraneParam _).mp ⟨1, rfl⟩

/-- The actual circle parameters that remain at the stage. -/
abbrev commonTorusCarrier (s : Finset E) := StageEquatorDart s → Circle

/-- Insert the fixed active sphere values into the original stage carrier. -/
def commonCarrierInclusion (s : Finset E) :
    C(commonTorusCarrier s, NativeStageCarrier s) :=
  constantLeft (fun _ : (↑s : Type) ↦ fixedActivePoint)

/-- The common torus is embedded in the original dart-sphere ambient. -/
def commonTorusParam (s : Finset E) (p : commonTorusCarrier s) : Ambient E :=
  nativeStageParam s (commonCarrierInclusion s p)

omit [Fintype E] in
theorem commonTorusParam_active_false (s : Finset E) (p : commonTorusCarrier s)
    (e : E) (he : e ∈ s) : commonTorusParam s p (e, false) = fixedActivePoint := by
  simp only [commonTorusParam, commonCarrierInclusion, constantLeft,
    ContinuousMap.coe_mk, nativeStageParam, dite_eq_left he,
    Bool.false_eq_true, ite_false]

omit [Fintype E] in
theorem commonTorusParam_active_true (s : Finset E) (p : commonTorusCarrier s)
    (e : E) (he : e ∈ s) : commonTorusParam s p (e, true) = -fixedActivePoint := by
  simp only [commonTorusParam, commonCarrierInclusion, constantLeft,
    ContinuousMap.coe_mk, nativeStageParam, dite_eq_left he, ite_true]

omit [Fintype E] in
theorem commonTorusParam_inactive (s : Finset E) (p : commonTorusCarrier s)
    (d : Dart E) (hd : d.1 ∉ s) :
    commonTorusParam s p d = equatorBraneParam (p ⟨d, hd⟩) := by
  simp only [commonTorusParam, commonCarrierInclusion, constantLeft,
    ContinuousMap.coe_mk, nativeStageParam, dite_eq_right hd]

theorem continuous_commonTorusParam (s : Finset E) : Continuous (commonTorusParam s) :=
  (contMDiff_nativeStageParam s).continuous.comp (commonCarrierInclusion s).continuous

omit [Fintype E] in
theorem injective_commonTorusParam (s : Finset E) : Function.Injective (commonTorusParam s) := by
  intro p q h
  exact congrArg Prod.snd (injective_nativeStageParam s h)

theorem isEmbedding_commonTorusParam (s : Finset E) :
    Topology.IsEmbedding (commonTorusParam s) :=
  ((continuous_commonTorusParam s).isClosedEmbedding (injective_commonTorusParam s)).isEmbedding

omit [Fintype E] in
theorem commonTorusParam_mem_stage (s : Finset E) (p : commonTorusCarrier s) :
    commonTorusParam s p ∈ edgeStage s :=
  (Set.ext_iff.mp (range_nativeStageParam s) _).mp ⟨commonCarrierInclusion s p, rfl⟩

omit [Fintype E] in
theorem commonTorusParam_mem_clifford (s : Finset E) (p : commonTorusCarrier s) :
    commonTorusParam s p ∈ cliffordTorus (Dart E) := by
  rintro ⟨e, b⟩
  by_cases he : e ∈ s
  · cases b
    · rw [commonTorusParam_active_false s p e he]
      exact fixedActivePoint_height
    · rw [commonTorusParam_active_true s p e he]
      simp only [coe_neg_sphere, PiLp.neg_apply, fixedActivePoint_height, neg_zero]
  · rw [commonTorusParam_inactive s p (e, b) he]
    exact (Set.ext_iff.mp range_equatorBraneParam _).mp ⟨p ⟨(e, b), he⟩, rfl⟩

omit [Fintype E] in
theorem commonTorusParam_mem_empty (s : Finset E) (p : commonTorusCarrier s) :
    commonTorusParam s p ∈ edgeStage (∅ : Finset E) := by
  intro e
  rw [ite_eq_right (Finset.notMem_empty e)]
  intro b
  exact commonTorusParam_mem_clifford s p (e, b)

/-- Its boundary carrier is the actual embedded circle product, while its
ambient space is the unchanged original dart-sphere product. -/
def commonTorusPair (s : Finset E) : TopPair.{0} :=
  TopPair.of (A := TopCat.of (commonTorusCarrier s)) (X := TopCat.of (Ambient E))
    (TopCat.ofHom ⟨commonTorusParam s, continuous_commonTorusParam s⟩)
    (isEmbedding_commonTorusParam s)

def commonTorusToStage (s : Finset E) : commonTorusPair s ⟶ stagePair s :=
  TopPair.ofHom (𝟙 (TopCat.of (Ambient E)))
    (TopCat.ofHom ⟨fun p ↦ ⟨commonTorusParam s p, commonTorusParam_mem_stage s p⟩,
      (continuous_commonTorusParam s).subtype_mk _⟩) (by ext p; rfl)

def commonTorusToEmptyStage (s : Finset E) :
    commonTorusPair s ⟶ stagePair (∅ : Finset E) :=
  TopPair.ofHom (𝟙 (TopCat.of (Ambient E)))
    (TopCat.ofHom ⟨fun p ↦ ⟨commonTorusParam s p, commonTorusParam_mem_empty s p⟩,
      (continuous_commonTorusParam s).subtype_mk _⟩) (by ext p; rfl)

def commonTorusToClifford (s : Finset E) : commonTorusPair s ⟶
    TopPair.ofSubset (X := TopCat.of (Ambient E)) (cliffordTorus (Dart E)) :=
  TopPair.ofHom (𝟙 (TopCat.of (Ambient E)))
    (TopCat.ofHom ⟨fun p ↦ ⟨commonTorusParam s p, commonTorusParam_mem_clifford s p⟩,
      (continuous_commonTorusParam s).subtype_mk _⟩) (by ext p; rfl)

theorem commonTorusToStage_fst (s : Finset E) :
    TopPair.Hom.fst (commonTorusToStage s) = 𝟙 (TopCat.of (Ambient E)) := rfl

theorem commonTorusToEmptyStage_fst (s : Finset E) :
    TopPair.Hom.fst (commonTorusToEmptyStage s) = 𝟙 (TopCat.of (Ambient E)) := rfl

theorem commonTorusToClifford_fst (s : Finset E) :
    TopPair.Hom.fst (commonTorusToClifford s) = 𝟙 (TopCat.of (Ambient E)) := rfl

/-- The actual stage parametrization is a homeomorphism onto its literal
original support, without changing its subspace topology. -/
def stageCarrierToSupport (s : Finset E) : NativeStageCarrier s ≃ₜ edgeStage s :=
  (((contMDiff_nativeStageParam s).continuous.isClosedEmbedding
    (injective_nativeStageParam s)).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr (range_nativeStageParam s))

theorem stageCarrierToSupport_val (s : Finset E) (p : NativeStageCarrier s) :
    (stageCarrierToSupport s p).val = nativeStageParam s p := rfl

theorem commonTorusToStage_snd_eq (s : Finset E) :
    TopPair.Hom.snd (commonTorusToStage s) =
      TopCat.ofHom ((stageCarrierToSupport s :
        C(NativeStageCarrier s, edgeStage s)).comp (commonCarrierInclusion s)) := by
  apply TopCat.ext
  intro p
  exact Subtype.ext rfl

/-- Only the inactive circles contribute to actual first homology. This
surjectivity is derived from the explicit carrier inclusion. -/
theorem commonTorusToStage_homologyOne_surjective (s : Finset E) :
    Function.Surjective (SSet.homologyMap
      (TopCat.toSSet.map (TopPair.Hom.snd (commonTorusToStage s))) Zₘ 1) := by
  let : SimplyConnectedSpace UnitSphere :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let a : (↑s : Type) → UnitSphere := fun _ ↦ fixedActivePoint
  let b : commonTorusCarrier s := fun _ ↦ 1
  let : Subsingleton (FundamentalGroup ((↑s : Type) → UnitSphere) a) :=
    (FundamentalGroup.piMulEquiv a).injective.subsingleton
  let H₁ : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
    (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ
  have hi : Function.Surjective
      (H₁.map (TopCat.ofHom (commonCarrierInclusion s))).hom :=
    constantLeft_homologyOne_surjective
      (A := (↑s : Type) → UnitSphere) (B := commonTorusCarrier s) a b
  let e : TopCat.of (NativeStageCarrier s) ≅ TopCat.of (edgeStage s) :=
    TopCat.isoOfHomeo (stageCarrierToSupport s)
  have he : Function.Surjective (H₁.map e.hom).hom := by
    intro y
    obtain ⟨x, hx⟩ := (H₁.mapIso e).toLinearEquiv.surjective y
    exact ⟨x, by simpa only [CategoryTheory.Iso.toLinearEquiv_apply,
      CategoryTheory.Functor.mapIso_hom] using hx⟩
  have hsnd : TopPair.Hom.snd (commonTorusToStage s) =
      TopCat.ofHom (commonCarrierInclusion s) ≫ e.hom := by
    dsimp only [e]
    rw [TopCat.isoOfHomeo_hom, commonTorusToStage_snd_eq, TopCat.ofHom_comp]
  change Function.Surjective (H₁.map (TopPair.Hom.snd (commonTorusToStage s))).hom
  rw [hsnd, CategoryTheory.Functor.map_comp]
  exact he.comp hi

/-- Every original stage relative class is represented by a class whose
boundary lies on the actual common inactive torus. The proof chases the
original pair LES using the same ambient identity and H₁(M)=0. -/
theorem commonTorusToStage_relative_surjective (s : Finset E) :
    Function.Surjective (TopPair.singularHomologyMap (commonTorusToStage s) Zₘ 2) := by
  let P : TopPair.{0} := commonTorusPair s
  let Q : TopPair.{0} := stagePair s
  let f : P ⟶ Q := commonTorusToStage s
  have hδP : Function.Surjective (P.singularHomologyδ Zₘ 2 1 (by decide)).hom := by
    apply (ModuleCat.epi_iff_surjective _).mp
    exact (P.singularHomology_exact_subspace Zₘ 2 1 (by decide)).epi_f
      ((ambient_homologyOne_zero (E := E)).eq_of_tgt _ _)
  let C : ShortComplex (ModuleCat ℤ) := ShortComplex.mk _ _
    (Q.singularHomologyπ_comp_singularHomologyδ Zₘ 2 1 (by decide))
  have hexact : Function.Exact (Q.singularHomologyπ Zₘ 2).hom
      (Q.singularHomologyδ Zₘ 2 1 (by decide)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp
      (Q.singularHomology_exact_relative Zₘ 2 1 (by decide))
  intro a
  obtain ⟨b, hb⟩ := commonTorusToStage_homologyOne_surjective s
    (Q.singularHomologyδ Zₘ 2 1 (by decide) a)
  obtain ⟨x, hx⟩ := hδP b
  have hδ : Q.singularHomologyδ Zₘ 2 1 (by decide)
      (TopPair.singularHomologyMap f Zₘ 2 x) =
      Q.singularHomologyδ Zₘ 2 1 (by decide) a := by
    have h := ConcreteCategory.congr_hom
      (TopPair.singularHomologyδ_naturality (R := Zₘ) f 2 1 (by decide)) x
    simp only [ConcreteCategory.comp_apply] at h
    dsimp only [f] at h
    erw [hx, hb] at h
    exact h.symm
  let d : ↥(Q.singularHomology Zₘ 2) :=
    a - TopPair.singularHomologyMap f Zₘ 2 x
  have hd : Q.singularHomologyδ Zₘ 2 1 (by decide) d = 0 := by
    rw [map_sub, hδ, sub_self]
  obtain ⟨A, hA⟩ := (hexact d).mp hd
  refine ⟨x + P.singularHomologyπ Zₘ 2 A, ?_⟩
  have hπ : TopPair.singularHomologyMap f Zₘ 2 (P.singularHomologyπ Zₘ 2 A) =
      Q.singularHomologyπ Zₘ 2 A := by
    have h := TopPair.singularHomologyπ_naturality f Zₘ 2
    dsimp only [f] at h
    erw [commonTorusToStage_fst, CategoryTheory.Functor.map_id,
      SSet.homologyMap_id, Category.id_comp] at h
    exact (ConcreteCategory.congr_hom h A).symm
  rw [map_add, hπ, hA]
  dsimp only [d]
  abel

end JainFirst.Pairwise.NativeStageCommonTorus
