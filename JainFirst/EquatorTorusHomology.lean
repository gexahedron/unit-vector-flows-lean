module

public import JainFirst.EquatorDisc
import Mathlib.Algebra.Category.ModuleCat.Free
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic

/-!
# Integral relative homology of the product equator

Künneth computes the ranks of the absolute groups in the long exact sequence.
The torus inclusion factors through the affine coordinate space, so the sequence
is short exact in degree two. Projecting to each sphere and intersecting with its
two poles gives the dual coordinates to the inserted hemisphere discs.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Metric MonoidalCategory Set TauCeti
open Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

/-- Inclusion of the product of unit circles into the product of Riemann spheres. -/
@[expose] def equatorTorusInclusion (n : ℕ) : C(Fin n → Circle, Fin n → OnePoint ℂ) :=
  ⟨fun p i ↦ ((p i : ℂ) : OnePoint ℂ), continuous_pi fun i ↦
    OnePoint.continuous_coe.comp (continuous_subtype_val.comp (continuous_apply i))⟩

/-- The product torus as a subset of the product of Riemann spheres. -/
@[expose] def equatorTorus (n : ℕ) : Set (Fin n → OnePoint ℂ) := Set.range (equatorTorusInclusion n)

/-- Membership in the equator torus is the coordinatewise boundary condition. -/
theorem mem_equatorTorus_iff {n : ℕ} {p : Fin n → OnePoint ℂ} :
    p ∈ equatorTorus n ↔ ∀ i, p i ∈ sphereEquator := by
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨a i, rfl⟩
  · intro h
    choose a ha using h
    exact ⟨a, funext ha⟩

/-- The product pair formed by the sphere product and its equator torus. -/
abbrev equatorTorusPair (n : ℕ) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Fin n → OnePoint ℂ)) (equatorTorus n)

/-- The equator subset with its induced topology is the product of circles. -/
def equatorTorusHomeomorph (n : ℕ) : (Fin n → Circle) ≃ₜ equatorTorus n := by
  have hinj : Function.Injective (equatorTorusInclusion n) := by
    intro p q h
    funext i
    exact Circle.ext (OnePoint.coe_injective (congrFun h i))
  exact ((equatorTorusInclusion n).continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph

/-- The torus homeomorphism takes each circle value to the corresponding affine point. -/
@[simp] theorem coe_equatorTorusHomeomorph_apply (n : ℕ) (p : Fin n → Circle) :
    ((equatorTorusHomeomorph n) p).val = equatorTorusInclusion n p := by
  unfold equatorTorusHomeomorph
  exact IsEmbedding.toHomeomorph_apply_coe _ _

/-- Project a product pair onto one sphere and its equator. -/
def equatorTorusProjection {n : ℕ} (i : Fin n) : equatorTorusPair n ⟶ equatorSpherePair :=
  TopPair.ofSubsetMap (B := equatorTorus n) (B' := sphereEquator)
    (TopCat.ofHom (X := TopCat.of (Fin n → OnePoint ℂ)) (Y := TopCat.of (OnePoint ℂ))
      ⟨fun p ↦ p i, continuous_apply i⟩) fun _ h ↦ mem_equatorTorus_iff.1 h i

/-- Insert one sphere factor at the specified point of the product torus. -/
def equatorTorusFactor {n : ℕ} (p : Fin n → Circle) (i : Fin n) :
    equatorSpherePair ⟶ equatorTorusPair n :=
  TopPair.ofSubsetMap (B := sphereEquator) (B' := equatorTorus n)
    (TopCat.ofHom ⟨fun x j ↦ if j = i then x else equatorTorusInclusion n p j,
      continuous_pi fun j ↦ by split_ifs <;> fun_prop⟩) fun x hx ↦ by
    apply mem_equatorTorus_iff.2
    intro j
    change (if j = i then x else equatorTorusInclusion n p j) ∈ sphereEquator
    split_ifs
    · exact hx
    · exact ⟨p j, rfl⟩

/-- The ambient component of a torus projection is evaluation at its index. -/
@[simp] theorem equatorTorusProjection_apply {n : ℕ} (i : Fin n) (x : (equatorTorusPair n).fst) :
    TopPair.Hom.fst (equatorTorusProjection i) x = x i :=
  TopPair.ofSubsetMap_fst_apply _ _ _

/-- The ambient component of a factor insertion fixes the complementary coordinates. -/
@[simp] theorem equatorTorusFactor_apply {n : ℕ} (p : Fin n → Circle) (i j : Fin n)
    (x : equatorSpherePair.fst) :
    TopPair.Hom.fst (equatorTorusFactor p i) x j =
      if j = i then x else equatorTorusInclusion n p j := by
  unfold equatorTorusFactor
  rw [TopPair.ofSubsetMap_fst_apply]
  rfl

private abbrev H (k : ℕ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ
local notation "A" n => TopCat.of (Fin n → OnePoint ℂ)
local notation "T" n => TopCat.of (Fin n → Circle)

private def homologyTensorIso (X Y : TopCat.{0}) (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ℤₘ ⊗ ℤₘ)).obj (X ⊗ Y) ≅
      (H k).obj (X ⊗ Y) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso (λ_ (𝟙_ (ModuleCat.{0} ℤ)))).app _

private def finSuccHomeomorph (X : Type) [TopologicalSpace X] (n : ℕ) :
    (Fin (n + 1) → X) ≃ₜ X × (Fin n → X) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun _ ↦ continuous_apply _)
  continuous_invFun := continuous_pi fun i ↦
    Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) i

private def piSuccHomologyIso (X : TopCat.{0}) (n k : ℕ) :
    (H k).obj (TopCat.of (Fin (n + 1) → X)) ≅
      (H k).obj (X ⊗ TopCat.of (Fin n → X)) :=
  (H k).mapIso (TopCat.isoOfHomeo (finSuccHomeomorph X n))

private def piZeroHomologyIso (X : TopCat.{0}) (k : ℕ) :
    (H k).obj (TopCat.of (Fin 0 → X)) ≅ (H k).obj (TopCat.of PUnit.{1}) :=
  (H k).mapIso (TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique _ _))

private theorem free_finProductHomology (X : TopCat.{0})
    [∀ k, Module.Free ℤ ((H k).obj X)] :
    ∀ n k, Module.Free ℤ ((H k).obj (TopCat.of (Fin n → X))) := by
  intro n
  induction n with
  | zero => exact fun k ↦ .of_equiv (piZeroHomologyIso X k).toLinearEquiv.symm
  | succ n ih =>
    let := ih
    intro k
    let Y := TopCat.of (Fin n → X)
    let := TopCat.free_singularHomology_tensor X Y ℤₘ ℤₘ k
    let e := (piSuccHomologyIso X n k).trans (homologyTensorIso X Y k).symm
    exact .of_equiv e.toLinearEquiv.symm

private theorem finite_finProductHomology (X : TopCat.{0})
    [∀ k, Module.Free ℤ ((H k).obj X)] [∀ k, Module.Finite ℤ ((H k).obj X)] :
    ∀ n k, Module.Finite ℤ ((H k).obj (TopCat.of (Fin n → X))) := by
  intro n
  induction n with
  | zero => exact fun k ↦ .equiv (piZeroHomologyIso X k).toLinearEquiv.symm
  | succ n ih =>
    let := ih
    let := free_finProductHomology X n
    intro k
    let Y := TopCat.of (Fin n → X)
    let := TopCat.finite_singularHomology_tensor X Y ℤₘ ℤₘ k
    let e := (piSuccHomologyIso X n k).trans (homologyTensorIso X Y k).symm
    exact .equiv e.toLinearEquiv.symm

private theorem finrank_finProductHomology_succ (X : TopCat.{0})
    [∀ k, Module.Free ℤ ((H k).obj X)] [∀ k, Module.Finite ℤ ((H k).obj X)] (n k : ℕ) :
    Module.finrank ℤ ((H k).obj (TopCat.of (Fin (n + 1) → X))) =
      ∑ i ∈ Finset.antidiagonal k, Module.finrank ℤ ((H i.1).obj X) *
        Module.finrank ℤ ((H i.2).obj (TopCat.of (Fin n → X))) := by
  let := free_finProductHomology X n
  let := finite_finProductHomology X n
  let Y := TopCat.of (Fin n → X)
  let e := (piSuccHomologyIso X n k).trans (homologyTensorIso X Y k).symm
  exact e.toLinearEquiv.finrank_eq.trans (TopCat.finrank_singularHomology_tensor X Y ℤₘ ℤₘ k)

private def sphereHomologyComparison (k : ℕ) :
    (H k).obj (TopCat.of (OnePoint ℂ)) ≅ (H k).obj (TopCat.sphere 2) :=
  (H k).mapIso (TopCat.isoOfHomeo (OnePoint.homeomorphSphere.trans
    (sphereHomeomorphTopCatSphere (n := 2) (show Module.finrank ℝ Vec3 = 2 + 1 by simp))))

private def circleHomologyComparison (k : ℕ) :
    (H k).obj (TopCat.of Circle) ≅ (H k).obj (TopCat.sphere 1) :=
  (H k).mapIso sphereOneIsoCircleUnlifted.symm

private instance (k : ℕ) : Module.Free ℤ ((H k).obj (TopCat.of (OnePoint ℂ))) :=
  .of_equiv (sphereHomologyComparison k).toLinearEquiv.symm

private instance (k : ℕ) : Module.Finite ℤ ((H k).obj (TopCat.of (OnePoint ℂ))) :=
  .equiv (sphereHomologyComparison k).toLinearEquiv.symm

private instance (k : ℕ) : Module.Free ℤ ((H k).obj (TopCat.of Circle)) :=
  .of_equiv (circleHomologyComparison k).toLinearEquiv.symm

private instance (k : ℕ) : Module.Finite ℤ ((H k).obj (TopCat.of Circle)) :=
  .equiv (circleHomologyComparison k).toLinearEquiv.symm

private theorem finrank_sphere (k : ℕ) :
    Module.finrank ℤ ((H k).obj (TopCat.of (OnePoint ℂ))) =
      (if k = 2 then 1 else 0) + if k = 0 then 1 else 0 := by
  rw [(sphereHomologyComparison k).toLinearEquiv.finrank_eq]
  simp

private theorem finrank_circle (k : ℕ) :
    Module.finrank ℤ ((H k).obj (TopCat.of Circle)) =
      (if k = 1 then 1 else 0) + if k = 0 then 1 else 0 := by
  rw [(circleHomologyComparison k).toLinearEquiv.finrank_eq]
  simp

private theorem antidiagonalOne : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide

private theorem antidiagonalTwo :
    Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide

set_option maxHeartbeats 600000 in
private theorem finrank_ambient (n : ℕ) :
    Module.finrank ℤ ((H 0).obj (A n)) = 1 ∧
    Module.finrank ℤ ((H 1).obj (A n)) = 0 ∧
    Module.finrank ℤ ((H 2).obj (A n)) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩
    · rw [finrank_finProductHomology_succ (TopCat.of (OnePoint ℂ))]
      simp [finrank_sphere, ih.1]
    · rw [finrank_finProductHomology_succ (TopCat.of (OnePoint ℂ)), antidiagonalOne]
      simp [finrank_sphere, ih.2.1]
    · rw [finrank_finProductHomology_succ (TopCat.of (OnePoint ℂ)), antidiagonalTwo]
      simp [finrank_sphere, ih.1, ih.2.2]

set_option maxHeartbeats 600000 in
private theorem finrank_torus (n : ℕ) :
    Module.finrank ℤ ((H 0).obj (T n)) = 1 ∧ Module.finrank ℤ ((H 1).obj (T n)) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [finrank_finProductHomology_succ (TopCat.of Circle)]
      simp [finrank_circle, ih.1]
    · rw [finrank_finProductHomology_succ (TopCat.of Circle), antidiagonalOne]
      simp [finrank_circle, ih.1, ih.2]

private def torusHomologyIso (n k : ℕ) :
    (H k).obj (T n) ≅ (H k).obj (equatorTorusPair n).snd :=
  (H k).mapIso (TopCat.isoOfHomeo (equatorTorusHomeomorph n))

private theorem torus_inclusion_map_zero (n : ℕ) :
    (H 2).map (equatorTorusPair n).map = 0 := by
  let f : (equatorTorusPair n).snd ⟶ TopCat.of (Fin n → ℂ) :=
    TopCat.ofHom ⟨fun p i ↦ ((equatorTorusHomeomorph n).symm p i : ℂ),
      continuous_pi fun i ↦ continuous_subtype_val.comp
        ((continuous_apply i).comp (equatorTorusHomeomorph n).symm.continuous)⟩
  let g : TopCat.of (Fin n → ℂ) ⟶ (equatorTorusPair n).fst :=
    TopCat.ofHom ⟨fun p i ↦ (p i : OnePoint ℂ),
      continuous_pi fun i ↦ OnePoint.continuous_coe.comp (continuous_apply i)⟩
  have h : f ≫ g = (equatorTorusPair n).map := by
    ext p
    change equatorTorusInclusion n ((equatorTorusHomeomorph n).symm p) = p.val
    simpa only [coe_equatorTorusHomeomorph_apply] using
      congrArg Subtype.val ((equatorTorusHomeomorph n).apply_symm_apply p)
  rw [← h, Functor.map_comp]
  have hzero := isZero_singularHomologyFunctor_of_contractibleSpace ℤₘ
    (TopCat.of (Fin n → ℂ)) (n := 2) (by decide)
  rw [hzero.eq_of_tgt ((H 2).map f) 0, zero_comp]

private theorem ambientFree (n k : ℕ) : Module.Free ℤ ((H k).obj (A n)) :=
  free_finProductHomology (TopCat.of (OnePoint ℂ)) n k

private theorem ambientFinite (n k : ℕ) : Module.Finite ℤ ((H k).obj (A n)) :=
  finite_finProductHomology (TopCat.of (OnePoint ℂ)) n k

private theorem torusFree (n k : ℕ) : Module.Free ℤ ((H k).obj (equatorTorusPair n).snd) := by
  let := free_finProductHomology (TopCat.of Circle) n k
  exact .of_equiv (torusHomologyIso n k).toLinearEquiv

private theorem torusFinite (n k : ℕ) : Module.Finite ℤ ((H k).obj (equatorTorusPair n).snd) := by
  let := finite_finProductHomology (TopCat.of Circle) n k
  exact .equiv (torusHomologyIso n k).toLinearEquiv

private abbrev torusSequence (n : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk _ _ ((equatorTorusPair n).singularHomologyπ_comp_singularHomologyδ
    ℤₘ 2 1 (by decide))

private theorem torusShortExact (n : ℕ) : (torusSequence n).ShortExact := by
  let P := equatorTorusPair n
  apply ShortComplex.ShortExact.mk' (P.singularHomology_exact_relative ℤₘ 2 1 (by decide))
  · exact (P.singularHomology_exact_space ℤₘ 2).mono_g (torus_inclusion_map_zero n)
  · let := ambientFree n 1
    let := ambientFinite n 1
    have : Subsingleton ((H 1).obj (A n)) := Module.finrank_zero_iff.1 (finrank_ambient n).2.1
    have hzero := ModuleCat.isZero_of_subsingleton ((H 1).obj (A n))
    exact (P.singularHomology_exact_subspace ℤₘ 2 1 (by decide)).epi_f (hzero.eq_of_tgt _ _)

/-- The second integral relative homology of the product torus. -/
abbrev EquatorTorusH₂ (n : ℕ) := ↥((equatorTorusPair n).singularHomology ℤₘ 2)

private instance (n : ℕ) : Module.Free ℤ (EquatorTorusH₂ n) := by
  let _ : Module.Free ℤ (torusSequence n).X₁ := ambientFree n 2
  let _ : Module.Free ℤ (torusSequence n).X₃ := torusFree n 1
  exact ModuleCat.free_shortExact (torusShortExact n)

private instance (n : ℕ) : Module.Finite ℤ (EquatorTorusH₂ n) := by
  let _ : Module.Free ℤ (torusSequence n).X₁ := ambientFree n 2
  let _ : Module.Free ℤ (torusSequence n).X₃ := torusFree n 1
  let _ : Module.Finite ℤ (torusSequence n).X₁ := ambientFinite n 2
  let _ : Module.Finite ℤ (torusSequence n).X₃ := torusFinite n 1
  apply Module.rank_lt_aleph0_iff.1
  change Module.rank ℤ (torusSequence n).X₂ < _
  rw [ModuleCat.free_shortExact_rank_add (torusShortExact n)]
  exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℤ _) (Module.rank_lt_aleph0 ℤ _)

/-- There are two independent relative degree-two classes for each sphere factor. -/
theorem finrank_equatorTorusH₂ (n : ℕ) : Module.finrank ℤ (EquatorTorusH₂ n) = n + n := by
  let _ : Module.Free ℤ (torusSequence n).X₁ := ambientFree n 2
  let _ : Module.Free ℤ (torusSequence n).X₃ := torusFree n 1
  let _ : Module.Finite ℤ (torusSequence n).X₁ := ambientFinite n 2
  let _ : Module.Finite ℤ (torusSequence n).X₃ := torusFinite n 1
  exact ModuleCat.free_shortExact_finrank_add (torusShortExact n) (finrank_ambient n).2.2
    ((torusHomologyIso n 1).toLinearEquiv.finrank_eq.symm.trans (finrank_torus n).2)

/-- The hemisphere class of the chosen factor. The complementary coordinates are
fixed at the unit point of each circle. -/
def hemisphereClass {n : ℕ} (v : Fin n × Bool) : EquatorTorusH₂ n :=
  TopPair.singularHomologyMap (equatorTorusFactor 1 v.1) ℤₘ 2 (EquatorDisc.standard v.2 1).relClass

/-- The hemisphere coordinate obtained by a factor projection and a pole intersection. -/
def torusHemisphereDegree {n : ℕ} (v : Fin n × Bool) :
    (equatorTorusPair n).singularHomology ℤₘ 2 ⟶ ℤₘ :=
  TopPair.singularHomologyMap (equatorTorusProjection v.1) ℤₘ 2 ≫ hemisphereDegree v.2

/-- The hemisphere coordinates are dual to the classes of the inserted hemispheres. -/
theorem torusHemisphereDegree_hemisphereClass {n : ℕ} (v w : Fin n × Bool) :
    torusHemisphereDegree w (hemisphereClass v) = if w = v then 1 else 0 := by
  unfold torusHemisphereDegree hemisphereClass
  rw [ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply
    (TopPair.singularHomologyMap (equatorTorusFactor 1 v.1) ℤₘ 2),
    ← TopPair.singularHomologyMap_comp]
  by_cases h : w.1 = v.1
  · have hid : equatorTorusFactor 1 v.1 ≫ equatorTorusProjection w.1 = 𝟙 equatorSpherePair := by
      apply TopPair.hom_ext_of_fst
      ext x
      simp [h]
    rw [hid, TopPair.singularHomologyMap_id, ConcreteCategory.id_apply,
      EquatorDisc.hemisphereDegree_standard]
    simp [Prod.ext_iff, h]
  · let f := equatorTorusFactor 1 v.1 ≫ equatorTorusProjection w.1
    let q : equatorSpherePair.snd :=
      ⟨equatorTorusInclusion n 1 w.1, ⟨1, rfl⟩⟩
    have hz : TopPair.singularHomologyMap f ℤₘ 2 = 0 := by
      apply TopPair.singularHomologyMap_eq_zero_of_fac f ℤₘ (TopCat.ofHom (.const _ q))
      ext x
      have hproj := equatorTorusProjection_apply w.1 (TopPair.Hom.fst (equatorTorusFactor 1 v.1) x)
      have hfactor := equatorTorusFactor_apply 1 v.1 w.1 x
      rw [ite_eq_right h] at hfactor
      exact (hproj.trans hfactor).symm
    have hne : w ≠ v := fun e ↦ h (congrArg Prod.fst e)
    rw [show equatorTorusFactor 1 v.1 ≫ equatorTorusProjection w.1 = f from rfl, hz]
    simp [hne]

private def torusDegrees {n : ℕ} : EquatorTorusH₂ n →ₗ[ℤ] ((Fin n × Bool) → ℤ) :=
  LinearMap.pi fun w ↦ (torusHemisphereDegree w).hom

private theorem torusDegrees_surjective (n : ℕ) : Function.Surjective (torusDegrees (n := n)) := by
  intro a
  refine ⟨∑ v, a v • hemisphereClass v, ?_⟩
  funext w
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  change (∑ v, a v • torusHemisphereDegree w (hemisphereClass v)) = _
  rw [Finset.sum_eq_single w]
  · erw [torusHemisphereDegree_hemisphereClass, ite_eq_left rfl]
    exact smul_eq_mul (a w) (1 : ℤ) |>.trans (mul_one (a w))
  · intro v _ hv
    erw [torusHemisphereDegree_hemisphereClass, ite_eq_right (Ne.symm hv)]
    exact smul_zero _
  · simp

/-- The integral relative homology coordinates, indexed by factor and hemisphere. -/
def equatorTorusHomologyCoordinates (n : ℕ) :
    EquatorTorusH₂ n ≃ₗ[ℤ] ((Fin n × Bool) → ℤ) := by
  have hs := torusDegrees_surjective n
  let e := LinearEquiv.ofFinrankEq (R := ℤ) (EquatorTorusH₂ n) ((Fin n × Bool) → ℤ) (by
    simp [finrank_equatorTorusH₂, Nat.mul_two])
  have hinj := Module.End.injective_of_surjective ℤ _ (f := torusDegrees.comp e.symm.toLinearMap)
    (hs.comp e.symm.surjective)
  refine LinearEquiv.ofBijective torusDegrees ⟨fun x y hxy ↦ e.injective (hinj ?_), hs⟩
  simpa using hxy

/-- An entry of the relative coordinate vector is the corresponding pole-intersection degree. -/
@[simp] theorem equatorTorusHomologyCoordinates_apply {n : ℕ} (a : EquatorTorusH₂ n)
    (v : Fin n × Bool) : equatorTorusHomologyCoordinates n a v = torusHemisphereDegree v a := by
  unfold equatorTorusHomologyCoordinates torusDegrees
  rfl

/-- A basis of the relative homology of the product equator, indexed by factor and hemisphere. -/
def equatorTorusHemisphereBasis (n : ℕ) : Module.Basis (Fin n × Bool) ℤ (EquatorTorusH₂ n) :=
  (Pi.basisFun ℤ (Fin n × Bool)).map (equatorTorusHomologyCoordinates n).symm

/-- Each basis vector is the class of the indicated explicit hemisphere. -/
@[simp] theorem equatorTorusHemisphereBasis_apply {n : ℕ} (v : Fin n × Bool) :
    equatorTorusHemisphereBasis n v = hemisphereClass v := by
  apply (equatorTorusHomologyCoordinates n).injective
  funext w
  rw [equatorTorusHemisphereBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    LinearEquiv.apply_symm_apply, equatorTorusHomologyCoordinates_apply,
    torusHemisphereDegree_hemisphereClass]
  simp [Pi.single_apply]

/-- The two hemisphere degrees determine a relative class of a single sphere. -/
theorem hemisphereDegree_ext {a b : ↥(equatorSpherePair.singularHomology ℤₘ 2)}
    (h : ∀ c, hemisphereDegree c a = hemisphereDegree c b) : a = b := by
  let F := equatorTorusFactor (n := 1) 1 0
  let P := equatorTorusProjection (n := 1) 0
  have hFP : F ≫ P = 𝟙 equatorSpherePair := by
    apply TopPair.hom_ext_of_fst
    ext x
    simp [F, P]
  have hleft (x : ↥(equatorSpherePair.singularHomology ℤₘ 2)) :
      TopPair.singularHomologyMap P ℤₘ 2 (TopPair.singularHomologyMap F ℤₘ 2 x) = x := by
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hFP,
      TopPair.singularHomologyMap_id, ConcreteCategory.id_apply]
  apply (Function.LeftInverse.injective hleft)
  apply (equatorTorusHomologyCoordinates 1).injective
  funext w
  rcases w with ⟨i, c⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [equatorTorusHomologyCoordinates_apply, equatorTorusHomologyCoordinates_apply]
  unfold torusHemisphereDegree
  change hemisphereDegree c (TopPair.singularHomologyMap P ℤₘ 2
    (TopPair.singularHomologyMap F ℤₘ 2 a)) = hemisphereDegree c
      (TopPair.singularHomologyMap P ℤₘ 2 (TopPair.singularHomologyMap F ℤₘ 2 b))
  rw [hleft, hleft]
  exact h c

/-- The relative class of a sphere is the sum of its two hemisphere degrees times the
corresponding standard classes. -/
theorem eq_hemisphereDegree_zsmul_standard (a : ↥(equatorSpherePair.singularHomology ℤₘ 2)) :
    a = hemisphereDegree false a • (EquatorDisc.standard false 1).relClass +
      hemisphereDegree true a • (EquatorDisc.standard true 1).relClass := by
  apply hemisphereDegree_ext
  intro c
  rw [map_add, map_zsmul, map_zsmul]
  cases c <;> erw [EquatorDisc.hemisphereDegree_standard, EquatorDisc.hemisphereDegree_standard] <;>
    simp

private abbrev roundHomeomorphHom :
    TopCat.of (OnePoint ℂ) ⟶ TopCat.of UnitSphere :=
  TopCat.ofHom (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere))

private theorem constant_homology_map (p : UnitSphere) :
    (H 2).map (TopCat.ofHom (ContinuousMap.const (OnePoint ℂ) p)) = 0 := by
  let f : TopCat.of (OnePoint ℂ) ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (.const _ PUnit.unit)
  let g : TopCat.of PUnit.{1} ⟶ TopCat.of UnitSphere := TopCat.ofHom (.const _ p)
  change (H 2).map (f ≫ g) = _
  rw [Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_contractibleSpace ℤₘ
    (TopCat.of PUnit.{1}) (n := 2) (by decide)
  rw [hz.eq_of_tgt ((H 2).map f) 0, zero_comp]

/-- Either hemisphere coordinate of an absolute sphere class is its signed sphere degree. -/
theorem hemisphereDegree_absolute (b : Bool)
    (a : IntegralSecondHomology (OnePoint ℂ)) :
    hemisphereDegree b (equatorSpherePair.singularHomologyπ ℤₘ 2 a) =
      sphereTwoHomologyIso.hom
        (ContinuousMap.singularHomologyMap ℤ 2 (OnePoint.homeomorphSphere :
          C(OnePoint ℂ, UnitSphere)) a) := by
  let f := TopPair.Hom.fst (hemisphereDiagonalMap b)
  let fst : TopCat.of (UnitSphere × UnitSphere) ⟶ TopCat.of UnitSphere :=
    TopCat.ofHom ContinuousMap.fst
  let snd : TopCat.of (UnitSphere × UnitSphere) ⟶ TopCat.of UnitSphere :=
    TopCat.ofHom ContinuousMap.snd
  have hf : f = TopCat.ofHom (roundSpherePair (.const _ (hemispherePole b)) (.id _)) := by
    dsimp only [f, hemisphereDiagonalMap]
    erw [TopPair.ofSubsetMap_fst]
  have hfst : f ≫ fst = TopCat.ofHom
      (ContinuousMap.const (OnePoint ℂ) (OnePoint.homeomorphSphere (hemispherePole b))) := by
    rw [hf]
    rfl
  have hsnd : f ≫ snd = roundHomeomorphHom := by rw [hf]; rfl
  have he : equatorSpherePair.singularHomologyπ ℤₘ 2 ≫ hemisphereDegree b =
      (H 2).map roundHomeomorphHom ≫ sphereTwoHomologyIso.hom := by
    unfold hemisphereDegree
    rw [← Category.assoc, ← TopPair.singularHomologyπ_naturality, Category.assoc,
      singularHomologyπ_comp_diagonalRelativeDegree, diagonalAmbientDegree_def,
      ← Category.assoc, Preadditive.comp_add]
    change ((H 2).map f ≫ (H 2).map fst + (H 2).map f ≫ (H 2).map snd) ≫
      sphereTwoHomologyIso.hom = _
    rw [← Functor.map_comp, ← Functor.map_comp, hfst, hsnd, constant_homology_map, zero_add]
  exact ConcreteCategory.congr_hom he a

end JainFirst
