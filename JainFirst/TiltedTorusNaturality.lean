module

public import JainFirst.TiltedTorusRotations
public import JainFirst.TiltedTorusTransport
public import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import all JainFirst.BackgroundBrane
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair
import all Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# Rotation transport with an unchanged ambient background

Independent rotations are homotopic to the identity, so they fix every ambient singular
cohomology class. The background lift therefore moves to the rotated support over the
same background. The actual fixed-`J₀` evaluation fibres correspond under rotation.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix Set TauCeti WithLp
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.TiltedTorus

set_option backward.isDefEq.respectTransparency false

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The sphere rotation action is continuous jointly in the rotation and the point. -/
theorem continuous_sphereRotation :
    Continuous (fun p : SO₃ × UnitSphere ↦ sphereRotation p.1 p.2) := by
  apply continuous_induced_rng.2
  change Continuous (fun p : SO₃ × UnitSphere ↦ (sphereRotation p.1 p.2 : Vec3))
  have h : (fun p : SO₃ × UnitSphere ↦ (sphereRotation p.1 p.2 : Vec3)) =
      fun p ↦ toLp 2 ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (p.2 : Vec3)) := by
    funext p
    exact ofLp_injective (p := 2) (sphereRotation_coordinates p.1 p.2)
  rw [h]
  fun_prop

/-- The identity rotation acts identically on the finite sphere product. -/
theorem productRotation_one {D : Type} [Fintype D] (p : D → UnitSphere) :
    productRotation (fun _ : D ↦ (1 : SO₃)) p = p := by
  funext i
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [show productRotation (fun _ : D ↦ (1 : SO₃)) p i = sphereRotation 1 (p i) from rfl,
    sphereRotation_coordinates]
  simp

/-- Independent sphere rotations are homotopic to the identity. -/
def rotationHomotopy {D : Type} [Fintype D] (g : D → SO₃) :
    TopCat.Homotopy (𝟙 (TopCat.of (D → UnitSphere)))
      (TopCat.ofHom ⟨productRotation g, (productRotation g).continuous⟩) := by
  classical
  letI : PathConnectedSpace SO₃ :=
    Matrix.instPathConnectedSpaceSpecialOrthogonalGroup
  let γi (i : D) : Path (1 : SO₃) (g i) :=
    (PathConnectedSpace.joined (1 : SO₃) (g i)).somePath
  let γ : Path (fun _ : D ↦ (1 : SO₃)) g :=
    { toFun := fun t i ↦ γi i t
      continuous_toFun := continuous_pi fun i ↦ (γi i).continuous
      source' := funext fun i ↦ (γi i).source
      target' := funext fun i ↦ (γi i).target }
  exact
    { toFun := fun p ↦ productRotation (γ p.1) p.2
      continuous_toFun := continuous_pi fun i ↦ continuous_sphereRotation.comp
        (((continuous_apply i).comp (γ.continuous.comp continuous_fst)).prodMk
          ((continuous_apply i).comp continuous_snd))
      map_zero_left := fun p ↦ by rw [γ.source]; exact productRotation_one p
      map_one_left := fun p ↦ by rw [γ.target]; rfl }

/-- The inverse of an independent rotation is also homotopic to the identity. -/
def inverseRotationHomotopy {D : Type} [Fintype D] (g : D → SO₃) :
    TopCat.Homotopy
      (TopCat.ofHom ⟨(productRotation g).symm, (productRotation g).symm.continuous⟩)
      (𝟙 (TopCat.of (D → UnitSphere))) where
  toFun p := rotationHomotopy g (p.1, (productRotation g).symm p.2)
  continuous_toFun := (rotationHomotopy g).continuous.comp
    (continuous_fst.prodMk ((productRotation g).symm.continuous.comp continuous_snd))
  map_zero_left p := (rotationHomotopy g).map_zero_left ((productRotation g).symm p)
  map_one_left p := ((rotationHomotopy g).map_one_left ((productRotation g).symm p)).trans
    ((productRotation g).apply_symm_apply p)

/-- Rotating the ambient product fixes every degree-two singular background class. -/
theorem pullback_rotation_background {D : Type} [Fintype D] (g : D → SO₃)
    (A : ModuleCat.{0} ℤ) (χ : CohomologyTwo A (TopCat.of (D → UnitSphere))) :
    TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨productRotation g, (productRotation g).continuous⟩) 2 χ = χ := by
  have h := (rotationHomotopy g).congr_singularCohomologyMap (ModuleCat.of ℤ ℤ) ℤ A 2
  rw [TopCat.singularCohomologyMap_id] at h
  exact (ConcreteCategory.congr_hom h χ).symm

/-- Pullback by the inverse rotation also fixes the same ambient background. -/
theorem pullback_inverseRotation_background {D : Type} [Fintype D] (g : D → SO₃)
    (A : ModuleCat.{0} ℤ) (χ : CohomologyTwo A (TopCat.of (D → UnitSphere))) :
    TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨(productRotation g).symm, (productRotation g).symm.continuous⟩) 2 χ =
      χ := by
  have h := (inverseRotationHomotopy g).congr_singularCohomologyMap
    (ModuleCat.of ℤ ℤ) ℤ A 2
  rw [TopCat.singularCohomologyMap_id] at h
  exact ConcreteCategory.congr_hom h χ

/-- The image support under the product rotation. -/
def movedSupport {D : Type} [Fintype D] (g : D → SO₃) (L : Set (D → UnitSphere)) :
    Set (D → UnitSphere) := productRotation g '' L

/-- A rotation maps a support into its image support. -/
theorem mapsTo_rotation {D : Type} [Fintype D] (g : D → SO₃)
    (L : Set (D → UnitSphere)) : MapsTo (productRotation g) L (movedSupport g L) :=
  fun p hp ↦ ⟨p, hp, rfl⟩

/-- The inverse rotation maps the moved support back into the original support. -/
theorem mapsTo_inverseRotation {D : Type} [Fintype D] (g : D → SO₃)
    (L : Set (D → UnitSphere)) : MapsTo (productRotation g).symm (movedSupport g L) L := by
  rintro _ ⟨p, hp, rfl⟩
  simpa using hp

/-- A brane lift transports to the moved support over the identical ambient background. -/
def rotatedLift {D : Type} [Fintype D] (g : D → SO₃) (L : Set (D → UnitSphere))
    {A : ModuleCat.{0} ℤ} {χ : CohomologyTwo A (TopCat.of (D → UnitSphere))}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L) A χ) :
    BackgroundBrane (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) (movedSupport g L))
      A χ := by
  let β' := Floer.TiltedTorus.transportLift (productRotation g) (mapsTo_inverseRotation g L) β
  have h := pullback_inverseRotation_background g A χ
  have h' : TopCat.singularCohomologyMap
      (TopPair.Hom.fst (Floer.TiltedTorus.pairMap (productRotation g).symm
        (mapsTo_inverseRotation g L))) 2 χ = χ := by
    simpa only [Floer.TiltedTorus.pairMap, TopPair.ofSubsetMap_fst, TopPair.fst,
      TopPair.ofSubset, TopPair.of, MorphismProperty.Arrow.mk] using h
  exact ⟨β'.val, β'.property.trans h'⟩

/-- The moved lift assigns exactly the original weight to the moved relative class. -/
theorem evaluate_rotatedLift {D : Type} [Fintype D] (g : D → SO₃)
    (L : Set (D → UnitSphere)) {A : ModuleCat.{0} ℤ}
    {χ : CohomologyTwo A (TopCat.of (D → UnitSphere))}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L) A χ)
    (B : DiscClass L) :
    (rotatedLift g L β).evaluate
      (Floer.TiltedTorus.classMap (productRotation g) (mapsTo_rotation g L) B) =
      β.evaluate B := by
  exact Floer.TiltedTorus.evaluate_transportLift (productRotation g) (mapsTo_rotation g L)
    (mapsTo_inverseRotation g L) β B

/-- Independent rotations identify the actual fixed-`J₀` evaluation fibres on the moved support. -/
def rotatedEvaluationFiberEquiv {D : Type} [Fintype D] (g : D → SO₃)
    (L : Set (D → UnitSphere)) (B : DiscClass L) (p : L) :
    DiscEvaluationFiber (potentialProductStructure D) B p ≃
      DiscEvaluationFiber (potentialProductStructure D)
        (Floer.TiltedTorus.classMap (productRotation g) (mapsTo_rotation g L) B)
        (⟨productRotation g p.val, mapsTo_rotation g L p.property⟩ : movedSupport g L) := by
  have e := Floer.TiltedTorus.evaluationFiberEquiv (productRotation g)
    (mapsTo_rotation g L) (mapsTo_inverseRotation g L) (potentialProductStructure D) (B := B) rfl p
    (⟨productRotation g p.val, mapsTo_rotation g L p.property⟩ : movedSupport g L) rfl
  rw [pullback_productRotation_J₀] at e
  exact e

/-- Consequently the fixed-`J₀` evaluation count is unchanged, without extra regularity inputs. -/
theorem card_rotatedEvaluationFiber {D : Type} [Fintype D] (g : D → SO₃)
    (L : Set (D → UnitSphere)) (B : DiscClass L) (p : L) :
    Nat.card (DiscEvaluationFiber (potentialProductStructure D) B p) =
      Nat.card (DiscEvaluationFiber (potentialProductStructure D)
        (Floer.TiltedTorus.classMap (productRotation g) (mapsTo_rotation g L) B)
        (⟨productRotation g p.val, mapsTo_rotation g L p.property⟩ : movedSupport g L)) :=
  Nat.card_congr (rotatedEvaluationFiberEquiv g L B p)

/-- The relative Maslov function transported with the rotated boundary support. -/
def rotatedMaslov {D : Type} [Fintype D] (g : D → SO₃) (L : Set (D → UnitSphere))
    (μ : DiscClass L → ℤ) (B : DiscClass (movedSupport g L)) : ℤ :=
  μ (Floer.TiltedTorus.classMap (productRotation g).symm (mapsTo_inverseRotation g L) B)

/-- The transported index agrees on corresponding relative classes. -/
theorem rotatedMaslov_classMap {D : Type} [Fintype D] (g : D → SO₃)
    (L : Set (D → UnitSphere)) (μ : DiscClass L → ℤ) (B : DiscClass L) :
    rotatedMaslov g L μ (Floer.TiltedTorus.classMap (productRotation g)
      (mapsTo_rotation g L) B) = μ B := by
  unfold rotatedMaslov
  rw [Floer.TiltedTorus.classMap_symm]

/-- Rotation identifies the full Maslov-two evaluation fibres at the fixed structure `J₀`. -/
def rotatedMaslovTwoFiberEquiv {D : Type} [Fintype D] (g : D → SO₃)
    (L : Set (D → UnitSphere)) (μ : DiscClass L → ℤ) (p : L) :
    MaslovTwoEvaluationFiber (potentialProductStructure D) μ p ≃
      MaslovTwoEvaluationFiber (potentialProductStructure D) (rotatedMaslov g L μ)
        (⟨productRotation g p.val, mapsTo_rotation g L p.property⟩ : movedSupport g L) := by
  let e : {B : DiscClass L // μ B = 2} ≃
      {B : DiscClass (movedSupport g L) // rotatedMaslov g L μ B = 2} :=
    (Floer.TiltedTorus.classEquiv (productRotation g) (mapsTo_rotation g L)
      (mapsTo_inverseRotation g L)).toEquiv.subtypeEquiv (fun B ↦ by
        change μ B = 2 ↔ rotatedMaslov g L μ
          (Floer.TiltedTorus.classMap (productRotation g) (mapsTo_rotation g L) B) = 2
        rw [rotatedMaslov_classMap])
  exact Equiv.sigmaCongr e fun B ↦ rotatedEvaluationFiberEquiv g L B.val p

/-- Finiteness of Maslov-two evaluation is preserved by the rotation correspondence. -/
theorem finite_rotatedMaslovFiber {D : Type} [Fintype D] (g : D → SO₃)
    (L : Set (D → UnitSphere)) (μ : DiscClass L → ℤ) (p : L)
    [Finite (MaslovTwoEvaluationFiber (potentialProductStructure D) μ p)] :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure D) (rotatedMaslov g L μ)
      (⟨productRotation g p.val, mapsTo_rotation g L p.property⟩ : movedSupport g L)) :=
  Finite.of_equiv _ (rotatedMaslovTwoFiberEquiv g L μ p)

/-- The actual fixed-`J₀` weighted potential is invariant under rotation of all brane data.
The only finiteness premises are those in the definition of the two displayed potentials. -/
theorem rotated_discPotential {D : Type} [Fintype D] (g : D → SO₃)
    (L : Set (D → UnitSphere)) {k : Type} [Field k]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of (D → UnitSphere))}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L)
      (ModuleCat.of ℤ (Additive kˣ)) χ) (μ : DiscClass L → ℤ) (p : L)
    [Finite (MaslovTwoEvaluationFiber (potentialProductStructure D) μ p)]
    [Finite (MaslovTwoEvaluationFiber (potentialProductStructure D) (rotatedMaslov g L μ)
      (⟨productRotation g p.val, mapsTo_rotation g L p.property⟩ : movedSupport g L))] :
    discPotential (potentialProductStructure D) β μ p =
      discPotential (potentialProductStructure D) (rotatedLift g L β) (rotatedMaslov g L μ)
        (⟨productRotation g p.val, mapsTo_rotation g L p.property⟩ : movedSupport g L) := by
  let e := rotatedMaslovTwoFiberEquiv g L μ p
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber (potentialProductStructure D) μ p)
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber (potentialProductStructure D)
    (rotatedMaslov g L μ)
    (⟨productRotation g p.val, mapsTo_rotation g L p.property⟩ : movedSupport g L))
  apply Fintype.sum_equiv e
  intro u
  congr 2
  exact (evaluate_rotatedLift g L β u.1.val).symm

end JainFirst.TiltedTorus
