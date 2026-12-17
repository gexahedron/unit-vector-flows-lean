module

public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersUpper
public import JainFirst.Pairwise.NativeImageCylinderCoefficients
public import JainFirst.Floer.Cards.PolygonMapDisc
import all JainFirst.BackgroundBraneCore
import all JainFirst.RelativeEvaluationCore
import all JainFirst.Floer.Cards.PolygonMapCore

/-!
# One original labelled evaluation throughout the cylindrical comparison

The lower coefficient label is the WHOLE cylinder over the original moved
vertex condition. Pull back its already constructed image-cylinder brane
through the literal full-dart assembly. The upper brane has the original
trace and remaining-stage character over that same graph background.
Choose one labelled evaluation of those two lifts. Every planar test curve
uses its restriction by the identity map and inclusion of the lower label.
The named weight uses the original inverse-circulation convention.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped BigOperators

namespace JainFirst.Pairwise.NativeCylindricalBroken.Characters

open Floer GraphTrace NativeCylindricalReindex NativeCylindricalGraph CoefficientTransport

set_option autoImplicit false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

private theorem polygonClass_map_absolute {ι κ : Type} {X Y : TopCat.{0}}
    (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) :
    PolygonClass.absolute L ≫ PolygonClass.map L A f label hf =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).map f ≫
        PolygonClass.absolute A := by
  have h : inr (labelledInclusion X L) ≫ PolygonClass.mapComplex L A f label hf =
      SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ ≫ inr (labelledInclusion Y A) := by
    unfold PolygonClass.mapComplex
    exact inr_mapArrowHom _ _ _ _
  change _ = homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ) 2 ≫
    PolygonClass.absolute A
  unfold PolygonClass.absolute PolygonClass.map
  rw [Category.assoc, ← homologyι_naturality, ← Category.assoc,
    ← homologyMap_comp, h, homologyMap_comp, Category.assoc]

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (h : GraphCoefficients.Ambient E ≃ₜ GraphCoefficients.Ambient E)
  (H : ContinuousMap.Homotopic (ContinuousMap.id (GraphCoefficients.Ambient E))
    (h : C(GraphCoefficients.Ambient E, GraphCoefficients.Ambient E)))

/-- The single lower coefficient label is independent of every test curve. -/
def commonLowerLabel : Set (CylindricalTarget edge) :=
  originalFullProjection edge ⁻¹' (h '' G.vertexConstraint)

abbrev commonLowerPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (CylindricalTarget edge)) (commonLowerLabel G edge h)

/-- Assemble the unchanged planar coordinate and all original darts into
the ORIGINAL moved lower-cylinder pair. -/
def commonLowerAssembly : commonLowerPair G edge h ⟶ GraphCoefficients.imageCylinderPair G h :=
  TopPair.ofSubsetMap (TopCat.ofHom (originalCylinderAssembly edge)) (fun _ hz ↦ hz)

@[simp] theorem commonLowerAssembly_fst :
    TopPair.Hom.fst (commonLowerAssembly G edge h) =
      TopCat.ofHom (originalCylinderAssembly edge) := by
  dsimp only [commonLowerAssembly]
  erw [TopPair.ofSubsetMap_fst]

/-- The lower cylinder's pulled-back background is exactly the same fixed
full-dart graph background used by the upper trace lift. -/
theorem commonLowerAssembly_background :
    TopCat.singularCohomologyMap (TopPair.Hom.fst (commonLowerAssembly G edge h)) 2
      (GraphCoefficients.cylinderBackground (E := E)) = commonBackground edge := by
  rw [commonLowerAssembly_fst, GraphCoefficients.cylinderBackground]
  erw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
  rfl

/-- This is the pullback of the already fixed lower image-cylinder lift,
not an independently chosen lower relative character. -/
def commonLowerBrane : BackgroundBrane (commonLowerPair G edge h)
    (ModuleCat.of ℤ (E → ℤ)) (commonBackground edge) :=
  ⟨((GraphCoefficients.imageCylinderBrane G φ h H).pullback
    (commonLowerAssembly G edge h)).val, by
      exact ((GraphCoefficients.imageCylinderBrane G φ h H).pullback
        (commonLowerAssembly G edge h)).property.trans
          (commonLowerAssembly_background G edge h)⟩

/-- Exact readback of the lower lift to the original graph vertex character,
using the actual cylinder projection and actual inverse image map. -/
theorem commonLowerBrane_evaluate
    (B : ↥((commonLowerPair G edge h).singularHomology Zₘ 2)) :
    (commonLowerBrane G φ edge h H).evaluate B = GraphCoefficients.vertexDegrees G φ
      (TopPair.singularHomologyMap (imagePairIso G.vertexConstraint h).inv Zₘ 2
        (TopPair.singularHomologyMap (GraphCoefficients.imageCylinderProjection G h) Zₘ 2
          (TopPair.singularHomologyMap (commonLowerAssembly G edge h) Zₘ 2 B))) := by
  change ((GraphCoefficients.imageCylinderBrane G φ h H).pullback
    (commonLowerAssembly G edge h)).evaluate B = _
  rw [BackgroundBrane.evaluate_pullback, GraphCoefficients.imageCylinderBrane_evaluate]

variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (s : Finset E)

/-- Two original distinct labels: the whole lower cylinder and the complete
upper trace product. Their identities persist when their supports intersect. -/
def commonLabels : Bool → Set (CylindricalTarget edge) :=
  stripLabels (commonLowerLabel G edge h)
    (cobordismFixedBoundaryUpper hR (remainingStage edge s))

/-- Both original relative lifts lie over the same original graph background. -/
def commonBranes (j : Bool) :
    BackgroundBrane (TopPair.ofSubset (X := TopCat.of (CylindricalTarget edge))
      (commonLabels G edge h hR s j)) (ModuleCat.of ℤ (E → ℤ)) (commonBackground edge) := by
  cases j
  · exact commonLowerBrane G φ edge h H
  · exact actualUpperBrane edge hR hsmall s

/-- One mixed normalization, chosen once before the planar test curve.
It realizes the original lower and upper characters on all closed classes. -/
def cylindricalPolygonDegrees :
    PolygonClass (TopCat.of (CylindricalTarget edge)) (commonLabels G edge h hR s) →ₗ[ℤ]
      (E → ℤ) :=
  PolygonClass.evaluate (X := TopCat.of (CylindricalTarget edge))
    (M := ModuleCat.of ℤ (E → ℤ)) (χ := commonBackground edge)
    (commonLabels G edge h hR s) (commonBranes G φ edge h H hR hsmall s)

/-- Every original absolute class keeps every original integer sphere degree. -/
theorem cylindricalPolygonDegrees_absolute
    (a : IntegralSecondHomology (CylindricalTarget edge)) :
    cylindricalPolygonDegrees G φ edge h H hR hsmall s
      (PolygonClass.absolute (X := TopCat.of (CylindricalTarget edge))
        (commonLabels G edge h hR s) a) = cylindricalAmbientDegrees edge a := by
  rw [cylindricalPolygonDegrees, PolygonClass.evaluate_absolute]
  exact ConcreteCategory.congr_hom (commonBackground_kronecker edge) a

/-- The global evaluation's upper restriction is the genuine complete
trace-plus-original-remaining-stage character. -/
theorem cylindricalPolygonDegrees_upper_disc
    (B : ↥((actualUpperPair edge hR s).singularHomology Zₘ 2)) :
    cylindricalPolygonDegrees G φ edge h H hR hsmall s
      (PolygonClass.disc (X := TopCat.of (CylindricalTarget edge))
        (commonLabels G edge h hR s) true B) = actualUpperDegrees edge hR hsmall s B := by
  rw [cylindricalPolygonDegrees, PolygonClass.evaluate_disc]
  exact actualUpperBrane_evaluate edge hR hsmall s B

/-- The same global evaluation retains the original lower-cylinder primitive. -/
theorem cylindricalPolygonDegrees_lower_disc
    (B : ↥((commonLowerPair G edge h).singularHomology Zₘ 2)) :
    cylindricalPolygonDegrees G φ edge h H hR hsmall s
      (PolygonClass.disc (X := TopCat.of (CylindricalTarget edge))
        (commonLabels G edge h hR s) false B) = GraphCoefficients.vertexDegrees G φ
      (TopPair.singularHomologyMap (imagePairIso G.vertexConstraint h).inv Zₘ 2
        (TopPair.singularHomologyMap (GraphCoefficients.imageCylinderProjection G h) Zₘ 2
          (TopPair.singularHomologyMap (commonLowerAssembly G edge h) Zₘ 2 B))) := by
  rw [cylindricalPolygonDegrees, PolygonClass.evaluate_disc]
  exact commonLowerBrane_evaluate G φ edge h H B

variable (σ : ℝ → ℝ)

abbrev movingLabels : Bool → Set (CylindricalTarget edge) :=
  stripLabels
    (cobordismFixedBoundaryLower σ (compactSupport edge (h '' G.vertexConstraint)))
    (cobordismFixedBoundaryUpper hR (remainingStage edge s))

/-- Every actual moving lower boundary uses that one full lower label. -/
theorem movingLabels_mapsTo (j : Bool) :
    MapsTo (𝟙 (TopCat.of (CylindricalTarget edge)))
      (movingLabels G edge h hR s σ j) (commonLabels G edge h hR s j) := by
  cases j
  · exact fun _ hz ↦ hz.2
  · exact fun _ hz ↦ hz

/-- The actual map of labelled classes only includes the lower support;
its ambient map and both label identities are unchanged. -/
def movingClassMap :
    PolygonClass (TopCat.of (CylindricalTarget edge)) (movingLabels G edge h hR s σ) ⟶
      PolygonClass (TopCat.of (CylindricalTarget edge)) (commonLabels G edge h hR s) :=
  PolygonClass.map (X := TopCat.of (CylindricalTarget edge))
    (Y := TopCat.of (CylindricalTarget edge))
    (movingLabels G edge h hR s σ) (commonLabels G edge h hR s)
    (𝟙 (TopCat.of (CylindricalTarget edge))) id (movingLabels_mapsTo G edge h hR s σ)

/-- Each test curve restricts the SAME global mixed normalization. -/
def movingEvaluation :
    PolygonClass (TopCat.of (CylindricalTarget edge)) (movingLabels G edge h hR s σ) →ₗ[ℤ]
      (E → ℤ) :=
  (cylindricalPolygonDegrees G φ edge h H hR hsmall s).comp
    (movingClassMap G edge h hR s σ).hom

/-- Restriction to every actual test curve retains the original full-dart
sphere background on every absolute class. -/
theorem movingEvaluation_absolute
    (a : IntegralSecondHomology (CylindricalTarget edge)) :
    movingEvaluation G φ edge h H hR hsmall s σ
      (PolygonClass.absolute (X := TopCat.of (CylindricalTarget edge))
        (movingLabels G edge h hR s σ) a) = cylindricalAmbientDegrees edge a := by
  have hm := polygonClass_map_absolute
    (X := TopCat.of (CylindricalTarget edge)) (Y := TopCat.of (CylindricalTarget edge))
    (movingLabels G edge h hR s σ)
    (commonLabels G edge h hR s) (𝟙 (TopCat.of (CylindricalTarget edge))) id
    (movingLabels_mapsTo G edge h hR s σ)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hm
  have ha := ConcreteCategory.congr_hom hm a
  change movingClassMap G edge h hR s σ
    (PolygonClass.absolute (X := TopCat.of (CylindricalTarget edge))
      (movingLabels G edge h hR s σ) a) =
      PolygonClass.absolute (X := TopCat.of (CylindricalTarget edge))
        (commonLabels G edge h hR s) a at ha
  change cylindricalPolygonDegrees G φ edge h H hR hsmall s
    (movingClassMap G edge h hR s σ
      (PolygonClass.absolute (X := TopCat.of (CylindricalTarget edge))
        (movingLabels G edge h hR s σ) a)) = _
  erw [ha, cylindricalPolygonDegrees_absolute]

/-- Exact character readback on every labelled disc after restriction;
this is induced by the actual identity/inclusion map of pairs. -/
theorem movingEvaluation_disc (j : Bool)
    (B : ↥((TopPair.ofSubset (X := TopCat.of (CylindricalTarget edge))
      (movingLabels G edge h hR s σ j)).singularHomology Zₘ 2)) :
    movingEvaluation G φ edge h H hR hsmall s σ
      (PolygonClass.disc (X := TopCat.of (CylindricalTarget edge))
        (movingLabels G edge h hR s σ) j B) =
      (commonBranes G φ edge h H hR hsmall s j).evaluate
        (TopPair.singularHomologyMap
          (PolygonClass.labelPairMap (X := TopCat.of (CylindricalTarget edge))
            (Y := TopCat.of (CylindricalTarget edge))
            (movingLabels G edge h hR s σ) (commonLabels G edge h hR s)
            (𝟙 (TopCat.of (CylindricalTarget edge))) id
            (movingLabels_mapsTo G edge h hR s σ) j) Zₘ 2 B) := by
  have hm := ConcreteCategory.congr_hom
    (PolygonClass.map_disc
      (X := TopCat.of (CylindricalTarget edge)) (Y := TopCat.of (CylindricalTarget edge))
      (movingLabels G edge h hR s σ) (commonLabels G edge h hR s)
      (𝟙 (TopCat.of (CylindricalTarget edge))) id
      (movingLabels_mapsTo G edge h hR s σ) j) B
  change movingClassMap G edge h hR s σ
    (PolygonClass.disc (X := TopCat.of (CylindricalTarget edge))
      (movingLabels G edge h hR s σ) j B) =
    PolygonClass.disc (X := TopCat.of (CylindricalTarget edge))
      (commonLabels G edge h hR s) j
      (TopPair.singularHomologyMap
        (PolygonClass.labelPairMap (X := TopCat.of (CylindricalTarget edge))
          (Y := TopCat.of (CylindricalTarget edge))
          (movingLabels G edge h hR s σ) (commonLabels G edge h hR s)
          (𝟙 (TopCat.of (CylindricalTarget edge))) id
          (movingLabels_mapsTo G edge h hR s σ) j) Zₘ 2 B) at hm
  change cylindricalPolygonDegrees G φ edge h H hR hsmall s
    (movingClassMap G edge h hR s σ
      (PolygonClass.disc (X := TopCat.of (CylindricalTarget edge))
        (movingLabels G edge h hR s σ) j B)) = _
  erw [hm, cylindricalPolygonDegrees, PolygonClass.evaluate_disc]

/-- The moving problem uses the complete original upper trace character,
with no test-curve-dependent replacement or normalization. -/
theorem movingEvaluation_upper_disc
    (B : ↥((actualUpperPair edge hR s).singularHomology Zₘ 2)) :
    movingEvaluation G φ edge h H hR hsmall s σ
      (PolygonClass.disc (X := TopCat.of (CylindricalTarget edge))
        (movingLabels G edge h hR s σ) true B) = actualUpperDegrees edge hR hsmall s B := by
  have hi : PolygonClass.labelPairMap
      (X := TopCat.of (CylindricalTarget edge)) (Y := TopCat.of (CylindricalTarget edge))
      (movingLabels G edge h hR s σ)
      (commonLabels G edge h hR s) (𝟙 (TopCat.of (CylindricalTarget edge))) id
      (movingLabels_mapsTo G edge h hR s σ) true = 𝟙 (actualUpperPair edge hR s) := by
    change TopPair.ofSubsetMap (𝟙 (TopCat.of (CylindricalTarget edge))) _ = _
    exact TopPair.ofSubsetMap_id _
  erw [movingEvaluation_disc, hi, TopPair.singularHomologyMap_id]
  exact actualUpperBrane_evaluate edge hR hsmall s B

/-- The manuscript's original inverse-circulation sign is fixed here. -/
def movingExponent :
    PolygonClass (TopCat.of (CylindricalTarget edge)) (movingLabels G edge h hR s σ) →ₗ[ℤ]
      (E → ℤ) :=
  -movingEvaluation G φ edge h H hR hsmall s σ

variable {K : Type} [Field K]

omit G φ edge h H hR hsmall s σ in
/-- The original circulation character on the original integer edge lattice. -/
def circulationCharacter (f : E → Kˣ) : Multiplicative (E → ℤ) →* Kˣ where
  toFun n := stripWeight f (Multiplicative.toAdd n)
  map_one' := by simp [stripWeight]
  map_mul' n m := by simp [stripWeight, zpow_add, Finset.prod_mul_distrib]

/-- The named original cylindrical weight: one common evaluation, the
original transported lower and trace upper characters, and the original f. -/
def movingWeight (f : E → Kˣ)
    (a : PolygonClass (TopCat.of (CylindricalTarget edge)) (movingLabels G edge h hR s σ)) : Kˣ :=
  circulationCharacter f (Multiplicative.ofAdd
    (movingExponent G φ edge h H hR hsmall s σ a))

theorem movingWeight_eq (f : E → Kˣ)
    (a : PolygonClass (TopCat.of (CylindricalTarget edge)) (movingLabels G edge h hR s σ)) :
    movingWeight G φ edge h H hR hsmall s σ f a =
      ∏ e, f e ^ (-(movingEvaluation G φ edge h H hR hsmall s σ a e)) := rfl

end JainFirst.Pairwise.NativeCylindricalBroken.Characters

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalPolygonDegrees_upper_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalPolygonDegrees_upper_disc

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalPolygonDegrees_lower_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalPolygonDegrees_lower_disc
