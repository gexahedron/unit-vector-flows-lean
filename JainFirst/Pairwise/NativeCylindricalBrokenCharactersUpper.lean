module

public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersTrace
public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersBackground
public import JainFirst.Pairwise.NativeCylindricalGraphMaps
public import JainFirst.Pairwise.NativeGraphCylinder
import all JainFirst.Pairwise.NativeGraphCoefficientTopology
import all JainFirst.Pairwise.NativeCylindricalTraceCharacters

/-!
# The original upper cylindrical character and common graph background

The selected edge uses the geometric half-Maslov character of its complete
trace. Every remaining edge uses the original integral stage character in
its original coordinates. Their absolute restrictions are proved to be
the pullback of the original full-dart graph background, so the upper
relative character gives an actual brane over that SAME background.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeCylindricalBroken.Characters

open GraphTrace NativeCylindricalReindex NativeCylindricalGraph

set_option autoImplicit false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "H₂" => Functor.obj (singularHomologyFunctor _ 2) Zₘ

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

abbrev CylindricalTarget := CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)

/-- Forget only the planar coordinate and assemble every original dart. -/
def originalFullProjection : C(CylindricalTarget edge, GraphCoefficients.Ambient E) :=
  (assembleC edge).comp ⟨fun z ↦ (z.1.2, z.2), by fun_prop⟩

/-- The literal full-dart cylinder map preserves its planar coordinate. -/
def originalCylinderAssembly : C(CylindricalTarget edge, GraphCoefficients.Cylinder E) :=
  ⟨fun z ↦ (z.1.1, originalFullProjection edge z), by fun_prop⟩

@[simp] theorem originalFullProjection_selected_false (z : CylindricalTarget edge) :
    originalFullProjection edge z (edge, false) = z.1.2.1 :=
  assemble_selected_false edge _

@[simp] theorem originalFullProjection_selected_true (z : CylindricalTarget edge) :
    originalFullProjection edge z (edge, true) = z.1.2.2 :=
  assemble_selected_true edge _

@[simp] theorem originalFullProjection_remaining (z : CylindricalTarget edge)
    (f : E) (hf : f ≠ edge) (b : Bool) :
    originalFullProjection edge z (f, b) = z.2 ⟨(f, b), hf⟩ :=
  assemble_remaining edge _ f hf b

/-- One fixed background, before the test curve, strip or broken limit is chosen. -/
def commonBackground : CohomologyTwo (ModuleCat.of ℤ (E → ℤ))
    (TopCat.of (CylindricalTarget edge)) :=
  TopCat.singularCohomologyMap (TopCat.ofHom (originalFullProjection edge)) 2
    (GraphCoefficients.background (E := E))

/-- The complete original integral sphere character in the edge-first ambient. -/
def cylindricalAmbientDegrees : (H₂).obj (TopCat.of (CylindricalTarget edge)) ⟶
    ModuleCat.of ℤ (E → ℤ) :=
  (H₂).map (TopCat.ofHom (originalFullProjection edge)) ≫ GraphCoefficients.ambientDegrees

theorem commonBackground_kronecker :
    (TopCat.of (CylindricalTarget edge)).singularKronecker ℤ 2 (commonBackground edge) =
      cylindricalAmbientDegrees edge := by
  rw [commonBackground, TopCat.singularKronecker_naturality]
  rw [GraphCoefficients.background, IntegralCoefficients.ambientBackground_kronecker]
  rfl

variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (s : Finset E)

abbrev actualUpperPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (CylindricalTarget edge))
    (cobordismFixedBoundaryUpper hR (remainingStage edge s))

/-- Projection to the complete selected-edge trace, with its original label. -/
def upperTraceProjection : actualUpperPair edge hR s ⟶ cylindricalTracePair hR :=
  TopPair.ofSubsetMap (TopCat.ofHom ContinuousMap.fst) (fun _ hz ↦ hz.1)

omit [Fintype E] in
@[simp] theorem upperTraceProjection_fst :
    TopPair.Hom.fst (upperTraceProjection edge hR s) =
      TopCat.ofHom (ContinuousMap.fst : C(CylindricalTarget edge, ℂ × (UnitSphere × UnitSphere))) := by
  dsimp only [upperTraceProjection]
  erw [TopPair.ofSubsetMap_fst]

omit edge in
private def originalStageAnchor : GraphCoefficients.Ambient E :=
  GraphCoefficients.stageAssembly s (fun _ ↦ (NativeTorusWeights.nativePole false, 1, 1))

omit edge [Fintype E] [DecidableEq E] in
private theorem originalStageAnchor_mem : originalStageAnchor s ∈ edgeStage s :=
  GraphCoefficients.stageAssembly_mem s _

/-- Retain every original remaining coordinate and fill only the omitted
selected pair by a fixed point of its original stage. Its selected component
is discarded by the remaining-edge character below. -/
def upperRemainingAssembly : C(CylindricalTarget edge, GraphCoefficients.Ambient E) :=
  let anchor := GraphCoefficients.stageAssembly s
    (fun _ ↦ (NativeTorusWeights.nativePole false, 1, 1))
  (assembleC edge).comp
    ⟨fun z ↦ ((anchor (edge, false), anchor (edge, true)), z.2), by fun_prop⟩

theorem upperRemainingAssembly_mem (z : CylindricalTarget edge)
    (hz : z ∈ cobordismFixedBoundaryUpper hR (remainingStage edge s)) :
    upperRemainingAssembly edge s z ∈ edgeStage s := by
  intro f
  by_cases hf : f = edge
  · subst f
    have ha := originalStageAnchor_mem s edge
    dsimp only [originalStageAnchor] at ha
    by_cases he : edge ∈ s
    · simpa only [he, ite_true, upperRemainingAssembly, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, assembleC, assemble_selected_false, assemble_selected_true] using ha
    · rw [ite_eq_right he] at ha ⊢
      intro b
      cases b
      · simpa only [upperRemainingAssembly, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          assembleC, assemble_selected_false] using ha false
      · simpa only [upperRemainingAssembly, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          assembleC, assemble_selected_true] using ha true
  · have hr := hz.2 f hf
    simpa only [upperRemainingAssembly, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      assembleC, assemble_remaining edge _ f hf] using hr

/-- The actual map to the original graph stage used only on unselected edges. -/
def upperRemainingPair : actualUpperPair edge hR s ⟶ GraphCoefficients.stagePair s :=
  TopPair.ofSubsetMap (TopCat.ofHom (upperRemainingAssembly edge s))
    (fun z hz ↦ upperRemainingAssembly_mem edge hR s z hz)

@[simp] theorem upperRemainingPair_fst :
    TopPair.Hom.fst (upperRemainingPair edge hR s) =
      TopCat.ofHom (upperRemainingAssembly edge s) := by
  dsimp only [upperRemainingPair]
  erw [TopPair.ofSubsetMap_fst]

/-- Original selected trace degree and original remaining stage degrees,
assembled before choosing a field or a circulation. -/
def actualUpperDegrees : (actualUpperPair edge hR s).singularHomology Zₘ 2 ⟶
    ModuleCat.of ℤ (E → ℤ) := by
  let traceLinear : ↥((cylindricalTracePair hR).singularHomology Zₘ 2) →ₗ[ℤ] ℤ :=
    { toFun := cylindricalTraceHalfMaslov hR hsmall
      map_add' := (cylindricalTraceHalfMaslov hR hsmall).map_add
      map_smul' z B := by
        simpa only [Int.cast_id, RingHom.id_apply] using
          map_intCast_smul (cylindricalTraceHalfMaslov hR hsmall) ℤ ℤ z B }
  exact ModuleCat.ofHom (LinearMap.pi fun f ↦ if f = edge then
    traceLinear.comp
      (TopPair.singularHomologyMap (upperTraceProjection edge hR s) Zₘ 2).hom
    else (LinearMap.proj f).comp ((GraphCoefficients.stageDegrees s).hom.comp
      (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2).hom))

@[simp] theorem actualUpperDegrees_selected
    (B : ↥((actualUpperPair edge hR s).singularHomology Zₘ 2)) :
    actualUpperDegrees edge hR hsmall s B edge = cylindricalTraceHalfMaslov hR hsmall
      (TopPair.singularHomologyMap (upperTraceProjection edge hR s) Zₘ 2 B) := by
  simp [actualUpperDegrees]

theorem actualUpperDegrees_remaining
    (B : ↥((actualUpperPair edge hR s).singularHomology Zₘ 2))
    (f : E) (hf : f ≠ edge) :
    actualUpperDegrees edge hR hsmall s B f = GraphCoefficients.stageDegrees s
      (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B) f := by
  simp [actualUpperDegrees, hf]

omit hR hsmall s in
private theorem originalFullProjection_selected_degree
    (a : IntegralSecondHomology (CylindricalTarget edge)) (b : Bool) :
    GraphCoefficients.dartDegree (edge, b)
      ((H₂).map (TopCat.ofHom (originalFullProjection edge)) a) =
      traceSphereDegree (if b then 1 else 0)
        ((H₂).map (TopCat.ofHom (ContinuousMap.fst :
          C(CylindricalTarget edge, ℂ × (UnitSphere × UnitSphere)))) a) := by
  change (((H₂).map (TopCat.ofHom (originalFullProjection edge)) ≫
    (H₂).map (TopCat.ofHom (ContinuousMap.eval (edge, b)))) ≫ sphereTwoHomologyIso.hom) a =
    (((H₂).map (TopCat.ofHom (ContinuousMap.fst :
      C(CylindricalTarget edge, ℂ × (UnitSphere × UnitSphere)))) ≫
      (H₂).map (TopCat.ofHom (traceSphereCoordinate (if b then 1 else 0)))) ≫
      sphereTwoHomologyIso.hom) a
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  have hm : TopCat.ofHom (originalFullProjection edge) ≫
      TopCat.ofHom (ContinuousMap.eval (edge, b)) =
      TopCat.ofHom (ContinuousMap.fst : C(CylindricalTarget edge, ℂ × (UnitSphere × UnitSphere))) ≫
        TopCat.ofHom (traceSphereCoordinate (if b then 1 else 0)) := by
    apply TopCat.ext
    intro z
    cases b
    · exact originalFullProjection_selected_false edge z
    · exact originalFullProjection_selected_true edge z
  rw [hm]

omit hR hsmall in
private theorem upperRemainingAssembly_degree
    (a : IntegralSecondHomology (CylindricalTarget edge))
    (f : E) (hf : f ≠ edge) (b : Bool) :
    GraphCoefficients.dartDegree (f, b)
      ((H₂).map (TopCat.ofHom (upperRemainingAssembly edge s)) a) =
      GraphCoefficients.dartDegree (f, b)
        ((H₂).map (TopCat.ofHom (originalFullProjection edge)) a) := by
  change (((H₂).map (TopCat.ofHom (upperRemainingAssembly edge s)) ≫
    (H₂).map (TopCat.ofHom (ContinuousMap.eval (f, b)))) ≫ sphereTwoHomologyIso.hom) a =
    (((H₂).map (TopCat.ofHom (originalFullProjection edge)) ≫
      (H₂).map (TopCat.ofHom (ContinuousMap.eval (f, b)))) ≫ sphereTwoHomologyIso.hom) a
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  have hm : TopCat.ofHom (upperRemainingAssembly edge s) ≫
      TopCat.ofHom (ContinuousMap.eval (f, b)) =
      TopCat.ofHom (originalFullProjection edge) ≫ TopCat.ofHom (ContinuousMap.eval (f, b)) := by
    apply TopCat.ext
    intro z
    exact (assemble_remaining edge _ f hf b).trans
      (originalFullProjection_remaining edge z f hf b).symm
  rw [hm]

/-- The ACTUAL upper character and the original graph background agree
on every absolute class, in every original integer edge component. -/
theorem actualUpperDegrees_absolute :
    (actualUpperPair edge hR s).singularHomologyπ Zₘ 2 ≫
      actualUpperDegrees edge hR hsmall s = cylindricalAmbientDegrees edge := by
  ext a f
  by_cases hf : f = edge
  · subst f
    rw [ModuleCat.comp_apply, actualUpperDegrees_selected]
    have hπ := ConcreteCategory.congr_hom
      (TopPair.singularHomologyπ_naturality (upperTraceProjection edge hR s) Zₘ 2) a
    simp only [ConcreteCategory.comp_apply] at hπ
    erw [← hπ, traceHalfMaslov_absolute, traceAmbientDegree_apply]
    change _ = GraphCoefficients.ambientDegrees
      ((H₂).map (TopCat.ofHom (originalFullProjection edge)) a) edge
    erw [GraphCoefficients.ambientDegrees_apply, originalFullProjection_selected_degree edge a false,
      originalFullProjection_selected_degree edge a true, upperTraceProjection_fst]
    rfl
  · rw [ModuleCat.comp_apply, actualUpperDegrees_remaining edge hR hsmall s _ f hf]
    have hπ := ConcreteCategory.congr_hom
      (TopPair.singularHomologyπ_naturality (upperRemainingPair edge hR s) Zₘ 2) a
    simp only [ConcreteCategory.comp_apply] at hπ
    erw [← hπ]
    have ha := congrFun (ConcreteCategory.congr_hom
      (GraphCoefficients.stageDegrees_absolute s)
      ((H₂).map (TopPair.Hom.fst (upperRemainingPair edge hR s)) a)) f
    change GraphCoefficients.stageDegrees s
      ((GraphCoefficients.stagePair s).singularHomologyπ Zₘ 2
        ((H₂).map (TopPair.Hom.fst (upperRemainingPair edge hR s)) a)) f = _ at ha
    erw [ha]
    change GraphCoefficients.ambientDegrees
      ((H₂).map (TopPair.Hom.fst (upperRemainingPair edge hR s)) a) f =
      GraphCoefficients.ambientDegrees ((H₂).map (TopCat.ofHom (originalFullProjection edge)) a) f
    erw [upperRemainingPair_fst, GraphCoefficients.ambientDegrees_apply,
      GraphCoefficients.ambientDegrees_apply, upperRemainingAssembly_degree edge s a f hf false,
      upperRemainingAssembly_degree edge s a f hf true]

/-- The original complete upper character is realized by a relative lift
over the SAME graph background used by the transported lower cylinder. -/
def actualUpperBrane : BackgroundBrane (actualUpperPair edge hR s)
    (ModuleCat.of ℤ (E → ℤ)) (commonBackground edge) :=
  backgroundBraneOfCharacter (actualUpperPair edge hR s) (ModuleCat.of ℤ (E → ℤ))
    (cylindricalAmbient_homologyOne_zero (RemainingDart edge))
    (commonBackground edge) (actualUpperDegrees edge hR hsmall s)
    ((actualUpperDegrees_absolute edge hR hsmall s).trans (commonBackground_kronecker edge).symm)

theorem actualUpperBrane_evaluate
    (B : ↥((actualUpperPair edge hR s).singularHomology Zₘ 2)) :
    (actualUpperBrane edge hR hsmall s).evaluate B = actualUpperDegrees edge hR hsmall s B :=
  backgroundBraneOfCharacter_evaluate (actualUpperPair edge hR s) (ModuleCat.of ℤ (E → ℤ))
    (cylindricalAmbient_homologyOne_zero (RemainingDart edge))
    (commonBackground edge) (actualUpperDegrees edge hR hsmall s)
    ((actualUpperDegrees_absolute edge hR hsmall s).trans (commonBackground_kronecker edge).symm) B

end JainFirst.Pairwise.NativeCylindricalBroken.Characters

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperDegrees_absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperDegrees_absolute

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperBrane_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperBrane_evaluate
