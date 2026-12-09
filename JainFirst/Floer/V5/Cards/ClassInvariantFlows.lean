module

public import JainFirst.Floer.V5.TreedDisks
public import JainFirst.Floer.Cards.ClassInvariant2Comparison
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.RelativeEvaluation
import all JainFirst.Floer.Cards.ClassInvariant2Comparison
import all JainFirst.Floer.Cards.ClassInvariant2Chains
import all JainFirst.Floer.StripClass
import all JainFirst.StripRelativeClassSquare

/-!
# Classes of compactified Morse paths

An endpoint-preserving change of parameter preserves the labelled flow class. The proof
pushes forward the corresponding equality in the labelled cone of the interval, whose
boundary map is injective. Translation of an autonomous trajectory induces the usual
fractional-linear change of its compactification parameter.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Convexity Function Metric Set TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped BigOperators ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V5

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ

private theorem map_simplexChain {Y Z : TopCat.{0}} (q : Y ⟶ Z) {n : ℕ}
    (s : C(StdSimplex ℝ (Fin (n + 1)), Y)) :
    (SSet.chainComplexMap (TopCat.toSSet.map q) Zₘ).f n (simplexChain s) =
      simplexChain (q.hom.comp s) :=
  chainComplexMap_squareSimplexChain q s

private def pathClass {Y O : Type} [TopologicalSpace Y] (A : O → Set Y) (a b : O)
    (p : C(ChordInterval, Y)) (h : ∀ t, p t ∈ A a ∩ A b) :
    PolygonClass (TopCat.of Y) A :=
  PolygonClass.ofChains (X := TopCat.of Y) A 0
    (PolygonClass.side (X := TopCat.of Y) A b 1 (simplexChain
      ((⟨fun t ↦ ⟨p t, (h t).2⟩, p.continuous.subtype_mk _⟩ :
        C(ChordInterval, A b)).comp orientedEdge)) -
      PolygonClass.side (X := TopCat.of Y) A a 1 (simplexChain
        ((⟨fun t ↦ ⟨p t, (h t).1⟩, p.continuous.subtype_mk _⟩ :
          C(ChordInterval, A a)).comp orientedEdge)))

private theorem pathClass_boundary {Y O : Type} [TopologicalSpace Y]
    (A : O → Set Y) (a b : O) (p : C(ChordInterval, Y))
    (h : ∀ t, p t ∈ A a ∩ A b) :
    PolygonClass.boundary (X := TopCat.of Y) A (pathClass A a b p h) =
      inlX (labelledInclusion (TopCat.of Y) A) 0 1 rfl
        (PolygonClass.side (X := TopCat.of Y) A b 0
          (simplexChain (ContinuousMap.const _ (⟨p 1, (h 1).2⟩ : A b)) -
            simplexChain (ContinuousMap.const _ (⟨p 0, (h 0).2⟩ : A b))) -
          PolygonClass.side (X := TopCat.of Y) A a 0
          (simplexChain (ContinuousMap.const _ (⟨p 1, (h 1).1⟩ : A a)) -
            simplexChain (ContinuousMap.const _ (⟨p 0, (h 0).1⟩ : A a)))) := by
  let pa : C(ChordInterval, A a) :=
    ⟨fun t ↦ ⟨p t, (h t).1⟩, p.continuous.subtype_mk _⟩
  let pb : C(ChordInterval, A b) :=
    ⟨fun t ↦ ⟨p t, (h t).2⟩, p.continuous.subtype_mk _⟩
  have hia : (labelledInclusion (TopCat.of Y) A).f 1
      (PolygonClass.side (X := TopCat.of Y) A a 1 (simplexChain (pa.comp orientedEdge))) =
        simplexChain (p.comp orientedEdge) := inclusion_side_simplex (Y := Y) A a pa
  have hib : (labelledInclusion (TopCat.of Y) A).f 1
      (PolygonClass.side (X := TopCat.of Y) A b 1 (simplexChain (pb.comp orientedEdge))) =
        simplexChain (p.comp orientedEdge) := inclusion_side_simplex (Y := Y) A b pb
  have hda := side_d (Y := Y) A a (simplexChain (pa.comp orientedEdge))
  have hdb := side_d (Y := Y) A b (simplexChain (pb.comp orientedEdge))
  rw [pathClass, PolygonClass.boundary_ofChains, map_zero]
  change inrX (labelledInclusion (TopCat.of Y) A) 1
    (0 - (labelledInclusion (TopCat.of Y) A).f 1
      (PolygonClass.side (X := TopCat.of Y) A b 1 (simplexChain (pb.comp orientedEdge)) -
        PolygonClass.side (X := TopCat.of Y) A a 1 (simplexChain (pa.comp orientedEdge)))) +
    inlX (labelledInclusion (TopCat.of Y) A) 0 1 rfl
    ((labelledChains (TopCat.of Y) A).d 1 0
      (PolygonClass.side (X := TopCat.of Y) A b 1 (simplexChain (pb.comp orientedEdge)) -
        PolygonClass.side (X := TopCat.of Y) A a 1 (simplexChain (pa.comp orientedEdge)))) = _
  simp only [map_sub, map_zero, hib, hia, hdb, hda, d_simplexChain_path]
  simp only [sub_self, zero_add]
  rfl

private theorem pathClass_reparam {Y O : Type} [TopologicalSpace Y]
    (A : O → Set Y) (a b : O) (p : C(ChordInterval, Y))
    (h : ∀ t, p t ∈ A a ∩ A b) (r : C(ChordInterval, ChordInterval))
    (h₀ : r 0 = 0) (h₁ : r 1 = 1) :
    pathClass A a b (p.comp r) (fun t ↦ h (r t)) = pathClass A a b p h := by
  let B : Fin 2 → Set ChordInterval := fun _ ↦ univ
  let hr (t : ChordInterval) : r t ∈ B 0 ∩ B 1 := ⟨mem_univ _, mem_univ _⟩
  let hi (t : ChordInterval) : t ∈ B 0 ∩ B 1 := ⟨mem_univ _, mem_univ _⟩
  have : ContractibleSpace ChordInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have heq : pathClass B 0 1 r hr = pathClass B 0 1 (ContinuousMap.id _) hi := by
    apply @polygonClass_boundary_injective_of_contractibleSpace (Fin 2) inferInstance
      (TopCat.of ChordInterval) ‹ContractibleSpace ChordInterval› B
      (fun _ ↦ (Homeomorph.Set.univ _).contractibleSpace)
    simp only [pathClass_boundary]
    simp only [ContinuousMap.id_apply, h₀, h₁]
  let label : Fin 2 → O := fun i ↦ if i = 0 then a else b
  have hp : ∀ i, MapsTo (TopCat.ofHom p) (B i) (A (label i)) := by
    intro i t _
    fin_cases i
    · exact (h t).1
    · exact (h t).2
  have hpush (s : C(ChordInterval, ChordInterval)) :
      PolygonClass.map (X := TopCat.of ChordInterval) (Y := TopCat.of Y)
          B A (TopCat.ofHom p) label hp
          (pathClass B 0 1 s (fun t ↦ ⟨mem_univ _, mem_univ _⟩)) =
        pathClass A a b (p.comp s) (fun t ↦ h (s t)) := by
    rw [pathClass, PolygonClass.map_ofChains, map_zero, map_sub,
      PolygonClass.labelledMap_side B A (TopCat.ofHom p) label hp 1 1,
      PolygonClass.labelledMap_side B A (TopCat.ofHom p) label hp 0 1,
      map_simplexChain (PolygonClass.labelRestriction B A (TopCat.ofHom p) label hp 1),
      map_simplexChain (PolygonClass.labelRestriction B A (TopCat.ofHom p) label hp 0)]
    rfl
  have push := congrArg
    (PolygonClass.map (X := TopCat.of ChordInterval) (Y := TopCat.of Y)
      B A (TopCat.ofHom p) label hp) heq
  rw [hpush, hpush] at push
  exact push

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E}

omit [Fintype V] in
/-- Every continuous endpoint-preserving reparametrization preserves the full flow class,
including its two separately decorated side chains. -/
theorem flowClass_eq_of_reparametrization (X Y : Option V2.Label)
    (p : C(ChordInterval, Dart E → UnitSphere))
    (h : ∀ t, p t ∈ decoratedLabels G g X ∩ decoratedLabels G g Y)
    (r : C(ChordInterval, ChordInterval)) (h₀ : r 0 = 0) (h₁ : r 1 = 1) :
    flowClass X Y (p.comp r) (fun t ↦ h (r t)) = flowClass X Y p h :=
  pathClass_reparam (decoratedLabels G g) X Y p h r h₀ h₁

private theorem translationDenominator_pos (a : ℝ) (t : ChordInterval) :
    0 < 1 - (t : ℝ) + Real.exp a * (t : ℝ) := by
  have hc := Real.exp_pos a
  by_cases ht : (t : ℝ) = 0
  · simp [ht]
  · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have := mul_pos hc hpos
    linarith [t.property.2]

private def translationParameter (a : ℝ) : C(ChordInterval, ChordInterval) :=
  ⟨fun t ↦ ⟨Real.exp a * (t : ℝ) / (1 - (t : ℝ) + Real.exp a * (t : ℝ)),
    div_nonneg (mul_nonneg (Real.exp_pos a).le t.property.1)
      (translationDenominator_pos a t).le,
    (div_le_one (translationDenominator_pos a t)).mpr (by linarith [t.property.2])⟩,
    ((continuous_const.mul continuous_subtype_val).div
      ((continuous_const.sub continuous_subtype_val).add
        (continuous_const.mul continuous_subtype_val))
      (fun t ↦ ne_of_gt (translationDenominator_pos a t))).subtype_mk _⟩

private theorem translationParameter_zero (a : ℝ) : translationParameter a 0 = 0 := by
  apply Subtype.ext
  simp [translationParameter]

private theorem translationParameter_one (a : ℝ) : translationParameter a 1 = 1 := by
  apply Subtype.ext
  simp [translationParameter, ne_of_gt (Real.exp_pos a)]

private theorem translationParameter_interior (a : ℝ) {t : ChordInterval}
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (translationParameter a t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · exact div_pos (mul_pos (Real.exp_pos a) ht.1) (translationDenominator_pos a t)
  · exact (div_lt_one (translationDenominator_pos a t)).mpr (by linarith [ht.2])

private theorem log_translationParameter (a : ℝ) {t : ChordInterval}
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    Real.log ((translationParameter a t : ℝ) / (1 - (translationParameter a t : ℝ))) =
      Real.log ((t : ℝ) / (1 - (t : ℝ))) + a := by
  have hd := ne_of_gt (translationDenominator_pos a t)
  have hsub : 1 - (t : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
  have heq : (translationParameter a t : ℝ) / (1 - (translationParameter a t : ℝ)) =
      Real.exp a * ((t : ℝ) / (1 - (t : ℝ))) := by
    dsimp [translationParameter]
    field_simp [hd, hsub]
    ring
  rw [heq, Real.log_mul (ne_of_gt (Real.exp_pos a))
    (ne_of_gt (div_pos ht.1 (sub_pos.mpr ht.2))), Real.log_exp, add_comm]

/-- The compactification of a pure native trajectory lies on both decorated supports. -/
theorem purePath_mem (D : HybridFloerGeometry G g)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E))
    (X Y : Option V2.Label) (x z : D.Generators X Y)
    (u : {u : PureMap (V := V) (E := E) X Y // IsPureSolution D φ F X Y x z u}) :
    ∀ t, u.val.path t ∈ decoratedLabels G g X ∩ decoratedLabels G g Y := by
  have h := u.property
  dsimp only [IsPureSolution] at h
  exact h.2.2.2.1

/-- Translation of an autonomous pure Morse solution preserves its full decorated class.
The trajectories and their compactifications satisfy the actual V5 native equations. -/
theorem flowClass_eq_of_pure_translation (D : HybridFloerGeometry G g)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E))
    (X Y : Option V2.Label) (x z : D.Generators X Y)
    (u v : {u : PureMap (V := V) (E := E) X Y // IsPureSolution D φ F X Y x z u})
    (h : ∃ a : ℝ, ∀ s, u.val.trajectory s = v.val.trajectory (s + a)) :
    flowClass X Y u.val.path (purePath_mem D φ F X Y x z u) =
      flowClass X Y v.val.path (purePath_mem D φ F X Y x z v) := by
  obtain ⟨a, ha⟩ := h
  rcases u.property with ⟨_, _, _, hu, hu₀, hu₁, hut, _⟩
  rcases v.property with ⟨_, _, _, hv, hv₀, hv₁, hvt, _⟩
  have hpath : u.val.path = v.val.path.comp (translationParameter a) := by
    apply ContinuousMap.ext
    intro t
    by_cases ht₀ : t = 0
    · subst t
      simpa only [ContinuousMap.comp_apply, translationParameter_zero] using hu₀.trans hv₀.symm
    by_cases ht₁ : t = 1
    · subst t
      simpa only [ContinuousMap.comp_apply, translationParameter_one] using hu₁.trans hv₁.symm
    have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne t.property.1 (Ne.symm (Subtype.coe_ne_coe.mpr ht₀)),
        lt_of_le_of_ne t.property.2 (Subtype.coe_ne_coe.mpr ht₁)⟩
    rw [hut t ht, ContinuousMap.comp_apply, hvt _ (translationParameter_interior a ht),
      log_translationParameter a ht, ha]
  simpa only [← hpath] using
    flowClass_eq_of_reparametrization X Y v.val.path hv (translationParameter a)
      (translationParameter_zero a) (translationParameter_one a)

end JainFirst.Floer.V5
