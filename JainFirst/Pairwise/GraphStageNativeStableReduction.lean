module

public import JainFirst.Pairwise.GraphStageNativeStableArea
public import JainFirst.Pairwise.GraphStageNativeFibre

/-!
# No nodes in the original stable stage tree of actual Maslov two

The original total determinant winding now supplies the original physical
energy threshold. The already proved tame sphere/disc gaps and actual
stability inequalities therefore eliminate every node, retaining the
original root map, mark, full class, and evaluation. In the round case that
same root has the entire physical hemisphere normal form. No Gromov
extraction or analytic compactification is a premise or a conclusion.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeGraphStage

open Floer Floer.V4 GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

section Tame

variable {J : SmoothAlmostComplexStructure (sphereProductModel (Dart E))
  (Dart E → UnitSphere)}

/-- No sphere, including a constant sphere ghost, occurs in an original
tame stable tree whose original total determinant Maslov is at most two. -/
theorem stable_maslov_le_two_no_sphere (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc (edgeStage s) J)
    (hμ : mixedStageDiscMaslov G φ (some s) T.val.relClass ≤ 2) :
    ∀ v u, T.val.component v ≠ .sphere u := by
  apply graphStageStable_no_sphere s hJ T
  rw [tree_energy_eq_pi_mul_maslov G φ]
  have hm : (mixedStageDiscMaslov G φ (some s) T.val.relClass : ℝ) ≤ 2 := by
    exact_mod_cast hμ
  nlinarith [Real.pi_pos]

/-- Actual determinant Maslov two leaves no nodes in the existing
stable one-marked tree for any tame target structure. -/
theorem stable_maslov_two_nodes_zero (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc (edgeStage s) J)
    (hμ : mixedStageDiscMaslov G φ (some s) T.val.relClass = 2) :
    T.val.nodes = 0 :=
  graphStageStable_nodes_eq_zero s hJ T
    ((tree_maslov_two_iff_energy_two_pi G φ s T.val).1 hμ)

/-- The surviving root, original mark, full integral class, and original
evaluation are retained, and the same root has actual Maslov two. -/
theorem stable_maslov_two_single_disc (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc (edgeStage s) J)
    (hμ : mixedStageDiscMaslov G φ (some s) T.val.relClass = 2) :
    ∃ (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J) (w : Circle),
      T.val.component 0 = .disc u ∧
      mixedStageDiscMaslov G φ (some s) u.val.relClass = 2 ∧
      T.val.relClass = u.val.relClass ∧
      (T.val.mark : OnePoint ℂ) = ((w : ℂ) : OnePoint ℂ) ∧
      T.val.eval = u.val.eval w := by
  obtain ⟨u, w, hu, _, hc, hw, hev⟩ := graphStageStable_single_disc s hJ T
    ((tree_maslov_two_iff_energy_two_pi G φ s T.val).1 hμ)
  exact ⟨u, w, hu, hc ▸ hμ, hc, hw, hev⟩

/-- The same original root and mark give an original marked-disc
representative in the tree's unchanged full integral relative class. -/
theorem stable_maslov_two_marked_representative (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc (edgeStage s) J)
    (hμ : mixedStageDiscMaslov G φ (some s) T.val.relClass = 2) :
    ∃ r : MarkedDisc J 1 T.val.relClass,
      T.val.component 0 = .disc r.map ∧
      (((r.mark 0 : ℂ)) : OnePoint ℂ) = T.val.mark ∧
      r.map.val.eval (r.mark 0) = T.val.eval := by
  obtain ⟨u, w, hu, _, hc, hw, hev⟩ := stable_maslov_two_single_disc G φ s hJ T hμ
  let r : MarkedDisc J 1 T.val.relClass :=
    { map := u
      class_eq := hc.symm
      mark := ⟨fun _ ↦ w, fun _ _ _ ↦ Subsingleton.elim _ _⟩ }
  exact ⟨r, hu, hw.symm, hev.symm⟩

/-- Every original stable Maslov-two tree supplies an element of the
existing actual-Maslov-two evaluation fibre with its exact original full
class and original evaluation. -/
theorem stable_maslov_two_original_fibre (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc (edgeStage s) J)
    (hμ : mixedStageDiscMaslov G φ (some s) T.val.relClass = 2) :
    ∃ u : MaslovTwoEvaluationFiber J (mixedStageDiscMaslov G φ (some s)) T.val.eval,
      u.1.val = T.val.relClass := by
  obtain ⟨r, _, _, hev⟩ := stable_maslov_two_marked_representative G φ s hJ T hμ
  exact ⟨⟨⟨T.val.relClass, hμ⟩, Quotient.mk _ r, hev⟩, rfl⟩

end Tame

/-- The original full class of an actual-Maslov-two round stable tree
is one literal inactive hemisphere at its original evaluation point. -/
theorem stable_maslov_two_round_class (s : Finset E)
    (T : StableMarkedDisc (edgeStage s) (potentialProductStructure (Dart E)))
    (hμ : mixedStageDiscMaslov G φ (some s) T.val.relClass = 2) :
    ∃ (e : E) (he : e ∉ s) (b k : Bool),
      T.val.relClass = graphStageDiscClass s e he b k T.val.eval :=
  graphStageStable_round_hemisphere_class s T
    ((tree_maslov_two_iff_energy_two_pi G φ s T.val).1 hμ)

/-- The entire original root map of an actual-Maslov-two round stable
tree is its literal Blaschke hemisphere, with the same stable evaluation
as the constant complementary coordinates. -/
theorem stable_maslov_two_round_normalForm (s : Finset E)
    (T : StableMarkedDisc (edgeStage s) (potentialProductStructure (Dart E)))
    (hμ : mixedStageDiscMaslov G φ (some s) T.val.relClass = 2) :
    ∃ (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
        (potentialProductStructure (Dart E)))
      (e : E) (he : e ∉ s) (b k : Bool) (c : Circle) (a : Complex.UnitDisc),
      T.val.component 0 = .disc u ∧
      T.val.relClass = graphStageDiscClass s e he b k T.val.eval ∧
      EqOn u.val
        (fun z ↦ Function.update T.val.eval.val (e,b)
          (OnePoint.homeomorphSphere ((EquatorDisc.standard k c) (blaschkeFactor (a : ℂ) z))))
        closedDisc :=
  graphStageStable_round_normalForm s T
    ((tree_maslov_two_iff_energy_two_pi G φ s T.val).1 hμ)

end JainFirst.Pairwise.NativeGraphStage
