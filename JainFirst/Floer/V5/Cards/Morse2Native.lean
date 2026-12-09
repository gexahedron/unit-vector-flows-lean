module

public import JainFirst.Floer.V5.Cards.Morse2Grading
public import JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5.Counts
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5_1.Geometry
import all JainFirst.RelativeEvaluation

/-!
# Integral classes at pure unary ends and independence of the grading choice

The two labelled sides of a pure self-trajectory cancel as integral chains. Thus every
pure unary self-configuration has class zero, before any specialization of coefficients.
This does not classify the native unary fibre: disc trees remain possible.

Choosing Morse degrees preserves the native solution equation. The proofs below do not
classify the native unit fibres or supply a native count presentation.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E}

omit [Fintype V] in
/-- A self-path has zero integral flow class, because its two labelled chains coincide. -/
theorem flowClass_self_eq_zero (X : Option V2.Label)
    (p : C(ChordInterval, Dart E → UnitSphere))
    (h : ∀ t, p t ∈ decoratedLabels G g X ∩ decoratedLabels G g X) :
    flowClass X X p h = 0 := by
  simp [flowClass, PolygonClass.ofChains]

/-- The negative-gradient predicate uses the same function and field after choosing degrees. -/
theorem morseFlows_withMorseGrading_iff (D : HybridFloerGeometry G g)
    (F : FlowData (V := V) (E := E)) :
    MorseFlows D.withMorseGrading F ↔ MorseFlows D F := by
  rfl

end JainFirst.Floer.V5

namespace JainFirst.Floer.V5_1

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- Every pure unary self-configuration has integral class zero, independently of its ends. -/
theorem nativeClass_pure_self_eq_zero (X : Option V2.Label)
    (x : ∀ i : Fin 1, D.Generators ((![X, X]) i.castSucc) ((![X, X]) i.succ))
    (z : D.Generators X X)
    (u : {u : PureMap (V := V) (E := E) X X // IsPureSolution D φ F X X (x 0) z u}) :
    nativeClass D K φ F 1 ![X, X] x z (.inr u) = 0 := by
  exact flowClass_self_eq_zero X u.val.path u.property.2.2.2.1

/-- Choosing degrees preserves the native treed equation with its actual Hamiltonian,
maps, paths and incidence conditions. No quotient or fibre classification is asserted. -/
theorem isTreedSolution_withMorseGrading_iff {n : ℕ}
    (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (u : TreedMap (V := V) (E := E) X) :
    IsTreedSolution D.withMorseGrading K φ F X x z u ↔
      IsTreedSolution D K φ F X x z u := by
  unfold IsTreedSolution polygonData HybridFloerGeometry.withMorseGrading
  rfl

end JainFirst.Floer.V5_1
