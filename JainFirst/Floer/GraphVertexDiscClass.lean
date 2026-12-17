module

public import JainFirst.Floer.V4.Cards.PotentialVertexGeometry
public import JainFirst.Floer.V4.Cards.Generators2Branes
public import JainFirst.TrineTopology
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.GraphBranes
import all TauCeti.Topology.Category.TopPair

/-!
# Moving the constant graph coordinates preserves the full disc class

The original vertex-factor insertion depends continuously on its constant
complement. An actual path in the vertex brane therefore gives a homotopy
of the original pairs. Its entire integral relative homology map is
independent of the chosen complement, not only its Maslov value.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped Topology

namespace JainFirst.Graph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

omit [Fintype V] in
/-- Joint continuity of the literal factor insertion, in the chosen
constant graph coordinates and in the moving trine point. -/
theorem continuous_vertexBraneFactor_uncurry (v : V) :
    Continuous (fun q : G.vertexConstraint × TrineProduct ↦
      (TopPair.Hom.fst (G.vertexBraneFactor φ v q.1)) q.2) := by
  classical
  apply continuous_pi
  intro d
  by_cases hd : G.vertex d = v
  · obtain ⟨i, hi⟩ := (φ v).surjective ⟨d, hd⟩
    have hdi : (φ v i).val = d := congrArg Subtype.val hi
    have he : (fun q : G.vertexConstraint × TrineProduct ↦
        (TopPair.Hom.fst (G.vertexBraneFactor φ v q.1)) q.2 d) =
        fun q ↦ trineSphereProjection i q.2 := by
      funext q
      rw [← hdi, Floer.V4.factor_apply]
    rw [he]
    exact (trineSphereProjection i).continuous.comp continuous_snd
  · have he : (fun q : G.vertexConstraint × TrineProduct ↦
        (TopPair.Hom.fst (G.vertexBraneFactor φ v q.1)) q.2 d) =
        fun q ↦ q.1.val d := by
      funext q
      exact Floer.V4.factor_apply_other G φ v q.1 q.2 d hd
    rw [he]
    exact (continuous_apply d).comp (continuous_subtype_val.comp continuous_fst)

omit [Fintype V] in
/-- An actual path of constant complements induces the same complete
relative homology homomorphism in every degree. -/
theorem vertexBraneFactor_homologyMap_eq_of_path (v : V)
    {p q : G.vertexConstraint} (γ : Path p q) (n : ℕ) :
    TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) (ModuleCat.of ℤ ℤ) n =
      TopPair.singularHomologyMap (G.vertexBraneFactor φ v q) (ModuleCat.of ℤ ℤ) n := by
  let f (r : G.vertexConstraint) := TopPair.Hom.fst (G.vertexBraneFactor φ v r)
  let H : (f p).hom.Homotopy (f q).hom :=
    { toFun := fun z ↦ f (γ z.1) z.2
      continuous_toFun := (G.continuous_vertexBraneFactor_uncurry φ v).comp
        ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x ↦ congrArg (fun r ↦ f r x) γ.source
      map_one_left := fun x ↦ congrArg (fun r ↦ f r x) γ.target }
  have hH (t : unitInterval) (x : TrineProduct)
      (hx : trineMomentCoordinates x = 0) : H (t, x) ∈ G.vertexConstraint := by
    exact (TopPair.Hom.snd (G.vertexBraneFactor φ v (γ t)) ⟨x, hx⟩).property
  have h := (TopPair.ofSubsetHomotopy
    (X := TopCat.of TrineProduct) (Y := TopCat.of (Dart E → UnitSphere))
    (B := {x : TrineProduct | trineMomentCoordinates x = 0})
    (B' := G.vertexConstraint) H hH).congr_singularHomologyMap (ModuleCat.of ℤ ℤ) n
  exact h

/-- All choices of constant complement yield the same original full
integral relative disc class map. -/
theorem vertexBraneFactor_homologyMap_eq (v : V) (p q : G.vertexConstraint) :
    TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) (ModuleCat.of ℤ ℤ) 2 =
      TopPair.singularHomologyMap (G.vertexBraneFactor φ v q) (ModuleCat.of ℤ ℤ) 2 := by
  let e := (Floer.V4.isEmbedding_vertexBraneParam G φ).toHomeomorph.trans
    (Homeomorph.setCongr (Floer.V4.range_vertexBraneParam G φ))
  let : PathConnectedSpace G.vertexConstraint := e.pathConnectedSpace
  exact G.vertexBraneFactor_homologyMap_eq_of_path φ v
    (Joined.somePath (PathConnectedSpace.joined p q)) 2

end JainFirst.Graph
