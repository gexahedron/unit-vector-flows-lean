module

public import JainFirst.TiltedTorusGraph
public import JainFirst.TiltedTorusTransverse
import all JainFirst.TiltedTorusTransverse

/-!
# Transversality on the actual graph sphere product

The defining maps use the same dart coordinates as the graph constraints. The local
linearization calculations give disjoint tangent kernels. Rank-nullity gives their
complementarity, including for empty products.
-/

@[expose] public noncomputable section

open Function Matrix Metric Module TauCeti WithLp
open scoped BigOperators ContDiff Manifold

namespace JainFirst.TiltedTorus

set_option backward.isDefEq.respectTransparency false

private instance : Fact (finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

private theorem card_darts (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    Fintype.card (Dart E) = 3 * Fintype.card V := by
  let e : (Σ _ : V, Fin 3) ≃ Dart E :=
    (Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv G.vertex)
  have h := Fintype.card_congr e
  simpa [Fintype.card_sigma, mul_comm] using h.symm

/-- The vertex defining map, with the darts grouped by their incident vertices. -/
def graphVertexSum (φ : ∀ v, Fin 3 ≃ G.Incident v) (p : Dart E → UnitSphere) (v : V) :
    Vec3 := ∑ i, (p (φ v i).val : Vec3)

/-- The derivative of the graph vertex defining map. -/
def graphVertexDifferential (φ : ∀ v, Fin 3 ≃ G.Incident v) (p : Dart E → UnitSphere) :
    TangentSpace (JainFirst.Floer.sphereProductModel (Dart E)) p →ₗ[ℝ] (V → Vec3) where
  toFun w v := ∑ i, ambientTangent p w (φ v i).val
  map_add' u w := by funext v; simp [map_add, Finset.sum_add_distrib]
  map_smul' r w := by funext v; simp [map_smul, Finset.smul_sum]

/-- The two graph vertex tangent kernels are complementary at every intersection. -/
theorem graph_vertex_tangent_isCompl (φ : ∀ v, Fin 3 ≃ G.Incident v) (t : V → ℝ)
    (ht0 : ∀ v, t v ≠ 0) (ht3 : ∀ v, t v ^ 2 < 3) (p : Dart E → UnitSphere)
    (hp : p ∈ dartTorus (graphSlope G φ t) ∩ G.vertexConstraint) :
    IsCompl (pencilDifferential (graphSlope G φ t) p).ker
      (graphVertexDifferential G φ p).ker := by
  have hdim : finrank ℝ (TangentSpace (JainFirst.Floer.sphereProductModel (Dart E)) p) ≤
      finrank ℝ (pencilDifferential (graphSlope G φ t) p).ker +
        finrank ℝ (graphVertexDifferential G φ p).ker := by
    have ha := (pencilDifferential (graphSlope G φ t) p).finrank_range_add_finrank_ker
    have hb := (graphVertexDifferential G φ p).finrank_range_add_finrank_ker
    have hla := (pencilDifferential (graphSlope G φ t) p).range.finrank_le
    have hlb := (graphVertexDifferential G φ p).range.finrank_le
    have hd : finrank ℝ (TangentSpace
        (JainFirst.Floer.sphereProductModel (Dart E)) p) = 2 * Fintype.card (Dart E) := by
      simp [JainFirst.Floer.sphereProductModel, Module.finrank_pi_fintype, mul_comm]
    simp only [Module.finrank_pi] at hla
    simp only [Module.finrank_pi_fintype, finrank_euclideanSpace, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlb
    have hc := card_darts G φ
    omega
  apply (Submodule.isCompl_iff_disjoint _ _ hdim).2
  apply Submodule.disjoint_def.mpr
  intro w hn hs
  apply ambientTangent_injective p
  rw [map_zero]
  apply graph_vertex_tangent_eq_zero G φ t ht0 ht3 p hp _
    (fun d ↦ sphereDerivative_orthogonal (p d) (w d))
  · intro d
    exact sub_eq_zero.mp (congrFun hn d)
  · intro v
    let := Fintype.ofFinite (G.Incident v)
    have hv : (∑ i, ambientTangent p w (φ v i).val) = 0 := congrFun hs v
    exact ((φ v).sum_comp
      (fun d : G.Incident v ↦ ambientTangent p w d.val)).symm.trans hv

/-- The displayed vertex map differentiates to the displayed graph linearization. -/
theorem mvfderiv_graphVertexSum (φ : ∀ v, Fin 3 ≃ G.Incident v) (p : Dart E → UnitSphere) :
    (mvfderiv (JainFirst.Floer.sphereProductModel (Dart E)) (graphVertexSum G φ) p).toLinearMap =
      graphVertexDifferential G φ p := by
  have hd : MDifferentiableAt (JainFirst.Floer.sphereProductModel (Dart E))
      𝓘(ℝ, V → Vec3) (graphVertexSum G φ) p := by
    apply mdifferentiableAt_pi_space.2
    intro v
    simp only [graphVertexSum, Fin.sum_univ_three]
    exact ((sphereRead_differentiable p (φ v 0).val).add
      (sphereRead_differentiable p (φ v 1).val)).add
      (sphereRead_differentiable p (φ v 2).val)
  ext w : 1
  funext v
  have h := DFunLike.congr_fun (TauCeti.mvfderiv_apply hd v) w
  change mvfderiv (JainFirst.Floer.sphereProductModel (Dart E))
    (fun q ↦ graphVertexSum G φ q v) p w =
      mvfderiv (JainFirst.Floer.sphereProductModel (Dart E)) (graphVertexSum G φ) p w v at h
  change mvfderiv (JainFirst.Floer.sphereProductModel (Dart E))
    (graphVertexSum G φ) p w v = _
  rw [← h]
  have hsum := TauCeti.mvfderiv_fun_sum (u := Finset.univ)
    (fun i _ ↦ sphereRead_differentiable p (φ v i).val)
  change mvfderiv (JainFirst.Floer.sphereProductModel (Dart E))
    (fun q : Dart E → UnitSphere ↦ ∑ i, (q (φ v i).val : Vec3)) p w = _
  rw [DFunLike.congr_fun hsum w]
  simp only [sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ sphereRead_derivative p w (φ v i).val

/-- Global vertex transversality in terms of the actual manifold defining maps. -/
theorem graph_vertex_mvfderiv_isCompl (φ : ∀ v, Fin 3 ≃ G.Incident v) (t : V → ℝ)
    (ht0 : ∀ v, t v ≠ 0) (ht3 : ∀ v, t v ^ 2 < 3) (p : Dart E → UnitSphere)
    (hp : p ∈ dartTorus (graphSlope G φ t) ∩ G.vertexConstraint) :
    IsCompl (mvfderiv (JainFirst.Floer.sphereProductModel (Dart E))
      (pencilEquations (graphSlope G φ t)) p).ker
      (mvfderiv (JainFirst.Floer.sphereProductModel (Dart E)) (graphVertexSum G φ) p).ker := by
  rw [show (mvfderiv (JainFirst.Floer.sphereProductModel (Dart E))
      (pencilEquations (graphSlope G φ t)) p).ker =
        (pencilDifferential (graphSlope G φ t) p).ker from
          congrArg LinearMap.ker (mvfderiv_pencilEquations _ p),
    show (mvfderiv (JainFirst.Floer.sphereProductModel (Dart E)) (graphVertexSum G φ) p).ker =
      (graphVertexDifferential G φ p).ker from
        congrArg LinearMap.ker (mvfderiv_graphVertexSum G φ p)]
  exact graph_vertex_tangent_isCompl G φ t ht0 ht3 p hp

/-- The edge defining map in the actual dart coordinates. -/
def graphEdgeSum (p : Dart E → UnitSphere) (e : E) : Vec3 :=
  (p (e, false) : Vec3) + (p (e, true) : Vec3)

/-- The linearized antidiagonal equation on every edge. -/
def graphEdgeDifferential (p : Dart E → UnitSphere) :
    TangentSpace (JainFirst.Floer.sphereProductModel (Dart E)) p →ₗ[ℝ] (E → Vec3) where
  toFun w e := ambientTangent p w (e, false) + ambientTangent p w (e, true)
  map_add' u w := by funext e; simp [map_add]; abel
  map_smul' r w := by funext e; simp [map_smul, smul_add]

private theorem edge_read_orthogonal (p : Dart E → UnitSphere)
    (hp : p ∈ Graph.edgeConstraint E)
    (w : TangentSpace (JainFirst.Floer.sphereProductModel (Dart E)) p) (e : E) :
    graphEdgeDifferential p w e ∈ (ℝ ∙ (p (e, false) : Vec3))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h0 := sphereDerivative_orthogonal (p (e, false)) (w (e, false))
  have h1 := sphereDerivative_orthogonal (p (e, true)) (w (e, true))
  rw [hp e] at h1
  simp only [ofLp_neg, neg_dotProduct, neg_eq_zero] at h1
  change inner ℝ (p (e, false) : Vec3)
    (ambientTangent p w (e, false) + ambientTangent p w (e, true)) = 0
  rw [inner_add_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  change ofLp (p (e, false) : Vec3) ⬝ᵥ ofLp (sphereDerivative (p (e, false)) (w (e, false))) +
    ofLp (p (e, false) : Vec3) ⬝ᵥ ofLp (sphereDerivative (p (e, true)) (w (e, true))) = 0
  linarith only [h0, h1]

/-- The two graph edge tangent kernels are complementary at every intersection. -/
theorem graph_edge_tangent_isCompl (s : Dart E → ℝ)
    (hne : ∀ e, s (e, false) ≠ s (e, true)) (p : Dart E → UnitSphere)
    (hp : p ∈ dartTorus s ∩ Graph.edgeConstraint E) :
    IsCompl (pencilDifferential s p).ker (graphEdgeDifferential p).ker := by
  let B : TangentSpace (JainFirst.Floer.sphereProductModel (Dart E)) p →ₗ[ℝ]
      (∀ e : E, (ℝ ∙ (p (e, false) : Vec3))ᗮ) :=
    { toFun := fun w e ↦ ⟨graphEdgeDifferential p w e, edge_read_orthogonal p hp.2 w e⟩
      map_add' := by intros; funext e; apply Subtype.ext; simp [map_add]
      map_smul' := by intros; funext e; apply Subtype.ext; simp [map_smul] }
  have hker : B.ker = (graphEdgeDifferential p).ker := by
    ext w
    constructor
    · intro hw
      funext e
      exact congrArg Subtype.val (congrFun hw e)
    · intro hw
      funext e
      apply Subtype.ext
      exact congrFun hw e
  have hdim : finrank ℝ (TangentSpace (JainFirst.Floer.sphereProductModel (Dart E)) p) ≤
      finrank ℝ (pencilDifferential s p).ker + finrank ℝ (graphEdgeDifferential p).ker := by
    have ha := (pencilDifferential s p).finrank_range_add_finrank_ker
    have hb := B.finrank_range_add_finrank_ker
    have hla := (pencilDifferential s p).range.finrank_le
    have hlb := B.range.finrank_le
    have hbd : finrank ℝ (∀ e : E, (ℝ ∙ (p (e, false) : Vec3))ᗮ) =
        2 * Fintype.card E := by
      have hd' (e : E) : finrank ℝ (ℝ ∙ (p (e, false) : Vec3))ᗮ = 2 :=
        Submodule.finrank_orthogonal_span_singleton (n := 2)
          (ne_zero_of_mem_unit_sphere (p (e, false)))
      simp [Module.finrank_pi_fintype, hd', mul_comm]
    rw [hbd] at hlb
    rw [hker] at hb
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_bool] at hla
    have hd : finrank ℝ (TangentSpace
        (JainFirst.Floer.sphereProductModel (Dart E)) p) = 4 * Fintype.card E := by
      simp [JainFirst.Floer.sphereProductModel, Module.finrank_pi_fintype,
        Fintype.card_prod, Fintype.card_bool]
      omega
    omega
  apply (Submodule.isCompl_iff_disjoint _ _ hdim).2
  apply Submodule.disjoint_def.mpr
  intro w hn hs
  apply ambientTangent_injective p
  rw [map_zero]
  apply graph_edge_tangent_eq_zero s hne p hp _
    (fun d ↦ sphereDerivative_orthogonal (p d) (w d))
  · intro d
    exact sub_eq_zero.mp (congrFun hn d)
  · intro e
    exact eq_neg_of_add_eq_zero_right (congrFun hs e)

/-- The antidiagonal linearization is the actual manifold differential. -/
theorem mvfderiv_graphEdgeSum (p : Dart E → UnitSphere) :
    (mvfderiv (JainFirst.Floer.sphereProductModel (Dart E)) graphEdgeSum p).toLinearMap =
      graphEdgeDifferential p := by
  have hd : MDifferentiableAt (JainFirst.Floer.sphereProductModel (Dart E))
      𝓘(ℝ, E → Vec3) graphEdgeSum p :=
    mdifferentiableAt_pi_space.2 fun e ↦ (sphereRead_differentiable p (e, false)).add
      (sphereRead_differentiable p (e, true))
  ext w : 1
  funext e
  have h := DFunLike.congr_fun (TauCeti.mvfderiv_apply hd e) w
  change mvfderiv (JainFirst.Floer.sphereProductModel (Dart E))
    (fun q ↦ graphEdgeSum q e) p w =
      mvfderiv (JainFirst.Floer.sphereProductModel (Dart E)) graphEdgeSum p w e at h
  change mvfderiv (JainFirst.Floer.sphereProductModel (Dart E)) graphEdgeSum p w e = _
  rw [← h]
  change mvfderiv (JainFirst.Floer.sphereProductModel (Dart E))
    (fun q : Dart E → UnitSphere ↦ (q (e, false) : Vec3) + (q (e, true) : Vec3)) p w = _
  rw [mvfderiv_fun_add (sphereRead_differentiable p (e, false))
    (sphereRead_differentiable p (e, true)), add_apply,
    sphereRead_derivative, sphereRead_derivative]
  rfl

/-- Global edge transversality in terms of the actual manifold defining maps. -/
theorem graph_edge_mvfderiv_isCompl (s : Dart E → ℝ)
    (hne : ∀ e, s (e, false) ≠ s (e, true)) (p : Dart E → UnitSphere)
    (hp : p ∈ dartTorus s ∩ Graph.edgeConstraint E) :
    IsCompl (mvfderiv (JainFirst.Floer.sphereProductModel (Dart E))
      (pencilEquations s) p).ker
      (mvfderiv (JainFirst.Floer.sphereProductModel (Dart E)) graphEdgeSum p).ker := by
  rw [show (mvfderiv (JainFirst.Floer.sphereProductModel (Dart E))
      (pencilEquations s) p).ker = (pencilDifferential s p).ker from
        congrArg LinearMap.ker (mvfderiv_pencilEquations s p),
    show (mvfderiv (JainFirst.Floer.sphereProductModel (Dart E)) graphEdgeSum p).ker =
      (graphEdgeDifferential p).ker from congrArg LinearMap.ker (mvfderiv_graphEdgeSum p)]
  exact graph_edge_tangent_isCompl s hne p hp

end JainFirst.TiltedTorus
