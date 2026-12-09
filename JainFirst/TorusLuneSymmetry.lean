module

public import JainFirst.TorusLuneRotation
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Common rotations preserve the graph constraints

The actual sphere rotation is the restriction of an orthogonal linear map in
Euclidean three-space. Consequently a common rotation preserves both conservation
at every vertex and opposition across every edge. The induced equivalences preserve
the exact finite intersection counts with an arbitrary first subset.
-/

@[expose] public noncomputable section

open Function Matrix Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold

namespace JainFirst.TorusLune

open TiltedTorus JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

/-- The ambient linear isometry underlying the project's sphere rotation. -/
def rotationLinear (g : specialOrthogonalGroup (Fin 3) ℝ) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨g.val, g.property.1⟩

/-- The geometric sphere rotation is the restriction of its ambient linear isometry. -/
theorem sphereRotation_val (g : specialOrthogonalGroup (Fin 3) ℝ) (p : UnitSphere) :
    (sphereRotation g p : Vec3) = rotationLinear g (p : Vec3) := by
  apply ofLp_injective (p := 2)
  rw [sphereRotation_coordinates]
  simp only [rotationLinear, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, ofLp_toLp]

/-- Matrix multiplication agrees with composition of the actual sphere rotations. -/
theorem sphereRotation_mul (g h : specialOrthogonalGroup (Fin 3) ℝ) (p : UnitSphere) :
    sphereRotation (g * h) p = sphereRotation g (sphereRotation h p) := by
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  simp only [sphereRotation_coordinates]
  exact (Matrix.mulVec_mulVec _ g.val h.val).symm

/-- The second support is a single product rotation of the original Clifford torus. -/
theorem image_second_cliffordTorus {D : Type} [Fintype D] (r : ℝ) (s : D → ℝ) :
    productRotation (fun d ↦ separatingRotation r * slopeRotation (s d)) ''
      cliffordTorus D = secondTorus r s := by
  have he : (productRotation (fun d ↦ separatingRotation r * slopeRotation (s d)) :
      (D → UnitSphere) → D → UnitSphere) =
      productRotation (fun _ : D ↦ separatingRotation r) ∘
        productRotation (fun d ↦ slopeRotation (s d)) := by
    funext p d
    exact sphereRotation_mul _ _ _
  rw [he, Set.image_comp, image_cliffordTorus]
  exact image_productTorus r s

/-- A common diagonal rotation preserves the vertex constraint in both directions. -/
theorem common_rotation_vertex_iff {V E : Type} [Fintype E] (G : Graph V E)
    (g : specialOrthogonalGroup (Fin 3) ℝ) (p : Dart E → UnitSphere) :
    productRotation (fun _ : Dart E ↦ g) p ∈ G.vertexConstraint ↔
      p ∈ G.vertexConstraint := by
  apply forall_congr'
  intro v
  let := Fintype.ofFinite (G.Incident v)
  change (∑ d : G.Incident v, (sphereRotation g (p d.val) : Vec3)) = 0 ↔ _
  simp only [sphereRotation_val, ← map_sum]
  exact (rotationLinear g).map_eq_zero_iff

/-- A common diagonal rotation preserves the edge constraint in both directions. -/
theorem common_rotation_edge_iff {E : Type} [Fintype E]
    (g : specialOrthogonalGroup (Fin 3) ℝ) (p : Dart E → UnitSphere) :
    productRotation (fun _ : Dart E ↦ g) p ∈ Graph.edgeConstraint E ↔
      p ∈ Graph.edgeConstraint E := by
  apply forall_congr'
  intro e
  change (sphereRotation g (p (e, true)) : Vec3) =
    -(sphereRotation g (p (e, false)) : Vec3) ↔ _
  simp only [sphereRotation_val, ← map_neg, (rotationLinear g).injective.eq_iff]

/-- An ambient equivalence preserving a constraint transports its actual intersections. -/
def invariantIntersectionEquiv {M : Type*} (g : M ≃ M) (S X : Set M)
    (hX : ∀ p, g p ∈ X ↔ p ∈ X) :
    (S ∩ X : Set M) ≃ (g '' S ∩ X : Set M) where
  toFun p := ⟨g p.val, ⟨p.val, p.property.1, rfl⟩, (hX p.val).2 p.property.2⟩
  invFun p := ⟨g.symm p.val, by
    obtain ⟨q, hq, he⟩ := p.property.1
    simpa [← he] using hq, by
    apply (hX _).1
    simpa using p.property.2⟩
  left_inv p := Subtype.ext (g.symm_apply_apply p.val)
  right_inv p := Subtype.ext (g.apply_symm_apply p.val)

/-- Common rotations preserve the exact number of vertex intersections. -/
theorem card_common_rotation_vertex {V E : Type} [Fintype E] (G : Graph V E)
    (g : specialOrthogonalGroup (Fin 3) ℝ) (S : Set (Dart E → UnitSphere)) :
    Nat.card (productRotation (fun _ : Dart E ↦ g) '' S ∩ G.vertexConstraint :
      Set (Dart E → UnitSphere)) =
      Nat.card (S ∩ G.vertexConstraint : Set (Dart E → UnitSphere)) :=
  Nat.card_congr (invariantIntersectionEquiv
    (productRotation (fun _ : Dart E ↦ g)).toEquiv S G.vertexConstraint
    (common_rotation_vertex_iff G g)).symm

/-- Common rotations preserve the exact number of edge intersections. -/
theorem card_common_rotation_edge {E : Type} [Fintype E]
    (g : specialOrthogonalGroup (Fin 3) ℝ) (S : Set (Dart E → UnitSphere)) :
    Nat.card (productRotation (fun _ : Dart E ↦ g) '' S ∩ Graph.edgeConstraint E :
      Set (Dart E → UnitSphere)) =
      Nat.card (S ∩ Graph.edgeConstraint E : Set (Dart E → UnitSphere)) :=
  Nat.card_congr (invariantIntersectionEquiv
    (productRotation (fun _ : Dart E ↦ g)).toEquiv S (Graph.edgeConstraint E)
    (common_rotation_edge_iff g)).symm

/-- Simultaneous postcomposition by an ambient diffeomorphism preserves transverse
embedding differentials at matching points. No differentiability premise is needed. -/
theorem postcompose_transverse
    {A HA X B HB Y C HC M : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace HA]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace HB]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [TopologicalSpace HC]
    {IA : ModelWithCorners ℝ A HA} {IB : ModelWithCorners ℝ B HB}
    {IC : ModelWithCorners ℝ C HC}
    [TopologicalSpace X] [ChartedSpace HA X]
    [TopologicalSpace Y] [ChartedSpace HB Y]
    [TopologicalSpace M] [ChartedSpace HC M]
    (g : M ≃ₘ⟮IC, IC⟯ M) (f : X → M) (h : Y → M) (p : X) (q : Y)
    (hpq : f p = h q)
    (htrans : Surjective ((mfderiv IA IC f p).coprod (mfderiv IB IC h q))) :
    Surjective ((mfderiv IA IC (g ∘ f) p).coprod (mfderiv IB IC (g ∘ h) q)) := by
  rw [g.mfderiv_diffeomorph_comp (by simp),
    g.mfderiv_diffeomorph_comp (by simp), hpq]
  intro v
  obtain ⟨w, hw⟩ := (g.isInvertible_mfderiv (by simp) (x := h q)).surjective v
  obtain ⟨u, hu⟩ := htrans w
  refine ⟨u, ?_⟩
  change mfderiv IC IC g (h q) (mfderiv IA IC f p u.1) +
    mfderiv IC IC g (h q) (mfderiv IB IC h q u.2) = v
  rw [← map_add]
  exact (congrArg (mfderiv IC IC g (h q)) hu).trans hw

end JainFirst.TorusLune
