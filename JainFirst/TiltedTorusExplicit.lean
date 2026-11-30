module

public import JainFirst.TiltedTorusGraphTransverse
public import JainFirst.TiltedTorusRotations
import all JainFirst.Floer.CliffordTorus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# An explicit rotated Clifford torus

The matrix with columns `(c,0,tc)`, `(0,1,0)`, `(-tc,0,c)`, where
`c = 1 / sqrt (1+t²)`, belongs to `SO(3)` and carries the horizontal equator to `z = t x`.
The graph construction therefore counts intersections of one actual isometric image of
the project's Clifford torus with both graph branes.
-/

@[expose] public noncomputable section

open Matrix TauCeti WithLp JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold

namespace JainFirst.TiltedTorus

set_option backward.isDefEq.respectTransparency false

/-- The pencil equations cut out exactly the chosen dart torus. -/
theorem pencilEquations_eq_zero_iff {E : Type} [Fintype E] (s : Dart E → ℝ)
    (p : Dart E → UnitSphere) : pencilEquations s p = 0 ↔ p ∈ dartTorus s := by
  constructor
  · intro h d
    exact sub_eq_zero.mp (congrFun h d)
  · intro h
    funext d
    exact sub_eq_zero.mpr (h d)

/-- The enumerated vertex defining map cuts out exactly the project's vertex constraint. -/
theorem graphVertexSum_eq_zero_iff {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (p : Dart E → UnitSphere) :
    graphVertexSum G φ p = 0 ↔ p ∈ G.vertexConstraint := by
  rw [G.mem_vertexConstraint_iff_trine φ]
  constructor
  · intro h v
    exact congrFun h v
  · intro h
    funext v
    exact h v

/-- The edge defining map cuts out exactly the project's antidiagonal constraint. -/
theorem graphEdgeSum_eq_zero_iff {E : Type} [Fintype E] (p : Dart E → UnitSphere) :
    graphEdgeSum p = 0 ↔ p ∈ Graph.edgeConstraint E := by
  constructor
  · intro h e
    exact eq_neg_of_add_eq_zero_right (congrFun h e)
  · intro h
    funext e
    change (p (e, false) : Vec3) + (p (e, true) : Vec3) = 0
    rw [h e, add_neg_cancel]

/-- The cosine of the rotation with tangent `t`. -/
def cosine (t : ℝ) : ℝ := (Real.sqrt (1 + t ^ 2))⁻¹

private theorem cosine_pos (t : ℝ) : 0 < cosine t := by
  exact inv_pos.mpr (Real.sqrt_pos.2 (by positivity))

/-- The normalizing cosine satisfies the rotation identity for every real slope. -/
theorem cosine_sq (t : ℝ) : cosine t ^ 2 * (1 + t ^ 2) = 1 := by
  dsimp [cosine]
  rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- Rotation about the second coordinate axis carrying the equator to slope `t`. -/
def slopeRotation (t : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let c := cosine t
  have hc : c ^ 2 * (1 + t ^ 2) = 1 := by exact cosine_sq t
  refine ⟨!![c, 0, -(t * c); 0, 1, 0; t * c, 0, c], ?_⟩
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith only [hc]
  · simp [Matrix.det_fin_three]
    nlinarith only [hc]

/-- The explicit rotation has the stated Cartesian coordinate formula. -/
theorem slopeRotation_apply (t : ℝ) (p : UnitSphere) :
    ofLp (sphereRotation (slopeRotation t) p : Vec3) =
      ![cosine t * (p : Vec3) 0 - t * cosine t * (p : Vec3) 2,
        (p : Vec3) 1, t * cosine t * (p : Vec3) 0 + cosine t * (p : Vec3) 2] := by
  rw [sphereRotation_coordinates]
  ext i
  fin_cases i <;> simp [slopeRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- A point is on the tilted circle exactly when its preimage is on the equator. -/
theorem sphereRotation_mem_circle_iff (t : ℝ) (p : UnitSphere) :
    sphereRotation (slopeRotation t) p ∈ circle t ↔ p ∈ circle 0 := by
  have h := slopeRotation_apply t p
  have h0 : (sphereRotation (slopeRotation t) p : Vec3) 0 =
      cosine t * (p : Vec3) 0 - t * cosine t * (p : Vec3) 2 := congrFun h 0
  have h2 : (sphereRotation (slopeRotation t) p : Vec3) 2 =
      t * cosine t * (p : Vec3) 0 + cosine t * (p : Vec3) 2 := congrFun h 2
  change (sphereRotation (slopeRotation t) p : Vec3) 2 =
    t * (sphereRotation (slopeRotation t) p : Vec3) 0 ↔ (p : Vec3) 2 = 0 * (p : Vec3) 0
  rw [h0, h2]
  simp only [zero_mul]
  have hc := cosine_pos t
  have hfactor : cosine t * (1 + t ^ 2) ≠ 0 := mul_ne_zero (ne_of_gt hc) (by positivity)
  constructor
  · intro he
    have hz : cosine t * (1 + t ^ 2) * (p : Vec3) 2 = 0 := by nlinarith only [he]
    exact (mul_eq_zero.mp hz).resolve_left hfactor
  · intro he
    rw [he]
    ring

/-- The pencil torus is the isometric image of the project's Clifford torus. -/
theorem image_cliffordTorus (D : Type) [Fintype D] (s : D → ℝ) :
    productRotation (fun d ↦ slopeRotation (s d)) '' cliffordTorus D =
      {p : D → UnitSphere | ∀ d, p d ∈ circle (s d)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩ d
    exact (sphereRotation_mem_circle_iff (s d) (q d)).mpr (by
      change (q d : Vec3) 2 = 0 * (q d : Vec3) 0
      simpa using hq d)
  · intro hp
    let g := productRotation (fun d ↦ slopeRotation (s d))
    refine ⟨g.symm p, ?_, g.apply_symm_apply p⟩
    intro d
    have hd : sphereRotation (slopeRotation (s d)) ((g.symm p) d) = p d :=
      congrFun (g.apply_symm_apply p) d
    have hm := (sphereRotation_mem_circle_iff (s d) ((g.symm p) d)).mp (by rw [hd]; exact hp d)
    simpa [circle] using hm

/-- A finite loopless cubic graph admits an explicit Kähler-isometric Clifford torus
with both exact intersection counts. The circle slopes can be made arbitrarily small. -/
theorem exists_rotated_cliffordTorus {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (hc : G.Cubic) (hG : G.Loopless) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Dart E → ℝ, (∀ d, |s d| < ε) ∧
      let g := productRotation (fun d ↦ slopeRotation (s d))
      Nat.card (g '' cliffordTorus (Dart E) ∩ G.vertexConstraint :
        Set (Dart E → UnitSphere)) = 4 ^ Fintype.card V ∧
      Nat.card (g '' cliffordTorus (Dart E) ∩ Graph.edgeConstraint E :
        Set (Dart E → UnitSphere)) = 2 ^ Fintype.card E ∧
      SmoothForm.mpullback g g.contMDiff (sphereProductForm (Dart E)) =
        sphereProductForm (Dart E) ∧
      SmoothAlmostComplexStructure.pullback g (potentialProductStructure (Dart E)) =
        potentialProductStructure (Dart E) := by
  obtain ⟨s, hs, hv, he⟩ := exists_common_torus G hc hG ε hε
  refine ⟨s, hs, ?_⟩
  dsimp only
  rw [image_cliffordTorus]
  exact ⟨hv, he, mpullback_productRotation_form _, pullback_productRotation_J₀ _⟩

/-- One explicitly rotated Clifford torus has both finite intersections and complementary
actual tangent kernels for both graph constraints, while preserving the project form and `J₀`.
The slope bound holds on every dart and can be prescribed arbitrarily small. -/
theorem exists_tiltedTorus {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (hc : G.Cubic) (hG : G.Loopless) (ε : ℝ) (hε : 0 < ε) :
    ∃ (φ : ∀ v, Fin 3 ≃ G.Incident v) (t : V → ℝ),
      let s := graphSlope G φ t
      let g := productRotation (fun d ↦ slopeRotation (s d))
      (∀ d, |s d| < ε) ∧
      Nat.card (g '' cliffordTorus (Dart E) ∩ G.vertexConstraint :
        Set (Dart E → UnitSphere)) = 4 ^ Fintype.card V ∧
      Nat.card (g '' cliffordTorus (Dart E) ∩ Graph.edgeConstraint E :
        Set (Dart E → UnitSphere)) = 2 ^ Fintype.card E ∧
      (∀ p ∈ g '' cliffordTorus (Dart E) ∩ G.vertexConstraint,
        IsCompl (mvfderiv (sphereProductModel (Dart E)) (pencilEquations s) p).ker
          (mvfderiv (sphereProductModel (Dart E)) (graphVertexSum G φ) p).ker) ∧
      (∀ p ∈ g '' cliffordTorus (Dart E) ∩ Graph.edgeConstraint E,
        IsCompl (mvfderiv (sphereProductModel (Dart E)) (pencilEquations s) p).ker
          (mvfderiv (sphereProductModel (Dart E)) graphEdgeSum p).ker) ∧
      SmoothForm.mpullback g g.contMDiff (sphereProductForm (Dart E)) =
        sphereProductForm (Dart E) ∧
      SmoothAlmostComplexStructure.pullback g (potentialProductStructure (Dart E)) =
        potentialProductStructure (Dart E) := by
  classical
  let φ (v : V) : Fin 3 ≃ G.Incident v :=
    (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hc v)).symm
  obtain ⟨ψ, hψ⟩ := exists_numbering_separating_zero G φ
  obtain ⟨t, hti, ht⟩ := exists_small_magnitudes (V := V) (min ε 1) (lt_min hε zero_lt_one)
  have htpos (v : V) := (ht v).1
  have ht0 (v : V) : t v ≠ 0 := ne_of_gt (htpos v)
  have ht3 (v : V) : t v ^ 2 < 3 := by
    have h := (lt_min_iff.mp (ht v).2).2
    nlinarith only [h, htpos v]
  refine ⟨ψ, t, ?_⟩
  dsimp only
  rw [image_cliffordTorus]
  have hs (d : Dart E) : |graphSlope G ψ t d| < ε := by
    let v := G.vertex d
    let i := (ψ v).symm ⟨d, rfl⟩
    have hd : (ψ v i).val = d := congrArg Subtype.val ((ψ v).apply_symm_apply ⟨d, rfl⟩)
    rw [← hd, graphSlope_numbered]
    have hb := (lt_min_iff.mp (ht v).2).1
    have hv := htpos v
    generalize hki : i = k at *
    fin_cases k <;> simp [vertexSlope, abs_of_pos hv, hε, hb]
  obtain ⟨hv, he⟩ := graph_counts G hG ψ hψ t htpos hti ht3
  exact ⟨hs, hv, he,
    fun p hp ↦ graph_vertex_mvfderiv_isCompl G ψ t ht0 ht3 p hp,
    fun p hp ↦ graph_edge_mvfderiv_isCompl _
      (graphSlope_edge_ne G hG ψ hψ t htpos hti) p hp,
    mpullback_productRotation_form _, pullback_productRotation_J₀ _⟩

end JainFirst.TiltedTorus
