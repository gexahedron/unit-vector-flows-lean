module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The rotation block of the antidiagonal chord pairing

Node `antidiagonal-morse` (manuscript `paper/v2_simplified_main/torus_generation_route.tex`,
revision 6, §4.3, Lemma `lem:edge`: *the local graph-of-a-Hessian index computation gives their
Morse parities, both even*). Linear algebra of the chord computation on the selected height model.

On an antidiagonal factor `{(y, -y)}` of an edge, the selected height Hamiltonian flows each sphere
by a rotation; the chord condition says that the lower parameter `a` is fixed by the relative
rotation `Q`. Comparing the brane with its transported copy, the ordered symplectic pairing on the
tangent plane `a^⊥` is the bilinear form

`β(x, y) = a ⬝ (x × (y - Q y))`,

the graph of the linearized return map `Q` paired with the brane. In an orthonormal basis `u` of
`a^⊥`, with `s = a ⬝ (u₀ × u₁)` and `q` the orthogonal matrix of `Q` on `a^⊥`, its Gram determinant
in coordinates `N` is `s² (det N)² ((1 - q₀₀)(1 - q₁₁) - q₀₁ q₁₀)`, and the last factor is
`det (1 - q) ≥ 0` for every orthogonal `2 × 2` matrix (`orthogonal_two_det_one_sub_nonneg`). For a
small rotation by `θ` this is `θ² + O(θ³)`, the determinant of the Hessian of the axis height
function at its minimum and maximum (indices `0` and `2`).

* `edgeRotationForm_det_nonneg`: the Gram determinant of `β` on two vectors of `a^⊥` is `≥ 0`.
* `det_toMatrix₂_nonneg_of_basis`: the sign of a Gram determinant does not depend on the basis.
* `det_toMatrix₂_piSum_nonneg`: a sum of such forms over the edges, on `E → F`.
-/

public noncomputable section

open Matrix Module WithLp
open scoped InnerProductSpace

namespace JainFirst.Unconditional.Polygon.EdgeDegree

set_option autoImplicit false

/-- **Orthogonal `2 × 2` matrices.** For the columns `(x, y)`, `(p, r)` of an orthogonal matrix,
`det (1 - m) = (1 - x)(1 - r) - p y ≥ 0` (it is `(1 - x)² + y²` for a rotation and `0` for a
reflection). -/
theorem orthogonal_two_det_one_sub_nonneg {x y p r : ℝ} (h₁ : x ^ 2 + y ^ 2 = 1)
    (h₂ : p ^ 2 + r ^ 2 = 1) (h₃ : x * p + y * r = 0) :
    0 ≤ (1 - x) * (1 - r) - p * y := by
  set s := x * r - p * y with hs
  have hr : r = s * x := by
    have : r - s * x = y * (r * y + x * p) := by
      rw [hs]
      have : r = r * (x ^ 2 + y ^ 2) := by rw [h₁, mul_one]
      linear_combination this
    have h0 : r - s * x = 0 := by rw [this]; linear_combination y * h₃
    linarith
  have hs2 : s ^ 2 = 1 := by
    have : s ^ 2 + (x * p + y * r) ^ 2 = (x ^ 2 + y ^ 2) * (p ^ 2 + r ^ 2) := by rw [hs]; ring
    rw [h₃, h₁, h₂] at this
    linarith
  have hx : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hs1 : -1 ≤ s := by nlinarith [sq_nonneg (s + 1)]
  have key : (1 - x) * (1 - r) - p * y = (1 + s) * (1 - x) := by
    rw [hr]
    have : p * y = x * (s * x) - s := by rw [hs]; ring_nf; nlinarith
    rw [this]
    ring
  rw [key]
  exact mul_nonneg (by linarith) (by linarith)

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The antidiagonal rotation form `β(x, y) = a ⬝ (x × (y - Q y))`. -/
def edgeRotationForm (a : V3) (Q : V3 →ₗᵢ[ℝ] V3) (x y : V3) : ℝ :=
  ofLp a ⬝ᵥ ofLp x ⨯₃ ofLp (y - Q y)

/-- The rotation form as the difference of two triple products. -/
theorem edgeRotationForm_eq (a : V3) (Q : V3 →ₗᵢ[ℝ] V3) (x y : V3) :
    edgeRotationForm a Q x y = ofLp a ⬝ᵥ ofLp x ⨯₃ ofLp y - ofLp a ⬝ᵥ ofLp x ⨯₃ ofLp (Q y) := by
  simp only [edgeRotationForm, ofLp_sub, map_sub, dotProduct_sub]

/-- The form is linear in its first argument. -/
theorem edgeRotationForm_add_left (a : V3) (Q : V3 →ₗᵢ[ℝ] V3) (x x' y : V3) :
    edgeRotationForm a Q (x + x') y = edgeRotationForm a Q x y + edgeRotationForm a Q x' y := by
  simp [edgeRotationForm, ofLp_add, map_add, LinearMap.add_apply, dotProduct_add]

theorem edgeRotationForm_smul_left (a : V3) (Q : V3 →ₗᵢ[ℝ] V3) (c : ℝ) (x y : V3) :
    edgeRotationForm a Q (c • x) y = c * edgeRotationForm a Q x y := by
  simp [edgeRotationForm, ofLp_smul, map_smul, LinearMap.smul_apply, dotProduct_smul]

theorem edgeRotationForm_add_right (a : V3) (Q : V3 →ₗᵢ[ℝ] V3) (x y y' : V3) :
    edgeRotationForm a Q x (y + y') = edgeRotationForm a Q x y + edgeRotationForm a Q x y' := by
  simp only [edgeRotationForm, map_add]
  rw [show y + y' - (Q y + Q y') = (y - Q y) + (y' - Q y') by abel, ofLp_add, map_add,
    dotProduct_add]

theorem edgeRotationForm_smul_right (a : V3) (Q : V3 →ₗᵢ[ℝ] V3) (c : ℝ) (x y : V3) :
    edgeRotationForm a Q x (c • y) = c * edgeRotationForm a Q x y := by
  simp only [edgeRotationForm, map_smul]
  rw [show c • y - c • Q y = c • (y - Q y) by rw [smul_sub], ofLp_smul, map_smul,
    dotProduct_smul, smul_eq_mul]

/-- The triple product with `a` on the span of two vectors. -/
private theorem triple_span (a U₀ U₁ : V3) (p₀ p₁ r₀ r₁ : ℝ) :
    ofLp a ⬝ᵥ ofLp (p₀ • U₀ + p₁ • U₁) ⨯₃ ofLp (r₀ • U₀ + r₁ • U₁) =
      (ofLp a ⬝ᵥ ofLp U₀ ⨯₃ ofLp U₁) * (p₀ * r₁ - p₁ * r₀) := by
  have h10 : ofLp U₁ ⨯₃ ofLp U₀ = -(ofLp U₀ ⨯₃ ofLp U₁) := (cross_anticomm _ _).symm
  simp only [ofLp_add, ofLp_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    cross_self, h10, smul_zero, add_zero, zero_add, dotProduct_add, dotProduct_smul,
    dotProduct_neg, smul_eq_mul, smul_neg]
  ring

/-- **The rotation block is nonnegative.** For `Q` a linear isometry fixing `a` and two vectors
`x₁, x₂` orthogonal to `a`, the Gram determinant of the rotation form is `≥ 0`. -/
theorem edgeRotationForm_det_nonneg (a : V3) (Q : V3 →ₗᵢ[ℝ] V3) (hQ : Q a = a) (x₁ x₂ : V3)
    (h₁ : ⟪a, x₁⟫_ℝ = 0) (h₂ : ⟪a, x₂⟫_ℝ = 0) :
    0 ≤ edgeRotationForm a Q x₁ x₁ * edgeRotationForm a Q x₂ x₂ -
      edgeRotationForm a Q x₁ x₂ * edgeRotationForm a Q x₂ x₁ := by
  by_cases ha : a = 0
  · simp [edgeRotationForm, ha]
  have : Fact (finrank ℝ V3 = 2 + 1) := ⟨by simp⟩
  set W : Submodule ℝ V3 := (ℝ ∙ a)ᗮ with hWdef
  have hW : finrank ℝ W = 2 := Submodule.finrank_orthogonal_span_singleton ha
  let u : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  set U₀ : V3 := (u 0 : V3)
  set U₁ : V3 := (u 1 : V3)
  have hmem : ∀ z : V3, z ∈ W ↔ ⟪a, z⟫_ℝ = 0 := fun z ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right
  -- Expansion of a vector of `a^⊥` in the orthonormal basis.
  have hexp : ∀ z : V3, ⟪a, z⟫_ℝ = 0 → z = ⟪U₀, z⟫_ℝ • U₀ + ⟪U₁, z⟫_ℝ • U₁ := by
    intro z hz
    have h := u.sum_repr' ⟨z, (hmem z).2 hz⟩
    rw [Fin.sum_univ_two] at h
    have h' := congrArg (Subtype.val : W → V3) h
    simpa [U₀, U₁, Submodule.coe_inner] using h'.symm
  have hon : ∀ i j : Fin 2, ⟪(u i : V3), (u j : V3)⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    rw [← Submodule.coe_inner]
    exact orthonormal_iff_ite.1 u.orthonormal i j
  have h00 : ⟪U₀, U₀⟫_ℝ = 1 := by simpa using hon 0 0
  have h11 : ⟪U₁, U₁⟫_ℝ = 1 := by simpa using hon 1 1
  have h01 : ⟪U₀, U₁⟫_ℝ = 0 := by simpa using hon 0 1
  have h10 : ⟪U₁, U₀⟫_ℝ = 0 := by simpa using hon 1 0
  have hU₀ : ⟪a, U₀⟫_ℝ = 0 := (hmem _).1 (u 0).2
  have hU₁ : ⟪a, U₁⟫_ℝ = 0 := (hmem _).1 (u 1).2
  have hQperp : ∀ z : V3, ⟪a, z⟫_ℝ = 0 → ⟪a, Q z⟫_ℝ = 0 := by
    intro z hz
    rw [← hQ, LinearIsometry.inner_map_map, hz]
  -- Coordinates.
  set q₀₀ := ⟪U₀, Q U₀⟫_ℝ
  set q₁₀ := ⟪U₁, Q U₀⟫_ℝ
  set q₀₁ := ⟪U₀, Q U₁⟫_ℝ
  set q₁₁ := ⟪U₁, Q U₁⟫_ℝ
  have hQ₀ : Q U₀ = q₀₀ • U₀ + q₁₀ • U₁ := hexp _ (hQperp _ hU₀)
  have hQ₁ : Q U₁ = q₀₁ • U₀ + q₁₁ • U₁ := hexp _ (hQperp _ hU₁)
  -- Orthogonality of the coordinate matrix of `Q`.
  have hip : ∀ p₀ p₁ r₀ r₁ : ℝ, ⟪p₀ • U₀ + p₁ • U₁, r₀ • U₀ + r₁ • U₁⟫_ℝ = p₀ * r₀ + p₁ * r₁ := by
    intro p₀ p₁ r₀ r₁
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h00,
      h11, h01, h10]
    ring
  have ho₁ : q₀₀ ^ 2 + q₁₀ ^ 2 = 1 := by
    have h := LinearIsometry.inner_map_map Q U₀ U₀
    rw [h00, hQ₀, hip] at h
    linear_combination h
  have ho₂ : q₀₁ ^ 2 + q₁₁ ^ 2 = 1 := by
    have h := LinearIsometry.inner_map_map Q U₁ U₁
    rw [h11, hQ₁, hip] at h
    linear_combination h
  have ho₃ : q₀₀ * q₀₁ + q₁₀ * q₁₁ = 0 := by
    have h := LinearIsometry.inner_map_map Q U₀ U₁
    rw [h01, hQ₀, hQ₁, hip] at h
    linear_combination h
  -- The rotation form on coordinates.
  set s := ofLp a ⬝ᵥ ofLp U₀ ⨯₃ ofLp U₁
  have hβ : ∀ p₀ p₁ r₀ r₁ : ℝ, edgeRotationForm a Q (p₀ • U₀ + p₁ • U₁) (r₀ • U₀ + r₁ • U₁) =
      s * (p₀ * (r₁ - (r₀ * q₁₀ + r₁ * q₁₁)) - p₁ * (r₀ - (r₀ * q₀₀ + r₁ * q₀₁))) := by
    intro p₀ p₁ r₀ r₁
    have hy : r₀ • U₀ + r₁ • U₁ - Q (r₀ • U₀ + r₁ • U₁) =
        (r₀ - (r₀ * q₀₀ + r₁ * q₀₁)) • U₀ + (r₁ - (r₀ * q₁₀ + r₁ * q₁₁)) • U₁ := by
      rw [map_add, map_smul, map_smul, hQ₀, hQ₁]
      simp only [smul_add, smul_smul, sub_smul, add_smul]
      abel_nf
    rw [edgeRotationForm, hy, triple_span]
  rw [hexp x₁ h₁, hexp x₂ h₂, hβ, hβ, hβ, hβ]
  have key : ∀ N₀₀ N₁₀ N₀₁ N₁₁ : ℝ,
      s * (N₀₀ * (N₁₀ - (N₀₀ * q₁₀ + N₁₀ * q₁₁)) - N₁₀ * (N₀₀ - (N₀₀ * q₀₀ + N₁₀ * q₀₁))) *
        (s * (N₀₁ * (N₁₁ - (N₀₁ * q₁₀ + N₁₁ * q₁₁)) - N₁₁ * (N₀₁ - (N₀₁ * q₀₀ + N₁₁ * q₀₁)))) -
      s * (N₀₀ * (N₁₁ - (N₀₁ * q₁₀ + N₁₁ * q₁₁)) - N₁₀ * (N₀₁ - (N₀₁ * q₀₀ + N₁₁ * q₀₁))) *
        (s * (N₀₁ * (N₁₀ - (N₀₀ * q₁₀ + N₁₀ * q₁₁)) - N₁₁ * (N₀₀ - (N₀₀ * q₀₀ + N₁₀ * q₀₁)))) =
      s ^ 2 * (N₀₀ * N₁₁ - N₀₁ * N₁₀) ^ 2 * ((1 - q₀₀) * (1 - q₁₁) - q₀₁ * q₁₀) := by
    intro N₀₀ N₁₀ N₀₁ N₁₁
    ring
  rw [key]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (orthogonal_two_det_one_sub_nonneg ho₁ ho₂ ho₃)

/-- **The sign of a Gram determinant does not depend on the basis.** -/
theorem det_toMatrix₂_nonneg_of_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Basis ι ℝ V) (c : Basis κ ℝ V)
    (h : 0 ≤ (LinearMap.toMatrix₂ c c B).det) : 0 ≤ (LinearMap.toMatrix₂ b b B).det := by
  let e : κ ≃ ι := c.indexEquiv b
  let c' : Basis ι ℝ V := c.reindex e
  have hc' : LinearMap.toMatrix₂ c' c' B = (LinearMap.toMatrix₂ c c B).submatrix e.symm e.symm := by
    ext i j
    simp [c', LinearMap.toMatrix₂_apply, Basis.reindex_apply]
  have hdet : (LinearMap.toMatrix₂ c' c' B).det = (LinearMap.toMatrix₂ c c B).det := by
    rw [hc', Matrix.det_submatrix_equiv_self]
  have hm := LinearMap.toMatrix₂_mul_basis_toMatrix (b₁ := c') (b₂ := c') b b B
  rw [← hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet]
  have : (c'.toMatrix b).det * (LinearMap.toMatrix₂ c c B).det * (c'.toMatrix b).det =
      (c'.toMatrix b).det ^ 2 * (LinearMap.toMatrix₂ c c B).det := by ring
  rw [this]
  exact mul_nonneg (sq_nonneg _) h

/-- **Sums over the edges.** On `E → F`, the sum of bilinear forms `B e` evaluated on the
`e`-components has nonnegative Gram determinant in every basis once each `B e` has one in some
basis `c e` of `F` indexed by `Fin 2`. -/
theorem det_toMatrix₂_piSum_nonneg {E F : Type*} [Fintype E] [DecidableEq E] [AddCommGroup F]
    [Module ℝ F] (B : E → F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (c : E → Basis (Fin 2) ℝ F)
    (hB : ∀ e, 0 ≤ (LinearMap.toMatrix₂ (c e) (c e) (B e)).det)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ (E → F)) :
    0 ≤ (LinearMap.toMatrix₂ b b
      (∑ e, (B e).compl₁₂ (LinearMap.proj e) (LinearMap.proj e))).det := by
  set Bs := ∑ e, (B e).compl₁₂ (LinearMap.proj (R := ℝ) (φ := fun _ : E ↦ F) e)
    (LinearMap.proj (R := ℝ) (φ := fun _ : E ↦ F) e)
  let P : Basis (Fin 2 × E) ℝ (E → F) := (Pi.basis c).reindex <|
    (Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)
  apply det_toMatrix₂_nonneg_of_basis Bs b P
  have hBs : ∀ v w, Bs v w = ∑ e, B e (v e) (w e) := by
    intro v w
    simp [Bs, LinearMap.sum_apply]
  have hblock : LinearMap.toMatrix₂ P P Bs =
      Matrix.blockDiagonal (fun e ↦ LinearMap.toMatrix₂ (c e) (c e) (B e)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [LinearMap.toMatrix₂_apply, hBs, Matrix.blockDiagonal_apply]
    simp only [P, Basis.reindex_apply, Equiv.symm_trans_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply]
    rw [Finset.sum_eq_single i₂]
    · by_cases h : i₂ = j₂
      · subst h
        simp [LinearMap.toMatrix₂_apply]
      · simp [h]
    · intro e _ he
      simp [Pi.single_apply, he]
    · simp
  rw [hblock, Matrix.det_blockDiagonal]
  exact Finset.prod_nonneg fun e _ ↦ hB e

end JainFirst.Unconditional.Polygon.EdgeDegree
