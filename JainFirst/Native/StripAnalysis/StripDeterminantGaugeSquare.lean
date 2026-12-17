module

public import TauCeti.Topology.Circle.Degree

/-!
# Changes of determinant frame over two compactified strips

Two circle-valued functions on squares that agree along the two common ends
have a boundary quotient of degree zero. Contracting the transverse coordinate
gives an explicit homotopy through closed loops. Applied to squared determinants
of changes of ambient complex frame, this proves invariance under frame changes
on the full square, not only axial changes.
-/

public noncomputable section

open scoped unitInterval

namespace JainFirst.Native.StripAnalysis

/-- The quotient of the two lower-to-upper boundary phases. -/
def relativeSquareBoundaryPhase (a b : I × I → Circle) (τ s : I) : Circle :=
  a (s, 0) * (a (s, τ))⁻¹ * (b (s, 0))⁻¹ * b (s, τ)

theorem continuous_relativeSquareBoundaryPhase (a b : I × I → Circle)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z : I × I ↦ relativeSquareBoundaryPhase a b z.1 z.2) := by
  exact (((ha.comp (continuous_snd.prodMk continuous_const)).mul
    (ha.comp (continuous_snd.prodMk continuous_fst)).inv).mul
    (hb.comp (continuous_snd.prodMk continuous_const)).inv).mul
    (hb.comp (continuous_snd.prodMk continuous_fst))

@[simp]
theorem relativeSquareBoundaryPhase_zero (a b : I × I → Circle) (s : I) :
    relativeSquareBoundaryPhase a b 0 s = 1 := by
  simp [relativeSquareBoundaryPhase]

theorem relativeSquareBoundaryPhase_eq_one (a b : I × I → Circle) (s : I)
    (h : ∀ t, a (s, t) = b (s, t)) (τ : I) :
    relativeSquareBoundaryPhase a b τ s = 1 := by
  simp only [relativeSquareBoundaryPhase, h]
  simp [mul_comm, mul_assoc]

/-- The boundary quotient closes because the square functions agree on each
of the two vertical sides. -/
@[expose]
def relativeSquareBoundaryLoop (a b : I × I → Circle)
    (ha : Continuous a) (hb : Continuous b)
    (hLeft : ∀ t, a (0, t) = b (0, t)) (hRight : ∀ t, a (1, t) = b (1, t)) :
    Path (1 : Circle) 1 where
  toFun s := relativeSquareBoundaryPhase a b 1 s
  continuous_toFun := (continuous_relativeSquareBoundaryPhase a b ha hb).comp
    (continuous_const.prodMk continuous_id)
  source' := relativeSquareBoundaryPhase_eq_one a b 0 hLeft 1
  target' := relativeSquareBoundaryPhase_eq_one a b 1 hRight 1

/-- Extending both changes of frame over the squares forces their relative
boundary winding to vanish. -/
@[simp]
theorem degree_relativeSquareBoundaryLoop (a b : I × I → Circle)
    (ha : Continuous a) (hb : Continuous b)
    (hLeft : ∀ t, a (0, t) = b (0, t)) (hRight : ∀ t, a (1, t) = b (1, t)) :
    Circle.degree (relativeSquareBoundaryLoop a b ha hb hLeft hRight) = 0 := by
  have h := Circle.degree_eq_of_homotopy (Path.refl (1 : Circle))
    (relativeSquareBoundaryLoop a b ha hb hLeft hRight)
    ⟨fun z ↦ relativeSquareBoundaryPhase a b z.1 z.2,
      continuous_relativeSquareBoundaryPhase a b ha hb⟩
    (fun s ↦ relativeSquareBoundaryPhase_zero a b s)
    (fun _ ↦ rfl)
    (fun τ ↦ (relativeSquareBoundaryPhase_eq_one a b 0 hLeft τ).trans
      (relativeSquareBoundaryPhase_eq_one a b 1 hRight τ).symm)
  exact h.symm.trans (Circle.degree_refl 1)

/-- A change of boundary phase coming from compatible changes on the full
compactified strips does not change the integer winding. -/
theorem degree_eq_of_relative_square_gauge {x y : Circle} (γ₀ : Path x x) (γ₁ : Path y y)
    (a b : I × I → Circle) (ha : Continuous a) (hb : Continuous b)
    (hLeft : ∀ t, a (0, t) = b (0, t)) (hRight : ∀ t, a (1, t) = b (1, t))
    (hPhase : ∀ s, γ₁ s = γ₀ s * relativeSquareBoundaryPhase a b 1 s) :
    Circle.degree γ₁ = Circle.degree γ₀ := by
  have h := Circle.degree_congr γ₁ (γ₀.mul (relativeSquareBoundaryLoop a b ha hb hLeft hRight)) hPhase
  rw [h, Circle.degree_mul, degree_relativeSquareBoundaryLoop, add_zero]

end JainFirst.Native.StripAnalysis
