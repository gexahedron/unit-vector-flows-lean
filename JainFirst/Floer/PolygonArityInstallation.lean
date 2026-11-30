module

public import JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.GeometricCounts

/-! Installing a chosen arity while retaining the literal earlier geometry and expansions. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.FloerGeometry

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) {n : ℕ}
  (P : ∀ (_X : Fin (n + 1) → O) (d : PolygonDomain n), PolygonData d form)
  (Q : ∀ (X : Fin (n + 1) → O) (d : PolygonDomain n), PolygonExpansion (P X d))

private def polygonAritySelection (k : ℕ) (X : Fin (k + 1) → O) (d : PolygonDomain k) :
    Σ p : PolygonData d form, PolygonExpansion p := by
  by_cases h : k = n
  · subst k
    exact ⟨P X d,Q X d⟩
  · exact ⟨D.polygonData k X d,D.expand k X d⟩

/-- Install the literal selected polygons and expansions at one arity.
The pair, degree, and every other arity keep their existing witnesses. -/
def installPolygonArity : FloerGeometry (form := form) L where
  pairData := D.pairData
  polygonData k X d := (D.polygonAritySelection P Q k X d).1
  expand k X d := (D.polygonAritySelection P Q k X d).2
  degree := D.degree

@[simp] theorem installPolygonArity_pairData :
    (D.installPolygonArity P Q).pairData = D.pairData := by
  unfold installPolygonArity
  rfl

theorem installPolygonArity_degree :
    HEq (D.installPolygonArity P Q).degree D.degree := by
  unfold installPolygonArity
  rfl

/-- Both the new datum and the new expansion are the actual selected pair. -/
theorem installPolygonArity_at (X : Fin (n + 1) → O) (d : PolygonDomain n) :
    let G := D.installPolygonArity P Q
    (⟨G.polygonData n X d,G.expand n X d⟩ : Σ p : PolygonData d form, PolygonExpansion p) =
      ⟨P X d,Q X d⟩ := by
  dsimp only
  unfold installPolygonArity polygonAritySelection
  simp

/-- All other data are kept as literal dependent pairs, including their
previously chosen topological expansions. -/
theorem installPolygonArity_of_ne {k : ℕ} (hk : k ≠ n) (X : Fin (k + 1) → O) (d : PolygonDomain k) :
    let G := D.installPolygonArity P Q
    (⟨G.polygonData k X d,G.expand k X d⟩ : Σ p : PolygonData d form, PolygonExpansion p) =
      ⟨D.polygonData k X d,D.expand k X d⟩ := by
  have hSelection : D.polygonAritySelection P Q k X d = ⟨D.polygonData k X d,D.expand k X d⟩ := by
    unfold polygonAritySelection
    split
    · rename_i h
      exact (hk h).elim
    · rfl
  let S := D.polygonAritySelection P Q k X d
  change (⟨S.1,S.2⟩ : Σ p : PolygonData d form, PolygonExpansion p) =
    ⟨D.polygonData k X d,D.expand k X d⟩
  dsimp only [S]
  rw [hSelection]

@[simp] theorem installPolygonArity_polygonData_at (X : Fin (n + 1) → O) (d : PolygonDomain n) :
    (D.installPolygonArity P Q).polygonData n X d = P X d :=
  congrArg Sigma.fst (D.installPolygonArity_at P Q X d)

theorem installPolygonArity_polygonData_of_ne {k : ℕ} (hk : k ≠ n) (X : Fin (k + 1) → O)
    (d : PolygonDomain k) :
    (D.installPolygonArity P Q).polygonData k X d = D.polygonData k X d :=
  congrArg Sigma.fst (D.installPolygonArity_of_ne P Q hk X d)

end JainFirst.Floer.FloerGeometry
