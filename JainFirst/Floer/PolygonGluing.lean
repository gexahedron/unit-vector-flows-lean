module

public import JainFirst.Floer.GeometricCounts
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
import all JainFirst.Floer.GeometricCounts

/-!
# The one-dimensional polygon boundary

A boundary point records an insertion block, its intermediate generator,
and its two rigid polygons. The two integral classes add. The analytic
input is a compactification of the one-dimensional stratum with those
boundary points. Mod-two boundary parity gives the quadratic count.
-/

public noncomputable section

open CategoryTheory Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer

private theorem modTwoClassCount_eq_sum {Λ T : Type*} [Finite T] [Fintype T]
    (f : T → Λ) :
    modTwoClassCount f = ∑ u : T, AddMonoidAlgebra.single (f u) 1 := by
  unfold modTwoClassCount
  rw [Subsingleton.elim (Fintype.ofFinite T) (inferInstance : Fintype T)]

namespace FloerGeometry

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- Two rigid polygons with an intermediate generator and a specified insertion block.
Length zero inserts a disc, as in `FloerCountData.BoundaryIdentity`. -/
abbrev BrokenPolygons :=
  Σ b : AInfinityBlock n, Σ y : D.Generators (b.innerPath X 0) (b.innerPath X (Fin.last b.length)),
    D.Rigid (b.innerPath X) (b.innerTuple X x) y ×
      D.Rigid (b.outerPath X) (b.replaceTuple X x y) (b.outerOutput X z)

/-- The relative class of a two-piece building is the sum of the two piece classes. -/
def brokenPolygonClass (p : D.BrokenPolygons X x z) : ↥(PolygonClass (TopCat.of M) L) :=
  D.moduliClass _ _ _ p.2.2.1.val + D.moduliClass _ _ _ p.2.2.2.val

variable (B : ↥(PolygonClass (TopCat.of M) L))

/-- The broken configurations with prescribed total relative class. -/
abbrev BrokenPolygonsInClass := {p : D.BrokenPolygons X x z // D.brokenPolygonClass X x z p = B}

/-- The one-dimensional stratum of the class fibre, described by interval neighborhoods.
For regular data this is the moduli space of expected dimension one. -/
abbrev OneDimensionalPolygons :=
  {u : {v : D.Moduli X x z // D.moduliClass X x z v = B} //
    ∃ (U : Set {v : D.Moduli X x z // D.moduliClass X x z v = B}), U ∈ 𝓝 u ∧
      ∃ (V : Set ℝ), IsOpen V ∧ Nonempty (U ≃ₜ V)}

/-- The underlying set of the compactified one-dimensional count moduli. -/
abbrev PolygonCompactification :=
  D.OneDimensionalPolygons X x z B ⊕ D.BrokenPolygonsInClass X x z B

/-- The one-dimensional compactification and gluing input of §3, class by class.
The topology on the unbroken stratum is its moduli topology. The broken
configurations are the manifold boundary. Smith §2.4 and Seidel, §9. -/
def PolygonGluing : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : ↥(PolygonClass (TopCat.of M) L)),
    let S := D.PolygonCompactification X x z B
    ∃ top : TopologicalSpace S, letI := top
      ∃ charts : ChartedSpace (EuclideanHalfSpace 1) S, letI := charts
        CompactSpace S ∧ T2Space S ∧
        IsOpenEmbedding (Sum.inl : D.OneDimensionalPolygons X x z B → S) ∧
        DenseRange (Sum.inl : D.OneDimensionalPolygons X x z B → S) ∧
        (𝓡∂ 1).boundary S =
          range (Sum.inr : D.BrokenPolygonsInClass X x z B → S)

variable [∀ X Y, Fintype (D.Generators X Y)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]

/-- The quadratic boundary coefficient is the class-refined count of the broken pairs. -/
theorem quadraticCoefficient_eq_brokenCount :
    D.counts.quadraticCoefficient X x z = modTwoClassCount (D.brokenPolygonClass X x z) := by
  classical
  let (m : ℕ) (Y : Fin (m + 1) → O)
      (y : ∀ i : Fin m, D.Generators (Y i.castSucc) (Y i.succ))
      (w : D.Generators (Y 0) (Y (Fin.last m))) : Fintype (D.Rigid Y y w) :=
    Fintype.ofFinite _
  unfold FloerCountData.quadraticCoefficient
  simp only [counts, countModuli, modTwoClassCount_eq_sum, Fintype.sum_sigma,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single,
    one_mul, brokenPolygonClass]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro y _
  exact Finset.sum_comm

/-- The class-refined boundary identity follows by parity of the compact one-manifold
boundary. The geometric gluing and compactification are the sole additional premise. -/
theorem countBoundary_of_polygonGluing (h : D.PolygonGluing) : D.CountBoundary := by
  change D.counts.BoundaryIdentity
  apply (FloerCountData.classBoundaryIdentity_iff D.counts).2
  intro n X x z B
  rw [quadraticCoefficient_eq_brokenCount, modTwoClassCount_apply]
  apply ZMod.natCast_eq_zero_iff_even.mpr
  obtain ⟨top, charts, hCompact, hT2, _, _, hb⟩ := h n X x z B
  let S := D.PolygonCompactification X x z B
  let : TopologicalSpace S := top
  let : ChartedSpace (EuclideanHalfSpace 1) S := charts
  let : CompactSpace S := hCompact
  let : T2Space S := hT2
  rw [Nat.card_congr (Equiv.ofInjective (Sum.inr : D.BrokenPolygonsInClass X x z B → S)
    Sum.inr_injective), Nat.card_coe_set_eq, ← hb]
  exact ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one

end FloerGeometry
end JainFirst.Floer
