module

public import JainFirst.Floer.ParametricStripModuli
public import JainFirst.PSSClassCounts
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# The selected coefficient along an ordinary vertex family

The solution spaces in this file are subtypes of the native parameter-dependent
translation quotient. Their topology is inherited from parameters and actual
compactified strip maps. The prescribed boundary consists of the two ordinary
endpoint fibres and two local arcs followed by each actual index-zero slide.
Paper arrows run in increasing longitudinal order: `i → j` has negative
end `x i` and positive end `x j`. Native `input` is the positive end, so
the underlying native chord arguments are deliberately reversed.

A compactification of each weight fibre, with exactly those ends, makes the
endpoint weighted counts equal. Only equal weights of the two local arcs are
used; equality of their relative homotopy classes is not assumed. Construction
of the compactification, its exact gluing description, and finiteness of the
rigid endpoint and slide spaces remain explicit hypotheses.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise

section WeightedBoundary

variable {A B C R : Type*} [CommRing R] [CharP R 2]

/-- Even cardinality in every weight fibre makes the finite weighted sum
zero. The label is the weight itself, so no class-refined cancellation is
required. -/
theorem weighted_sum_zero_of_boundary_compactification [Fintype A]
    (Interior : R → Type*) [∀ w, TopologicalSpace (Interior w)]
    (weight : A → R) (hc : PSS.BoundaryCompactification Interior weight) :
    ∑ a, weight a = 0 := by
  classical
  have hz := PSS.classCount_zero_of_boundaryEven weight
    (PSS.boundaryEven_of_compactification Interior weight hc)
  have hsum : Floer.modTwoClassCount weight =
      ∑ a : A, AddMonoidAlgebra.single (weight a) (1 : ZMod 2) := by
    unfold Floer.modTwoClassCount
    rw [Subsingleton.elim (Fintype.ofFinite A) (inferInstance : Fintype A)]
  rw [hsum] at hz
  let ev : AddMonoidAlgebra (ZMod 2) R →+ R :=
    AddMonoidAlgebra.liftNC (ZMod.castHom (dvd_refl 2) R).toAddMonoidHom
      (fun w : Multiplicative R ↦ w.toAdd)
  have heval := congrArg ev hz
  simpa [ev] using heval

/-- A pair of equal-weight broken ends for each slide cancels, leaving
equality of the endpoint sums. -/
theorem weighted_endpoints_eq_of_paired_compactification
    [Fintype A] [Fintype B] [Fintype C]
    (Interior : R → Type*) [∀ w, TopologicalSpace (Interior w)]
    (left : A → R) (right : B → R) (broken : Bool × C → R)
    (hpair : ∀ c, broken (true, c) = broken (false, c))
    (hc : PSS.BoundaryCompactification Interior
      (Sum.elim (Sum.elim left right) broken)) :
    ∑ a, left a = ∑ b, right b := by
  have hbroken : ∑ p : Bool × C, broken p = 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [hpair]
    exact CharTwo.add_self_eq_zero _
  have hz := weighted_sum_zero_of_boundary_compactification Interior
    (Sum.elim (Sum.elim left right) broken) hc
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hz
  rw [hbroken, add_zero] at hz
  exact CharTwo.add_eq_zero.mp hz

end WeightedBoundary

section NativeVertex

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  (D : ℝ → Floer.StripData form)
  (x : ∀ r, Fin 4 → Floer.HamiltonianChord (D r) L₀ L₁)

open Floer

/-- A representative of the paper arrow `i → j`: negative end `x i`,
positive end `x j`, hence native input `x j` and native output `x i`. -/
abbrev vertexParametricStrip (i j : Fin 4) :=
  ParametricStrip D (fun r ↦ x r j) (fun r ↦ x r i)

/-- The paper source is literally the negative compactified end. -/
@[simp] theorem vertexParametricStrip_atSource {i j : Fin 4}
    (u : vertexParametricStrip D x i j) (t : ChordInterval) :
    u.strip.map (chordStart, t) = (x u.parameter i).val t := u.strip.atOutput t

/-- The paper target is literally the positive compactified end. -/
@[simp] theorem vertexParametricStrip_atTarget {i j : Fin 4}
    (u : vertexParametricStrip D x i j) (t : ChordInterval) :
    u.strip.map (chordFinish, t) = (x u.parameter j).val t := u.strip.atInput t

/-- The native ordinary family for the paper arrow `i → j`, with its
native input/output arguments in positive-end/negative-end order. -/
abbrev vertexParametricModuli (i j : Fin 4) :=
  ParametricStripModuli D (fun r ↦ x r j) (fun r ↦ x r i)

variable (index : ∀ i j, vertexParametricModuli D x i j → ℤ)

/-- An ordinary index fibre at a prescribed parameter, embedded in the
native parameter-dependent quotient by `ofFiber`. -/
abbrev vertexOrdinaryIndexFiber (i j : Fin 4) (d : ℤ) (r : ℝ) :=
  {q : StripModuli (x r j) (x r i) //
    index i j (ParametricStripModuli.ofFiber r q) = d}

/-- The actual index-zero `m₊ → M₋` strips at interior parameter values. -/
abbrev vertexParametricSlide :=
  {q : vertexParametricModuli D x 1 2 //
    index 1 2 q = 0 ∧ q.parameter ∈ Ioo (0 : ℝ) 1}

variable {R : Type*} (weight : ∀ i j, vertexParametricModuli D x i j → R)

/-- The actual unbroken interior at one weight, with the inherited native
quotient topology. -/
abbrev vertexParametricWeightInterior (w : R) :=
  {q : vertexParametricModuli D x 0 2 //
    index 0 2 q = 1 ∧ q.parameter ∈ Ioo (0 : ℝ) 1 ∧ weight 0 2 q = w}

/-- The weight of an actual ordinary strip viewed in its native family. -/
def vertexOrdinaryFiberWeight (i j : Fin 4) (d : ℤ) (r : ℝ)
    (q : vertexOrdinaryIndexFiber D x index i j d r) : R :=
  weight i j (ParametricStripModuli.ofFiber r q.val)

/-- The exact endpoint and broken types required by the selected
one-dimensional compactification. -/
abbrev vertexParametricBoundary :=
  (vertexOrdinaryIndexFiber D x index 0 2 1 0 ⊕
    vertexOrdinaryIndexFiber D x index 0 2 1 1) ⊕
    (Bool × vertexParametricSlide D x index)

variable [CommRing R] [CharP R 2]
  (arcs : ∀ r, Bool ≃ vertexOrdinaryIndexFiber D x index 0 1 1 r)

/-- The weight of each prescribed broken pair is the product of the two
actual ordinary strip weights. -/
def vertexParametricBrokenWeight (p : Bool × vertexParametricSlide D x index) : R :=
  vertexOrdinaryFiberWeight D x index weight 0 1 1 p.2.val.parameter
      (arcs p.2.val.parameter p.1) * weight 1 2 p.2.val

/-- All specified boundary ends carry their actual endpoint or product
weights. -/
def vertexParametricBoundaryWeight : vertexParametricBoundary D x index → R :=
  Sum.elim (Sum.elim
    (vertexOrdinaryFiberWeight D x index weight 0 2 1 0)
    (vertexOrdinaryFiberWeight D x index weight 0 2 1 1))
    (vertexParametricBrokenWeight D x index weight arcs)

/-- The selected coefficient is invariant along an ordinary path whenever
its native weight fibres have the indicated compactification and gluing.
No continuation solution space or continuation operator enters the statement. -/
theorem nativeVertexParametric_endpoint_count_eq
    [Fintype (vertexOrdinaryIndexFiber D x index 0 2 1 0)]
    [Fintype (vertexOrdinaryIndexFiber D x index 0 2 1 1)]
    [Fintype (vertexParametricSlide D x index)]
    (harcs : ∀ r, r ∈ Ioo (0 : ℝ) 1 →
      vertexOrdinaryFiberWeight D x index weight 0 1 1 r (arcs r true) =
        vertexOrdinaryFiberWeight D x index weight 0 1 1 r (arcs r false))
    (hc : PSS.BoundaryCompactification
      (vertexParametricWeightInterior D x index weight)
      (vertexParametricBoundaryWeight D x index weight arcs)) :
    ∑ q : vertexOrdinaryIndexFiber D x index 0 2 1 0,
        vertexOrdinaryFiberWeight D x index weight 0 2 1 0 q =
      ∑ q : vertexOrdinaryIndexFiber D x index 0 2 1 1,
        vertexOrdinaryFiberWeight D x index weight 0 2 1 1 q := by
  apply weighted_endpoints_eq_of_paired_compactification
    (vertexParametricWeightInterior D x index weight)
    (vertexOrdinaryFiberWeight D x index weight 0 2 1 0)
    (vertexOrdinaryFiberWeight D x index weight 0 2 1 1)
    (vertexParametricBrokenWeight D x index weight arcs)
  · intro q
    unfold vertexParametricBrokenWeight
    rw [harcs q.val.parameter q.property.2]
  · exact hc

end NativeVertex
end JainFirst.Pairwise
