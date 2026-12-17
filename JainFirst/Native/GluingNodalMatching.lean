module

public import JainFirst.PolygonFredholmMatching
public import JainFirst.StripGluingInverse

/-!
# Regularity of a disc node with one evaluation constraint

The geometric targets of critical path 4 are the following, with coherent gluing data.

* For a rigid regular pair of polygons meeting at a transverse corner, construct an
  `R₀` and a homeomorphism `(R₀, ∞) × (rigid pair) → U`, where `U` is an end of the
  one-dimensional solution moduli space with its Gromov topology. Its representatives
  solve the polygon equation, and every sufficiently close solution has unique gluing
  coordinates modulo domain automorphisms.
* For the constant strip at a transverse intersection `p` and a regular Maslov-two
  `J₀`-disc with one boundary point evaluating to `p`, construct the analogous collar.
  The derivative of that single evaluation on the disc kernel must be onto. The
  collar has multiplicity one; the two labelled sides give the curvature coefficient.

The setting is a compact monotone symplectic manifold, in particular `(S²)^N`,
with pairwise transverse polygon corners, zero end Hamiltonians, interior `K`
supported away from the boundary and ends, `J = J₀` on the boundary, and
domain-dependent `J` in the interior. No Morse or pearl data are involved.

These two geometric targets remain open. This module proves their linear nodal
matching step in arbitrary normed spaces. Single-point evaluation regularity means
surjectivity on the kernel of the equation linearization, not just surjectivity on
the space of all sections. It gives regularity, the exact Fredholm index, and a
bounded right inverse for the equation with the evaluation fixed. The same argument
applies to a pair matched at a node when just one component has this regularity.
The operators must still be identified with the geometric Sobolev operators.
-/

public noncomputable section

open Function Module

namespace JainFirst.Native.Gluing

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Evaluation regularity on the solution tangent space is exactly the condition
that equation and evaluation can be solved simultaneously. -/
theorem surjective_equation_evaluation_iff (D : E →L[ℝ] F) (ev : E →L[ℝ] P) :
    Surjective (D.prod ev) ↔ Surjective D ∧ Surjective (ev.domRestrict D.ker) := by
  constructor
  · intro h
    constructor
    · intro y
      obtain ⟨x, hx⟩ := h (y, 0)
      exact ⟨x, congrArg Prod.fst hx⟩
    · intro p
      obtain ⟨x, hx⟩ := h (0, p)
      exact ⟨⟨x, congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩
  · rintro ⟨hD, hev⟩ ⟨y, p⟩
    obtain ⟨x, hx⟩ := hD y
    obtain ⟨k, hk⟩ := hev (p - ev x)
    refine ⟨x + k.val, Prod.ext ?_ ?_⟩
    · change D (x + k.val) = y
      have hkD : D k.val = 0 := k.property
      rw [map_add, hkD, add_zero, hx]
    · change ev (x + k.val) = p
      change ev k.val = p - ev x at hk
      rw [map_add, hk, add_sub_cancel]

/-- Regularity of equation and evaluation implies regularity of the equation
on sections whose evaluation is fixed. -/
theorem surjective_fixedEvaluation (D : E →L[ℝ] F) (ev : E →L[ℝ] P)
    (hD : Surjective D) (hev : Surjective (ev.domRestrict D.ker)) :
    Surjective (D.domRestrict ev.ker) := by
  intro y
  obtain ⟨x, hx⟩ := (surjective_equation_evaluation_iff D ev).2 ⟨hD, hev⟩ (y, 0)
  exact ⟨⟨x, congrArg Prod.snd hx⟩, congrArg Prod.fst hx⟩

/-- A single regular finite-dimensional evaluation subtracts exactly its dimension
from the index. Surjectivity and a bounded right inverse are conclusions. -/
theorem fixedEvaluation_regular [FiniteDimensional ℝ P]
    (D : E →L[ℝ] F) (ev : E →L[ℝ] P) (hFred : D.IsFredholm)
    (hD : Surjective D) (hev : Surjective (ev.domRestrict D.ker)) :
    (D.domRestrict ev.ker).IsFredholm ∧
      Surjective (D.domRestrict ev.ker) ∧
      (D.domRestrict ev.ker).index = D.index - finrank ℝ P ∧
      ∃ Q : F →L[ℝ] ev.ker,
        (D.domRestrict ev.ker).comp Q = ContinuousLinearMap.id ℝ F := by
  have he : Surjective ev := by
    intro p
    obtain ⟨k, hk⟩ := hev p
    exact ⟨k.val, hk⟩
  obtain ⟨hf, hi⟩ := PolygonFredholm.fredholm_index_matching D ev hFred he
  have hs := surjective_fixedEvaluation D ev hD hev
  exact ⟨hf, hs, hi, StripGluing.exists_rightInverse_of_surjective_fredholm _ hf hs⟩

/-- When the pointed disc has the evaluation dimension as index, fixing that
evaluation makes its linearization bijective. Geometric slice and index
identifications are not inferred from the Maslov label alone. -/
theorem fixedEvaluation_bijective [FiniteDimensional ℝ P]
    (D : E →L[ℝ] F) (ev : E →L[ℝ] P) (hFred : D.IsFredholm)
    (hD : Surjective D) (hev : Surjective (ev.domRestrict D.ker))
    (hindex : D.index = finrank ℝ P) :
    Bijective (D.domRestrict ev.ker) := by
  obtain ⟨hf, hs, hi, _⟩ := fixedEvaluation_regular D ev hFred hD hev
  exact (D.domRestrict ev.ker).bijective_of_surjective_of_index_eq_zero hf.finite_ker hs
    (by rw [hi, hindex, sub_self])

section Pair

variable {E' F' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The actual linear matching condition at a boundary node. -/
def nodeDifference (ev : E →L[ℝ] P) (ev' : E' →L[ℝ] P) : (E × E') →L[ℝ] P :=
  ev.comp (ContinuousLinearMap.fst ℝ E E') -
    ev'.comp (ContinuousLinearMap.snd ℝ E E')

/-- Regularity of just one single-point evaluation suffices for the matching
map on the kernel of the broken equation to be onto. -/
theorem surjective_nodeDifference_on_kernel
    (D : E →L[ℝ] F) (D' : E' →L[ℝ] F')
    (ev : E →L[ℝ] P) (ev' : E' →L[ℝ] P)
    (hev : Surjective (ev.domRestrict D.ker)) :
    Surjective ((nodeDifference ev ev').domRestrict (D.prodMap D').ker) := by
  intro p
  obtain ⟨k, hk⟩ := hev p
  refine ⟨⟨(k.val, 0), ?_⟩, ?_⟩
  · change (D k.val, D' 0) = (0, 0)
    have hkD : D k.val = 0 := k.property
    rw [hkD, map_zero]
  · change ev k.val - ev' 0 = p
    change ev k.val = p at hk
    simpa only [map_zero, sub_zero] using hk

/-- A regular broken pair with one regular single-point evaluation has regular
node-matched linearization and the expected index. This includes a regular disc
matched to a constant strip; no multipoint evaluation assumption is used. -/
theorem nodalPair_regular [FiniteDimensional ℝ P]
    (D : E →L[ℝ] F) (D' : E' →L[ℝ] F')
    (ev : E →L[ℝ] P) (ev' : E' →L[ℝ] P)
    (hFred : D.IsFredholm) (hFred' : D'.IsFredholm)
    (hD : Surjective D) (hD' : Surjective D')
    (hev : Surjective (ev.domRestrict D.ker)) :
    let T := (D.prodMap D').domRestrict (nodeDifference ev ev').ker
    T.IsFredholm ∧ Surjective T ∧
      T.index = D.index + D'.index - finrank ℝ P ∧
      ∃ Q : (F × F') →L[ℝ] (nodeDifference ev ev').ker,
        T.comp Q = ContinuousLinearMap.id ℝ (F × F') := by
  have hpair : Surjective (D.prodMap D') := by
    rintro ⟨y, y'⟩
    obtain ⟨x, hx⟩ := hD y
    obtain ⟨x', hx'⟩ := hD' y'
    exact ⟨(x, x'), Prod.ext hx hx'⟩
  obtain ⟨hf, hs, hi, hQ⟩ := fixedEvaluation_regular (D.prodMap D')
    (nodeDifference ev ev') (hFred.prodMap hFred') hpair
    (surjective_nodeDifference_on_kernel D D' ev ev' hev)
  have := hFred.finite_ker
  have := hFred.finite_coker
  have := hFred'.finite_ker
  have := hFred'.finite_coker
  exact ⟨hf, hs, by simpa only [ContinuousLinearMap.index_prodMap] using hi, hQ⟩

end Pair

end JainFirst.Native.Gluing
