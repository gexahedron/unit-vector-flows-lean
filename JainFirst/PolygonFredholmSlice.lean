module

public import JainFirst.PolygonFredholmExcision
public import TauCeti.Analysis.Fredholm.LevelSet.Basic

/-!
# The index of an isolated regular orbit from a local slice

An isolated regular level has index zero, by the implicit-function theorem. If a
surjective Fredholm operator splits as a slice derivative and `d` infinitesimal orbit
directions, isolation of the level in that slice gives index `d` for the full operator.
For parametrized polygons the automorphism orbit has dimension three.

The existence of an actual local slice, isolation in it, and annihilation of its orbit
directions are geometric hypotheses. They are not inferred merely from the cardinality
of a quotient fibre or from its declared Fredholm index.
-/

public noncomputable section

open Filter Function Module Set TauCeti
open scoped Topology

namespace JainFirst.PolygonFredholm

variable {E F S P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Isolation of a regular level forces index zero. This is the converse dimension
argument to isolation of an index-zero regular point. -/
theorem index_eq_zero_of_isolated_level {g : S → F} {T : S →L[ℝ] F} {a : S}
    (hg : HasStrictFDerivAt g T a) (hT : T.IsFredholm) (honto : Surjective T)
    (hisolated : ∃ U ∈ 𝓝 a, ∀ s ∈ U, g s = g a → s = a) : T.index = 0 := by
  by_contra hindex
  have hacc := accPt_levelSet_of_index_ne_zero hg (LinearMap.range_eq_top.mpr honto)
    hT.closedComplemented_ker hindex rfl
  obtain ⟨U, hU, huniq⟩ := hisolated
  obtain ⟨s, ⟨hsU, hsg⟩, hsa⟩ := (accPt_iff_nhds.mp hacc) U hU
  exact hsa (huniq s hsU hsg)

omit [CompleteSpace E] in
/-- A regular operator split into a local slice and a finite-dimensional orbit has
index equal to the orbit dimension when the slice level is locally isolated. -/
theorem index_eq_orbit_dimension (D : E →L[ℝ] F) (T : S →L[ℝ] F)
    (e : E ≃L[ℝ] (S × P)) (g : S → F)
    (hlinear : D = (T.coprod (0 : P →L[ℝ] F)).comp e.toContinuousLinearMap)
    (hD : D.IsFredholm) (honto : Surjective D) (hg : HasStrictFDerivAt g T 0)
    (hisolated : ∃ U ∈ 𝓝 (0 : S), ∀ s ∈ U, g s = g 0 → s = 0) :
    D.index = finrank ℝ P := by
  have hcomp : D.comp e.symm.toContinuousLinearMap = T.coprod (0 : P →L[ℝ] F) := by
    rw [hlinear]
    apply ContinuousLinearMap.ext
    intro s
    simp
  have hfred : (T.coprod (0 : P →L[ℝ] F)).IsFredholm := by
    rw [← hcomp]
    exact hD.comp_equiv e.symm
  have hontoT : Surjective T := by
    intro y
    obtain ⟨x, hx⟩ := honto y
    exact ⟨(e x).1, by simpa [hlinear] using hx⟩
  have := hfred.finite_ker
  have : FiniteDimensional ℝ T.ker := FiniteDimensional.of_injective
    (ContinuousLinearMap.kerCoprodHom T (0 : P →L[ℝ] F)).toLinearMap
    (ContinuousLinearMap.kerCoprodHom_injective T (0 : P →L[ℝ] F))
  have hT : T.IsFredholm := ContinuousLinearMap.IsFredholm.of_surjective hontoT
  have hzero := index_eq_zero_of_isolated_level hg hT hontoT hisolated
  have := hT.finite_coker
  rw [hlinear, ContinuousLinearMap.index_comp_equiv,
    ContinuousLinearMap.index_coprod, hzero, zero_add]

omit [CompleteSpace E] in
/-- A three-dimensional polygon automorphism slice gives the required parametrized
index three. The nonlinear slice and its strict derivative are explicit premises. -/
theorem index_eq_three_of_isolated_slice (D : E →L[ℝ] F) (T : S →L[ℝ] F)
    (e : E ≃L[ℝ] (S × (Fin 3 → ℝ))) (g : S → F)
    (hlinear : D = (T.coprod (0 : (Fin 3 → ℝ) →L[ℝ] F)).comp
      e.toContinuousLinearMap)
    (hD : D.IsFredholm) (honto : Surjective D) (hg : HasStrictFDerivAt g T 0)
    (hisolated : ∃ U ∈ 𝓝 (0 : S), ∀ s ∈ U, g s = g 0 → s = 0) : D.index = 3 := by
  simpa using index_eq_orbit_dimension D T e g hlinear hD honto hg hisolated

end JainFirst.PolygonFredholm
