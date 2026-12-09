module

public import JainFirst.StripCompactnessRelativeCyclesCore

/-!
# Comparing integral evaluations on closed labelled classes

When the first integral homology of the ambient space vanishes, an additive
evaluation on closed labelled classes is determined by its restrictions to the
ordinary relative classes of each label. Consequently, two extensions of the
same relative Maslov evaluations give the same difference on classes with
identical end chains. No choice of absolute chord gradings is needed for this
comparison.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst.StripCompactness

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {ι : Type} {X : TopCat.{0}} (L : ι → Set X) [Fintype ι]
  (j₀ : ι) (hX : (Cₛ X).ExactAt 1)
  {A : Type*} [AddCommGroup A]

include j₀ hX

/-- Additive maps on closed labelled classes are determined on the ordinary relative
disc summands. This applies in particular to two integer Maslov evaluations. -/
theorem closedLabelledHom_ext_of_disc
    (μ ν : (PolygonClass.boundary L).ker →+ A)
    (hdisc : ∀ j (B : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)),
      μ ⟨PolygonClass.disc L j B, PolygonClass.boundary_disc L j B⟩ =
        ν ⟨PolygonClass.disc L j B, PolygonClass.boundary_disc L j B⟩) : μ = ν := by
  classical
  ext B
  obtain ⟨a, ha⟩ := exists_disc_sum_of_boundary_eq_zero L j₀ hX B.val B.property
  let d (j : ι) : (PolygonClass.boundary L).ker :=
    ⟨PolygonClass.disc L j (a j), PolygonClass.boundary_disc L j (a j)⟩
  have hB : B = ∑ j, d j := Subtype.ext (by simpa only [Submodule.coe_sum] using ha)
  rw [hB, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hdisc j (a j)

/-- An additive comparison on all labelled classes needs to be checked only on the
ordinary relative classes when it is evaluated on a closed class. -/
theorem labelledHom_eq_on_closed_of_disc
    (μ ν : PolygonClass X L →+ A)
    (hdisc : ∀ j (B : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)),
      μ (PolygonClass.disc L j B) = ν (PolygonClass.disc L j B))
    (B : PolygonClass X L) (hB : PolygonClass.boundary L B = 0) : μ B = ν B := by
  classical
  obtain ⟨a, ha⟩ := exists_disc_sum_of_boundary_eq_zero L j₀ hX B hB
  rw [ha, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hdisc j (a j)

/-- Two extensions of the same relative evaluations give the same difference for
classes with the same actual end chains. -/
theorem labelledHom_sub_eq_of_same_boundary
    (μ ν : PolygonClass X L →+ A)
    (hdisc : ∀ j (B : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)),
      μ (PolygonClass.disc L j B) = ν (PolygonClass.disc L j B))
    (B C : PolygonClass X L) (hBC : PolygonClass.boundary L B = PolygonClass.boundary L C) :
    μ B - μ C = ν B - ν C := by
  rw [← map_sub, ← map_sub]
  exact labelledHom_eq_on_closed_of_disc L j₀ hX μ ν hdisc (B - C)
    (by rw [map_sub, hBC, sub_self])

end JainFirst.StripCompactness
