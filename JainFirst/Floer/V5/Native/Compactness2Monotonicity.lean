module

public import JainFirst.StripCompactnessRelativeCycles
public import JainFirst.StripPrismPeriods
import all JainFirst.RelativeEvaluation

/-!
# Integral Maslov evaluation on closed labelled classes

Common relative monotonicity on the individual labels determines one integer
Maslov homomorphism on the kernel of the actual labelled boundary map. Ambient
first homology zero is sufficient. In particular, no arbitrary extension of a
Maslov homomorphism to open polygon classes is chosen. Area differences of
classes with equal ends are π times this uniquely determined integer.

The local trine, antidiagonal and equator monotonicity theorems are reused by
`StripPrismPeriods`. Their transport to every placed graph brane, the integral
native area/class comparison and the full integer Fredholm comparison remain
separate geometric obligations.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function HomologicalComplex TauCeti
open scoped BigOperators

namespace JainFirst.Floer.V5_1.NativeCompactness

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {ι : Type} {X : TopCat.{0}} (L : ι → Set X)

/-- Closed classes in the actual labelled cone, retaining all decorated labels. -/
abbrev ClosedLabelledClass := (PolygonClass.boundary L).ker

/-- An ordinary relative disc class is canonically a closed labelled class. -/
def closedLabelledDisc (j : ι)
    (z : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)) : ClosedLabelledClass L :=
  ⟨PolygonClass.disc L j z, PolygonClass.boundary_disc L j z⟩

/-- The difference of two classes with identical actual end chains is closed. -/
def closedLabelledDifference (a b : PolygonClass X L)
    (h : PolygonClass.boundary L a = PolygonClass.boundary L b) : ClosedLabelledClass L :=
  ⟨a - b, by change PolygonClass.boundary L (a - b) = 0; rw [map_sub, h, sub_self]⟩

private theorem pi_mul_int_injective :
    Function.Injective (fun k : ℤ ↦ Real.pi * (k : ℝ)) := by
  intro a b h
  exact Int.cast_injective (mul_left_cancel₀ Real.pi_ne_zero h)

variable [Fintype ι] (j₀ : ι) (hX : (Cₛ X).ExactAt 1)
  (area : PolygonClass X L →+ ℝ)
  (μ : ∀ j, ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2) →+ ℤ)
  (hmono : ∀ j z, area (PolygonClass.disc L j z) = Real.pi * (μ j z : ℝ))

include j₀ hX μ hmono in
private theorem closed_period (z : ClosedLabelledClass L) :
    ∃ k : ℤ, area z.val = Real.pi * (k : ℝ) := by
  obtain ⟨a, ha⟩ := StripCompactness.exists_disc_sum_of_boundary_eq_zero L j₀ hX
    z.val z.property
  refine ⟨∑ j, μ j (a j), ?_⟩
  rw [ha, map_sum]
  simp only [hmono, Int.cast_sum, Finset.mul_sum]

/-- The uniquely normalized integer Maslov evaluation on closed labelled classes.
Its additivity is proved from the area homomorphism and `π ≠ 0`. -/
def closedMaslov : ClosedLabelledClass L →+ ℤ where
  toFun z := (closed_period L j₀ hX area μ hmono z).choose
  map_zero' := by
    apply pi_mul_int_injective
    dsimp only
    rw [← (closed_period L j₀ hX area μ hmono 0).choose_spec]
    simp
  map_add' a b := by
    apply pi_mul_int_injective
    dsimp only
    rw [← (closed_period L j₀ hX area μ hmono (a + b)).choose_spec]
    change area (a.val + b.val) = _
    rw [map_add]
    calc
      area a.val + area b.val =
          Real.pi * ((closed_period L j₀ hX area μ hmono a).choose : ℝ) +
            Real.pi * ((closed_period L j₀ hX area μ hmono b).choose : ℝ) :=
        congrArg₂ (· + ·) (closed_period L j₀ hX area μ hmono a).choose_spec
          (closed_period L j₀ hX area μ hmono b).choose_spec
      _ = _ := by push_cast; ring

/-- Monotonicity holds on every closed labelled class, without a decomposition
or a choice of fillings as a theorem hypothesis. -/
theorem area_eq_pi_mul_closedMaslov (z : ClosedLabelledClass L) :
    area z.val = Real.pi * (closedMaslov L j₀ hX area μ hmono z : ℝ) :=
  (closed_period L j₀ hX area μ hmono z).choose_spec

/-- The constructed closed Maslov homomorphism restricts to the prescribed
actual relative Maslov homomorphism on every individual label. -/
theorem closedMaslov_disc (j : ι)
    (z : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)) :
    closedMaslov L j₀ hX area μ hmono (closedLabelledDisc L j z) = μ j z := by
  apply pi_mul_int_injective
  dsimp only
  rw [← area_eq_pi_mul_closedMaslov]
  exact hmono j z

/-- The common relative monotonicity normalization determines the closed Maslov
evaluation uniquely, independently of the label used to absorb absolute classes. -/
theorem closedMaslov_unique (ν : ClosedLabelledClass L →+ ℤ)
    (hν : ∀ z, area z.val = Real.pi * (ν z : ℝ)) :
    closedMaslov L j₀ hX area μ hmono = ν := by
  ext z
  apply pi_mul_int_injective
  dsimp only
  rw [← area_eq_pi_mul_closedMaslov, ← hν]

/-- Equal actual ends give the affine area/index difference formula. This is
monotonicity on a closed difference, with no assertion about absolute polygon indices. -/
theorem area_difference_eq_pi_mul_closedMaslov (a b : PolygonClass X L)
    (h : PolygonClass.boundary L a = PolygonClass.boundary L b) :
    area a - area b = Real.pi *
      (closedMaslov L j₀ hX area μ hmono (closedLabelledDifference L a b h) : ℝ) := by
  exact (map_sub area a b).symm.trans
    (area_eq_pi_mul_closedMaslov L j₀ hX area μ hmono (closedLabelledDifference L a b h))

end JainFirst.Floer.V5_1.NativeCompactness
