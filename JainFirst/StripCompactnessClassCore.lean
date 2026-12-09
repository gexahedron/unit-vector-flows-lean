module

public import JainFirst.RelativeEvaluationCore
import all JainFirst.RelativeEvaluationCore
import Mathlib.Topology.Algebra.Order.Field

/-!
# Labelled class and energy bookkeeping for a strip decomposition

A decomposition into strip levels, boundary discs and interior spheres preserves the
relative class if the difference of its labelled chain representatives is the boundary
of a degree-three prism in the labelled cone complex. Every additive evaluation then
adds over all the components. In particular, the area identity converts this class
statement into an exact energy identity.

All chains and the prism equation are explicit arguments. Constructing these prisms for
an analytically extracted stable limit remains open; none of the declarations asserts
that such a prism or a stable limit exists.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter HomologicalComplex
open HomologicalComplex.homotopyCofiber
open scoped BigOperators Topology

namespace JainFirst.StripCompactness

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {ι κ : Type} {X : TopCat.{0}} {L : κ → Set X}

/-- A labelled prism proves the component class sum. The signs on boundary-side chains
are those of `PolygonClass.ofChains`, so the two labels are never identified. -/
theorem class_eq_sum_of_prism [Fintype ι]
    {c : (Cₛ X).X 2} {l : (labelledChains X L).X 1}
    {a : ι → (Cₛ X).X 2} {b : ι → (labelledChains X L).X 1}
    (W : (polygonComplex X L).X 3)
    (hprism :
      inrX (labelledInclusion X L) 2 c - inlX (labelledInclusion X L) 1 2 rfl l -
        ∑ i, (inrX (labelledInclusion X L) 2 (a i) -
          inlX (labelledInclusion X L) 1 2 rfl (b i)) =
        (polygonComplex X L).d 3 2 W) :
    PolygonClass.ofChains L c l = ∑ i, PolygonClass.ofChains L (a i) (b i) := by
  have hW : (polygonComplex X L).pOpcycles 2 ((polygonComplex X L).d 3 2 W) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_pOpcycles]
    rfl
  change (polygonComplex X L).pOpcycles 2
      (inrX (labelledInclusion X L) 2 c - inlX (labelledInclusion X L) 1 2 rfl l) =
    ∑ i : ι, (polygonComplex X L).pOpcycles 2
      (inrX (labelledInclusion X L) 2 (a i) - inlX (labelledInclusion X L) 1 2 rfl (b i))
  rw [← sub_eq_zero, ← map_sum, ← map_sub, hprism, hW]

/-- Every additive evaluation, including relative area and a brane character in additive
notation, is conserved by a labelled prism decomposition. -/
theorem evaluation_eq_sum_of_prism [Fintype ι] {A : Type*} [AddCommMonoid A]
    (w : PolygonClass X L →+ A)
    {c : (Cₛ X).X 2} {l : (labelledChains X L).X 1}
    {a : ι → (Cₛ X).X 2} {b : ι → (labelledChains X L).X 1}
    (W : (polygonComplex X L).X 3)
    (hprism :
      inrX (labelledInclusion X L) 2 c - inlX (labelledInclusion X L) 1 2 rfl l -
        ∑ i, (inrX (labelledInclusion X L) 2 (a i) -
          inlX (labelledInclusion X L) 1 2 rfl (b i)) =
        (polygonComplex X L).d 3 2 W) :
    w (PolygonClass.ofChains L c l) = ∑ i, w (PolygonClass.ofChains L (a i) (b i)) := by
  rw [class_eq_sum_of_prism W hprism, map_sum]

/-- The actual end chains are also conserved. Disc and sphere terms may be included with
zero boundary; matching intermediate chords then cancel inside the displayed sum. -/
theorem boundary_eq_sum_of_prism [Fintype ι]
    {c : (Cₛ X).X 2} {l : (labelledChains X L).X 1}
    {a : ι → (Cₛ X).X 2} {b : ι → (labelledChains X L).X 1}
    (W : (polygonComplex X L).X 3)
    (hprism :
      inrX (labelledInclusion X L) 2 c - inlX (labelledInclusion X L) 1 2 rfl l -
        ∑ i, (inrX (labelledInclusion X L) 2 (a i) -
          inlX (labelledInclusion X L) 1 2 rfl (b i)) =
        (polygonComplex X L).d 3 2 W) :
    PolygonClass.boundary L (PolygonClass.ofChains L c l) =
      ∑ i, PolygonClass.boundary L (PolygonClass.ofChains L (a i) (b i)) :=
  evaluation_eq_sum_of_prism (PolygonClass.boundary L).toAddMonoidHom W hprism

/-- If the geometric energy of every component is its area evaluation, labelled prism
decompositions give eventual exact energy conservation and hence the limiting identity.
The source energies are not assumed to converge, and no energy identity is a prism field. -/
theorem energy_conservation_of_prisms [Fintype ι]
    (area : PolygonClass X L →+ ℝ)
    {c : ℕ → (Cₛ X).X 2} {l : ℕ → (labelledChains X L).X 1}
    {a : ι → (Cₛ X).X 2} {b : ι → (labelledChains X L).X 1}
    {energy : ℕ → ℝ} {componentEnergy : ι → ℝ}
    (henergy : ∀ n, energy n = area (PolygonClass.ofChains L (c n) (l n)))
    (hcomponent : ∀ i, componentEnergy i = area (PolygonClass.ofChains L (a i) (b i)))
    (hprism : ∀ᶠ n in atTop, ∃ W : (polygonComplex X L).X 3,
      inrX (labelledInclusion X L) 2 (c n) - inlX (labelledInclusion X L) 1 2 rfl (l n) -
        ∑ i, (inrX (labelledInclusion X L) 2 (a i) -
          inlX (labelledInclusion X L) 1 2 rfl (b i)) =
        (polygonComplex X L).d 3 2 W) :
    (∀ᶠ n in atTop, energy n = ∑ i, componentEnergy i) ∧
      Tendsto energy atTop (𝓝 (∑ i, componentEnergy i)) := by
  have heq : ∀ᶠ n in atTop, energy n = ∑ i, componentEnergy i := by
    filter_upwards [hprism] with n hn
    obtain ⟨W, hW⟩ := hn
    rw [henergy n, evaluation_eq_sum_of_prism area W hW]
    exact Finset.sum_congr rfl fun i _ ↦ (hcomponent i).symm
  exact ⟨heq, tendsto_const_nhds.congr' (heq.mono fun _ hn ↦ hn.symm)⟩

end JainFirst.StripCompactness
