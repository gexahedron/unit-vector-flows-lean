module

public import JainFirst.Unconditional.CylindricalEndData.Interfaces
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Package K of `cylindrical-test-curves--end-perturbations`: collars exist, inside any neighbourhood

* `endCollar_univ`: the whole target is a collar (no hypothesis), so `EndCollar a U` is satisfiable at every height.
* `smallCollars : SmallCollars G edge hRef upper hUpper hR`: at a height with finite chord carriers, every
  neighbourhood `N` of the set of chord starts of all end indices contains a collar. The set of chord starts is
  finite (a finite union of finite carriers), hence compact; a closed `δ`-thickening inside an open set between it
  and `N` (`IsCompact.exists_cthickening_subset_open`) is closed and contains the open `δ`-thickening, hence every
  chord start in its interior. This is the radius freedom that the regular selection (`end-data-regularity`) uses
  for the escape of nonstationary strips.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.Unconditional.CylindricalEndData

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "P" => originalHeightData hRef upper hUpper

/-- The whole target is a collar at every height. -/
theorem endCollar_univ (a : Dart E → Vec3) : EndCollar G edge hRef upper hUpper hR a univ :=
  ⟨isClosed_univ, fun _ _ ↦ by rw [interior_univ]; exact mem_univ _⟩

/-- **Package K.** Collars inside any neighbourhood of the chord starts. -/
theorem smallCollars : SmallCollars G edge hRef upper hUpper hR := by
  intro a hFinite N hN
  let Z : Set Mₛ :=
    {x | ∃ (i : Finset E × Bool) (g : EndChord G edge hR (P a i) i), g.val chordStart = x}
  have : ∀ i, Finite (EndChord G edge hR (P a i) i) := hFinite
  have hZfin : Z.Finite := by
    have h := Set.finite_range
      (fun g : Σ i : Finset E × Bool, EndChord G edge hR (P a i) i ↦ g.2.val chordStart)
    convert h using 1
    ext x
    simp only [Z, mem_ofPred_eq, mem_range, Sigma.exists]
  obtain ⟨O, hO, hZO, hON⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨δ, hδ, hsub⟩ := hZfin.isCompact.exists_cthickening_subset_open hO hZO
  refine ⟨cthickening δ Z, hsub.trans hON, isClosed_cthickening, fun i g ↦ ?_⟩
  exact interior_maximal (thickening_subset_cthickening δ Z) isOpen_thickening
    (self_subset_thickening hδ Z ⟨i, g, rfl⟩)

end JainFirst.Unconditional.CylindricalEndData
