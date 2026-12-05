module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Construction
public import JainFirst.Pairwise.NativeCylindricalAlignedCongruence

/-!
# One closed frozen set for the whole cylindrical family

The set is exactly the union required by the cylindrical construction: the
closure of the buffered cylindrical free region and the pullback of the
closure of the compact end-variation locus. The latter includes every end
parameter and selected end index; the fixed free region contains every
cylindrical parameter's variation. Thus the set precedes both parameters.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Analysis JainFirst.Floer JainFirst.Pairwise.GraphTrace JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.CylindricalEndData JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Compact" => NativeCylindricalReindex.Compact edge
local notation "Target" => NativeCylindricalAdmissible.Target RD

/-- Variation of the three literal compact end structures, over every
isolated-end parameter and against the original zero-parameter cylinder. -/
def compactVariation (s : Finset E) : Set (ℝ × Compact) :=
  {q | ∃ (p : HilbertParameters) (k : Fin 3),
    (NativeCylindricalAligned.actualCompactEnds edge (references hQ p) s a k).complexStructure.tangentEndomorphism q ≠
      (NativeCylindricalAligned.actualCompactEnds edge (references hQ 0) s a k).complexStructure.tangentEndomorphism q}

/-- The common closed set is fixed before the end-family and cylindrical
parameters. This is the literal set used by the protection and Fredholm
consumers, rather than a separately chosen support. -/
def frozenSet (W : NativeCylindricalTestWindow hR) (s : Finset E) : Set (ℝ × Target) :=
  closure (NativeCylindricalAdmissible.freeRegion RD
    (NativeCylindricalAdmissible.bufferedWindow W)) ∪
    (fun q : ℝ × Target ↦ (q.1, (q.2.1.2, q.2.2))) ⁻¹'
      closure (compactVariation hQ s)

theorem frozenSet_isClosed (W : NativeCylindricalTestWindow hR) (s : Finset E) :
    IsClosed (frozenSet hQ W s) := by
  apply isClosed_closure.union
  exact isClosed_closure.preimage
    (continuous_fst.prodMk (continuous_snd.fst.snd.prodMk continuous_snd.snd))

/-- Off the closure of the variation locus, every literal compact end
structure has its original value, uniformly over both finite labels and p. -/
theorem compactEnds_eq_zero_off_variation (s : Finset E) (q : ℝ × Compact)
    (hq : q ∉ closure (compactVariation hQ s)) (p : HilbertParameters) (k : Fin 3) :
    (NativeCylindricalAligned.actualCompactEnds edge (references hQ p) s a k).complexStructure.tangentEndomorphism q =
      (NativeCylindricalAligned.actualCompactEnds edge (references hQ 0) s a k).complexStructure.tangentEndomorphism q := by
  by_contra h
  exact hq (subset_closure ⟨p, k, h⟩)

/-- Every member equals the SAME zero-parameter cylindrical baseline
outside the SAME closed set, for all end and cylindrical parameters. -/
theorem retainedData_frozen (W : NativeCylindricalTestWindow hR) (s : Finset E)
    (p b : HilbertParameters) (q : ℝ × Target) (hq : q ∉ frozenSet hQ W s) :
    (retainedData hQ W p s b).complexStructure.tangentEndomorphism q =
      (memberCylinder hQ (NativeCylindricalAdmissible.bufferedWindow W) 0 s).complexStructure.tangentEndomorphism q := by
  have hCentral : q ∉ closure (NativeCylindricalAdmissible.freeRegion RD
      (NativeCylindricalAdmissible.bufferedWindow W)) :=
    fun h ↦ hq (Or.inl h)
  have hEnd : (q.1, (q.2.1.2, q.2.2)) ∉ closure (compactVariation hQ s) :=
    fun h ↦ hq (Or.inr h)
  have hFree : q ∉ NativeCylindricalAdmissible.freeRegion RD
      (NativeCylindricalAdmissible.bufferedWindow W) :=
    fun h ↦ hCentral (subset_closure h)
  apply ((retainedFamily hQ W p s).frozen b q (Or.inr hFree)).trans
  exact NativeCylindricalAligned.actualSharedData_tangentEndomorphism_congr_of_lower_eq
    edge (references hQ p) (references hQ 0) s a (R * horizontalTraceRotation.im) q.1 q.2
    (NativeCylindricalAligned.actualCompactLower_eq edge
      (references hQ p) (references hQ 0) rfl a)
    (compactEnds_eq_zero_off_variation hQ s (q.1, (q.2.1.2, q.2.2)) hEnd p)

/-- The baseline in the common frozen-set theorem is exactly the retained
seed cylinder used by the existing analytic end models. -/
theorem retainedData_frozen_seed (W : NativeCylindricalTestWindow hR) (s : Finset E)
    (p b : HilbertParameters) (q : ℝ × Target) (hq : q ∉ frozenSet hQ W s) :
    (retainedData hQ W p s b).complexStructure.tangentEndomorphism q =
      (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im)).complexStructure.tangentEndomorphism q := by
  rw [← memberCylinder_zero hQ (NativeCylindricalAdmissible.bufferedWindow W) s]
  exact retainedData_frozen hQ W s p b q hq

end JainFirst.Unconditional.CylindricalAlignedMembers
