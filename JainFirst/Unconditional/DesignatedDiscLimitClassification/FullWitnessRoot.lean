module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BubblesOnFullQuotient
public import JainFirst.Unconditional.DiscLimits.RootedLimits

/-! Use the original outgoing-root condition at the quotient itself.
The exact representative and original convergence gauges are inherited
from FullConverges, without normalization or relabeling of the limit. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.DiscLimits

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

theorem fullConverges_actual_bubbled_outgoing_root
    {n : ℕ} {X : Fin (n+1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    {u : ℕ → D.Configurations X x z} {limit : FullBuilding D J}
    (h : FullConverges D J X x z u limit) (hBubble : HasNativeBubbles limit)
    (hRoot : (FullBuilding.rootEnds D J limit)[0]? = some z.val) :
    ∃ B : ParametrizedBuilding D J, Quotient.mk (buildingSetoid D J) B = limit ∧
      ParametrizedConverges D J X x z u B ∧ (nativeBubbleVertices B).Nonempty ∧
      ((B.val.component 0).ends D J)[0]? = some z.val := by
  obtain ⟨B,hB,hConv,hNative⟩ := fullConverges_actual_bubbled_representative h hBubble
  rw [← hB,rootEnds_mk] at hRoot
  exact ⟨B,hB,hConv,hNative,hRoot⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.fullConverges_actual_bubbled_outgoing_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.fullConverges_actual_bubbled_outgoing_root
