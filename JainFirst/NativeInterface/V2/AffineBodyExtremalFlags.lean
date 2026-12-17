module

public import JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
public import JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence

/-! The external flags at the endpoints of each original input branch
depend only on its planar incidence. -/

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- Replacing the domains keeps the exact leftmost external flag in every branch. -/
theorem leftmostExternal_withComponentDomains (T : DomainTree O) (hT : T.Valid)
    (d : ∀ v, Domain (T.arity v)) (x : T.InputFlag) :
    ((T.withComponentDomains d).leftmostExternal (withComponentDomains_valid hT d) x).val =
      (T.leftmostExternal hT x).val := by
  classical
  conv_lhs => rw [leftmostExternal]
  conv_rhs => rw [leftmostExternal]
  by_cases h : ∃ e, T.nodalInput e = x
  · have h' : ∃ e, (T.withComponentDomains d).nodalInput e = x := h
    simp only [dite_eq_left h', dite_eq_left h]
    exact leftmostExternal_withComponentDomains T hT d (T.firstFlag hT h.choose.succ)
  · have h' : ¬∃ e, (T.withComponentDomains d).nodalInput e = x := h
    simp only [dite_eq_right h', dite_eq_right h]
termination_by T.edges - x.1.val
decreasing_by
  have h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

/-- Replacing the domains keeps the exact rightmost external flag in every branch. -/
theorem rightmostExternal_withComponentDomains (T : DomainTree O) (hT : T.Valid)
    (d : ∀ v, Domain (T.arity v)) (x : T.InputFlag) :
    ((T.withComponentDomains d).rightmostExternal (withComponentDomains_valid hT d) x).val =
      (T.rightmostExternal hT x).val := by
  classical
  conv_lhs => rw [rightmostExternal]
  conv_rhs => rw [rightmostExternal]
  by_cases h : ∃ e, T.nodalInput e = x
  · have h' : ∃ e, (T.withComponentDomains d).nodalInput e = x := h
    simp only [dite_eq_left h', dite_eq_left h]
    exact rightmostExternal_withComponentDomains T hT d (T.lastFlag hT h.choose.succ)
  · have h' : ¬∃ e, (T.withComponentDomains d).nodalInput e = x := h
    simp only [dite_eq_right h', dite_eq_right h]
termination_by T.edges - x.1.val
decreasing_by
  have h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

end JainFirst.NativeInterface.V2.DomainTree
