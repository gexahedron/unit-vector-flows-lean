module

public import JainFirst.Floer.SplitCohomology

/-!
# A counterexample for arbitrary split product complexes

The periodic tensor unit is a line in even degree. Its tensor square cannot be
identified degreewise with a line in odd degree.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

namespace JainFirst.Floer

/-- Two copies of the even line have no split product comparison with the odd line. -/
theorem splitProductDifferential_counterexample (k : Type) [Field k] :
    let even := (single (ModuleCat k) (ComplexShape.up (ZMod 2)) 0).obj (ModuleCat.of k k)
    let odd := (single (ModuleCat k) (ComplexShape.up (ZMod 2)) 1).obj (ModuleCat.of k k)
    ¬ SplitProductDifferential even even odd := by
  dsimp only
  intro h
  obtain ⟨e⟩ := splitProductIso h
  let e₀ := (eval (ModuleCat k) (ComplexShape.up (ZMod 2)) 0).mapIso (e ≪≫ leftUnitor _)
  let eLine := e₀ ≪≫ singleObjXSelf (ComplexShape.up (ZMod 2)) 0 (ModuleCat.of k k)
  have hzero := isZero_single_obj_X (ComplexShape.up (ZMod 2)) 1 (ModuleCat.of k k) 0 zero_ne_one
  let : Subsingleton k := ModuleCat.subsingleton_of_isZero (hzero.of_iso eLine.symm)
  exact (zero_ne_one : (0 : k) ≠ 1) (Subsingleton.elim _ _)

end JainFirst.Floer
