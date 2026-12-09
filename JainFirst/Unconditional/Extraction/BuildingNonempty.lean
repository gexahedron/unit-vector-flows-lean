module

public import JainFirst.Unconditional.Extraction.InteriorBuildings
import all JainFirst.NativeInterface.V2.Boundary

/-!
# Gate 3: nonemptiness of the full-building carrier from one configuration

`interiorMap` (and therefore the total face assignment) needs `Nonempty (FullBuilding D J)`
to fill arity zero, which no clause of the consumed acceptance constrains. Any positive-arity
configuration supplies a valid building, its own interior building (under the G3-F1 input
`UnaryComponentStable D J`, used only in arity one). Discharging the instance for the selected
geometry without a configuration (for example from a nonconstant product sphere) is a separate
small obligation recorded in STATE.md.
-/

public noncomputable section

open Function Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- One positive-arity configuration makes the full-building carrier nonempty. -/
theorem nonempty_fullBuilding_of_configuration (hU : UnaryComponentStable D J) {n : ℕ}
    (hn : 0 < n) {X : Fin (n + 1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} (u : D.Configurations X x z) :
    Nonempty (FullBuilding D J) :=
  ⟨interiorBuilding D J hU hn (moduliPoint D X x z u)⟩

end JainFirst.Unconditional.Extraction
