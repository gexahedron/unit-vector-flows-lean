module

public import JainFirst.DirectTwistMatrices
public import JainFirst.FormalProjectionCorners
import all JainFirst.TorusLaurentComparison

/-! # Direct finite matrix comparisons for split-generator retracts -/

public noncomputable section
namespace JainFirst
open CategoryTheory TauCeti JainFirst.Floer.V3
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {k O : Type} [Field k] [CharP k 2] {Q : ParityLinearQuiver.{0,0,0} k O}
    (C : AInfinityCategory Q) (T : O) (n : ℕ)
local notation "R" => MvPowerSeries (Fin n) k

/-- The formal potential and direct matrix comparisons on pairs of finite
source twists. The source comparison may be composed with transfer to a strong model. -/
def DirectTorusModel : Prop :=
  ∃ (w : R), w.constantCoeff = 0 ∧
    ∀ X : Bool → C.OneSidedTwistedComplex, (∀ i, (X i).BuiltFrom T) →
      Nonempty (DirectTwistMatrices (twistedCategory C) X w)

/-- The four unary comparisons, binary homotopy, and residue-field corner
give the mixed group of the graph retracts. -/
theorem mixed_of_direct_formal_retracts (side : Bool → O) (U : (twistedCategory C).CohomologicalUnits)
    (hgen : TorusSplitGenerates C U T) (model : DirectTorusModel C T n)
    (hself : ∀ i, Nontrivial (C.HomCohomologyZero (side i) (side i))) :
    Nontrivial (C.HomCohomology (side false) (side true)) := by
  obtain ⟨w, hw, twists⟩ := model
  apply mixed_of_twist_corners C T side U hgen _ hself
  intro X built
  obtain ⟨M⟩ := twists X built
  exact M.presentation.exists_corner_of (LaurentCorners.formalCorner n hw
    (M.curvature false) (M.curvature true))

end JainFirst
