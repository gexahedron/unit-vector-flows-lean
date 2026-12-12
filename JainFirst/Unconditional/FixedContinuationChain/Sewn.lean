module

public import JainFirst.Unconditional.FixedContinuationChain.Transverse
import all JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection

/-! One correction on clocked paths converts every original collared class to the sewn parametrization. -/


@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Pairwise
open JainFirst.Pairwise.TrineThomChain JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Core" D:max => mixedStageCobordismRelativeComplexCore D
local notation "DetCore" D:max => mixedStageCobordismRelativeDeterminantCore D
local notation "Ref" D:max => mixedStageCobordismRelativeReference D
local notation "Q" => squareBoundaryPair

attribute [local instance] complexEuclideanRealInnerProduct


open GraphTrace NativeCylindricalSelectedComparison NativeContinuationBoundaryCollar
open JainFirst.Unconditional.ContinuationCollaredClass
set_option Elab.async false
local notation "side" d:max => ite (d = true) chordFinish chordStart

namespace Piece

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {clock : ChordInterval → ℝ} (hclock : Continuous clock)
  (u : ContinuationStrip D lower upper input output)
  (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
  (U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere)))
  (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
  (hUpper : ∀ c, upper c = U)

local notation "Labels" => stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U
local notation "Cl" => PolygonClass (TopCat.of M) Labels
local notation "Key" => ℝ × (I → M)

theorem sewn_eq (cap : Key → Cl)
    (hcap : ∀ (p : Piece W Labels) d, cap (p.face d) = p.transverse d) :
    actualSewnWholeClass W hclock u L U hLower hUpper =
      actualCollaredClass W hclock u L U hLower hUpper +
        cap (clock chordFinish,fun t ↦ input t) - cap (clock chordStart,fun t ↦ output t) := by
  let p := ofPhysical W hclock u L U hLower hUpper
  have hi : p.face true = (clock chordFinish,fun t ↦ input t) :=
    Prod.ext rfl (funext u.atInput)
  have ho : p.face false = (clock chordStart,fun t ↦ output t) :=
    Prod.ext rfl (funext u.atOutput)
  rw [← hi,← ho,hcap,hcap]
  unfold p
  rw [physical_reparam,physical_reparam]
  exact actualSewnWholeClass_eq_original_add_endCorrections W hclock u L U hLower hUpper

end Piece

end JainFirst.Unconditional.FixedContinuationChain
