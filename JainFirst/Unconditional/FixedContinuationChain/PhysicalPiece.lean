module

public import JainFirst.Unconditional.FixedContinuationChain.PieceChain
public import JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection

/-! For an original continuation solution the final prism slice carries its actual signed class. The initial slice reads the state operator in the tapered gauge. -/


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

def ofPhysical : Piece W Labels where
  map := u.map
  clock := clock
  continuous := hclock
  low s := by
    have hl := actualCollaredSquare_lower_mem W hclock u L hLower s
    rw [← originalCollarPrismPush_finish_actual W hclock u L hLower] at hl
    change originalCollarPrismPush W hclock u.map (originalCollarPrism (chordFinish,(s,chordStart)))
      ∈ cobordismFixedBoundaryLower W.outgoingProfile L at hl
    rw [originalCollarPrism_lower] at hl
    exact hl
  high s := by
    have hu := actualCollaredSquare_upper_mem W hclock u L U hLower hUpper s
    rw [← originalCollarPrismPush_finish_actual W hclock u L hLower] at hu
    change originalCollarPrismPush W hclock u.map (originalCollarPrism (chordFinish,(s,chordFinish)))
      ∈ U at hu
    rw [originalCollarPrism_upper] at hu
    exact hu

theorem physical_finish :
    (ofPhysical W hclock u L U hLower hUpper).slice 1 = actualCollaredSquare W hclock u L hLower :=
  originalCollarPrismPush_finish_actual W hclock u L hLower

theorem physical_class :
    (ofPhysical W hclock u L U hLower hUpper).classAt 1 =
      actualCollaredClass W hclock u L U hLower hUpper := by
  unfold classAt actualCollaredClass
  simp only [physical_finish]

theorem indexed_of_slice_eq {B : Bool → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
    (C : MixedStageCobordismRelativeSections ι B)
    (c : (ℝ × (I → M)) → ℝ) (p : Piece W B) {v : C(I × I,M)} {k : ℤ}
    (h : p.slice 0 = v)
    (hi : SquareIndex C v (fun d t ↦ v (side d,t))
      (fun d ↦ c (p.face d) + endAngle C (fun t ↦ v (side d,t))) k) :
    Indexed C c p k := by
  subst v
  exact hi

end Piece


end JainFirst.Unconditional.FixedContinuationChain
