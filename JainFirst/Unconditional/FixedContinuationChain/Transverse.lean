module

public import JainFirst.Unconditional.FixedContinuationChain.PhysicalPiece
import all JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection

/-! The correction from the literal endpoint-cap parametrization is a single function of the same key as the index correction. No equality of the two collars in the interior is needed. -/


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

section

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R}
  {W : NativeCylindricalTestWindow hR} {L : Bool → Set (Xₘ D)}
  (p : Piece W L)

local notation "Cl" => PolygonClass (TopCat.of (Xₘ D)) L
local notation "Key" => ℝ × (I → Xₘ D)

def transverse (d : Bool) : Cl :=
  signedSquareClass L false true
    ((p.slice 1).comp (squareEndParameterHomotopy retainedSewnParameterHomotopy (side d)))
    (fun τ ↦ by
      change p.slice 1 (side d, retainedSewnParameterHomotopy (τ, 0)) ∈ _
      rw [retainedSewnParameterHomotopy_lower]
      exact p.slice_low 1 (side d))
    (fun τ ↦ by
      change p.slice 1 (side d, retainedSewnParameterHomotopy (τ, 1)) ∈ _
      rw [retainedSewnParameterHomotopy_upper]
      exact p.slice_high 1 (side d))

omit [Fintype D] in
private theorem transverse_congr {f g : C(I × I,Xₘ D)} (h : f = g)
    (hf₀ : ∀ s, f (s,0) ∈ L false) (hf₁ : ∀ s, f (s,1) ∈ L true)
    (hg₀ : ∀ s, g (s,0) ∈ L false) (hg₁ : ∀ s, g (s,1) ∈ L true) :
    signedSquareClass L false true f hf₀ hf₁ = signedSquareClass L false true g hg₀ hg₁ := by
  subst g
  rfl

theorem transverse_eq {p q : Piece W L} {d j : Bool} (h : p.face d = q.face j) :
    p.transverse d = q.transverse j := by
  apply transverse_congr
  apply ContinuousMap.ext
  intro z
  exact DFunLike.congr_fun (path_eq h 1) (retainedSewnParameterHomotopy z)

theorem exists_transverse_cap (W : NativeCylindricalTestWindow hR) (L : Bool → Set (Xₘ D)) :
    ∃ cap : Key → PolygonClass (TopCat.of (Xₘ D)) L, ∀ (p : Piece W L) d,
      cap (p.face d) = p.transverse d := by
  classical
  let R (x : Key) (c : PolygonClass (TopCat.of (Xₘ D)) L) :=
    ∃ (q : Piece W L) (j : Bool), q.face j = x ∧ q.transverse j = c
  refine ⟨fun x ↦ if h : ∃ c, R x c then h.choose else 0,?_⟩
  intro p d
  have h : ∃ c, R (p.face d) c := ⟨_,p,d,rfl,rfl⟩
  simp only [dite_eq_left h]
  obtain ⟨q,j,hq,he⟩ := h.choose_spec
  exact he.symm.trans (transverse_eq hq)

end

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

theorem physical_reparam (d : Bool) :
    (ofPhysical W hclock u L U hLower hUpper).transverse d =
      actualCollarEndCorrection W hclock u L U hLower hUpper (side d) := by
  apply transverse_congr
  rw [physical_finish]

end Piece


end JainFirst.Unconditional.FixedContinuationChain
