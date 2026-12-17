module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesCompact
public import JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesMoving
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityPaper
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactIncoming
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback

/-!
# The continuation breaking preglue for every required selected continuation problem

Blueprint action `continuation-maps--breaking-preglue` (lane `continuation_breaking_preglue`).

The required selected continuation problems are the nine constructors of
`NativeSelectedContinuationRegularity.PaperContinuation`, on which `continuation-regularity`
selects one regular member `K.family.data c`. `PaperBreakingPreglue problem` states, for EVERY
member of the problem's stored family (in particular the selected one), every negative and every
positive breaking (a fixed `K`-strip matched at the exact end collar with an endpoint strip of the
end datum), the retained preglue family of `Main` in coordinates chosen once from the end datum and
the matched chord. `paperBreakingPreglue` proves it for every problem. The only hypothesis is the
problem itself together with the retained end family certificate `hQ`, a parameter of the type
`PaperContinuation` (the cylindrical endpoint nondegeneracy is a field of `EndMembers`).
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a

include hQ in
/-- The cylindrical endpoint certificate at every index, read from the retained end family. -/
theorem paperEnd (i : Finset E × Bool) :
    NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (I₁ := nativeStageModel i.1)
      (Physical i) (vertexBraneParam G φ) (nativeTraceEndStageParam hR small edge i) :=
  physicalEnd_of_endMembers G φ hR edge hRef Up hUp a hQ i

/-! ## The incoming constructors -/

section Incoming

variable {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}

/-- Constructor `ordinaryToIncoming`: ordinary member at stage `s` to the physical incoming end
`Physical (s,false)`, boundary sets `G.vertexConstraint`, `(Y (s,false)).support = edgeStage s`. -/
def OrdinaryToIncomingBreakingPreglues (P : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (K : CompactContinuationFamily (P.data s) (Physical (s, false))) (b : Λ) : Prop :=
  CompactFamilyBreakingPreglues K b G.vertexConstraint (Y (s, false)).support
    (stageCoordinatesOn G φ P s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
    (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))

/-- Constructor `incomingToOrdinary`: the reverse direction. -/
def IncomingToOrdinaryBreakingPreglues (P : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (K : CompactContinuationFamily (Physical (s, false)) (P.data s)) (b : Λ) : Prop :=
  CompactFamilyBreakingPreglues K b G.vertexConstraint (Y (s, false)).support
    (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))
    (stageCoordinatesOn G φ P s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)

/-- Constructor `ordinaryToSelectedIncoming`: ordinary member at stage `s` to the selected compact
incoming member `Q.data p (s,false)`. -/
def OrdinaryToSelectedIncomingBreakingPreglues (P : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (p : Λ) (K : CompactContinuationFamily (P.data s) (Q.data p (s, false)))
    (b : Λ) : Prop :=
  CompactFamilyBreakingPreglues K b G.vertexConstraint (Y (s, false)).support
    (stageCoordinatesOn G φ P s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
    (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)

/-- Constructor `selectedIncomingToOrdinary`: the reverse direction. -/
def SelectedIncomingToOrdinaryBreakingPreglues (P : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (p : Λ) (K : CompactContinuationFamily (Q.data p (s, false)) (P.data s))
    (b : Λ) : Prop :=
  CompactFamilyBreakingPreglues K b G.vertexConstraint (Y (s, false)).support
    (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
    (stageCoordinatesOn G φ P s
      (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)

end Incoming

/-! ## The selected moving constructor -/

/-- Constructor `selectedMoving`: the moving-boundary comparison family at the selected cylindrical
member `retainedData hQ W p s b`, at a stage with `edge ∉ s`, member `c`. -/
def SelectedMovingBreakingPreglues (s : Finset E) (he : edge ∉ s) (p b : Λ) (forward : Bool)
    (K : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a
      (retainedData hQ W p s b) forward) (c : Λ) : Prop :=
  BreakingPreglues (K.family.data c) (movingLowerTrack G edge hRef Up hUp WB a forward)
    (fun _ ↦ (upperBrane edge hR s).support) (retainedData hQ W p s b) (retainedData hQ W p s b)
    (movingLowerTrack G edge hRef Up hUp WB a forward chordStart) (upperBrane edge hR s).support
    (movingLowerTrack G edge hRef Up hUp WB a forward chordFinish) (upperBrane edge hR s).support
    (movingCollarCoordinates G φ edge hR hRef Up hUp WB a (paperEnd hQ) _
      (retainedData_hamiltonian_zero hQ W s p b) s he forward chordStart (!forward)
      (track_start_eq G φ edge hR hRef Up hUp WB a forward K.lower_negative_collar))
    (movingCollarCoordinates G φ edge hR hRef Up hUp WB a (paperEnd hQ) _
      (retainedData_hamiltonian_zero hQ W s p b) s he forward chordFinish forward
      (track_finish_eq G φ edge hR hRef Up hUp WB a forward K.lower_positive_collar))

/-! ## Every required selected problem -/

/-- **The recorded statement for one required selected continuation problem**: at every member of
its stored family (the selected regular member included), every negative and positive breaking has
the retained preglue family of `Main` (`NegativeBreakingPreglueAt` / `PositiveBreakingPreglueAt`)
in the coordinates chosen once from the end datum and the matched chord. -/
def PaperBreakingPreglue (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) : Prop :=
  match problem with
  | .ordinary Pm Pp s fam => ∀ b, OrdinaryBreakingPreglues G φ Pm Pp s fam b
  | .compactPhysical i fam => ∀ b,
      CompactPhysicalBreakingPreglues G φ hR edge hRef Up hUp a i (paperEnd hQ i) fam b
  | .compactFinal i fam => ∀ b,
      CompactFinalBreakingPreglues G φ hR edge hRef Up hUp a i (paperEnd hQ i) fam b
  | .ordinaryToIncoming Pord s fam => ∀ b, OrdinaryToIncomingBreakingPreglues hQ Pord s fam b
  | .incomingToOrdinary Pord s fam => ∀ b, IncomingToOrdinaryBreakingPreglues hQ Pord s fam b
  | .selectedCompact pminus pplus i fam => ∀ b,
      SelectedCompactBreakingPreglues G φ hR edge hRef Up hUp a hQ pminus pplus i fam b
  | .ordinaryToSelectedIncoming Pord s p fam => ∀ b,
      OrdinaryToSelectedIncomingBreakingPreglues hQ Pord s p fam b
  | .selectedIncomingToOrdinary Pord s p fam => ∀ b,
      SelectedIncomingToOrdinaryBreakingPreglues hQ Pord s p fam b
  | .selectedMoving s he p bCyl forward fam => ∀ c,
      SelectedMovingBreakingPreglues hQ W s he p bCyl forward fam c

/-- **Action `continuation-maps--breaking-preglue`.** Every required selected continuation problem
(every constructor of `PaperContinuation`, every member of its family, hence the selected regular
one) has, for every allowed breaking, the retained continuation breaking preglue. -/
theorem paperBreakingPreglue (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperBreakingPreglue hQ W ordinaryAxes F aL problem := by
  cases problem with
  | ordinary Pm Pp s K => exact fun b ↦ ordinaryBreakingPreglues G φ Pm Pp s K b
  | compactPhysical i K => exact fun b ↦ compactFamilyBreakingPreglues K b _ _ _ _
  | compactFinal i K => exact fun b ↦ compactFamilyBreakingPreglues K b _ _ _ _
  | ordinaryToIncoming P s K => exact fun b ↦ compactFamilyBreakingPreglues K b _ _ _ _
  | incomingToOrdinary P s K => exact fun b ↦ compactFamilyBreakingPreglues K b _ _ _ _
  | selectedCompact pminus pplus i K => exact fun b ↦ compactFamilyBreakingPreglues K b _ _ _ _
  | ordinaryToSelectedIncoming P s p K =>
      exact fun b ↦ compactFamilyBreakingPreglues K b _ _ _ _
  | selectedIncomingToOrdinary P s p K =>
      exact fun b ↦ compactFamilyBreakingPreglues K b _ _ _ _
  | selectedMoving s he p b forward K =>
      exact fun c ↦ breakingPreglues
        (movingNegativeExactCollar G φ edge hR hRef Up hUp WB a (K.family.exact_negative c)
          forward s K.lower_negative_collar)
        (movingPositiveExactCollar G φ edge hR hRef Up hUp WB a (K.family.exact_positive c)
          forward s K.lower_positive_collar) _ _

end JainFirst.Unconditional.ContinuationBreakingPreglue
