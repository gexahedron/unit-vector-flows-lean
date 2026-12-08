module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.IdentifyAtActualMark
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.OneDiscOriginalChords

/-! The identification is in the actual prescribed source fibre and the
actual output quotient, rather than in a separately labelled shape. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.DiscFaceBuildings

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a,DiscClass (L a) → ℤ}

/-- Exact identification of the given quotient with its designated
same-fibre stationary face. The premise is the actual outgoing-root
criterion, not a hypothesized equality to any designated face. -/
theorem actual_original_fibre_face_of_pruned_disc
    (hI : DiscFaceInputs D J μ)
    {a b k : O} (hab : a ≠ b) {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J} {limit : FullBuilding D J}
    (hLimit : Quotient.mk (buildingSetoid D J) B = limit)
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (hRootSlot : ((B.val.component 0).ends D J)[0]? = some output.val)
    {d : HolomorphicDisc I (L k) (J k)} {vDisc : Fin (B.val.edges+1)}
    (A : NativeOneDiscShape B a b k d vDisc)
    (hμ : μ k d.val.relClass = 2) :
    ∃ f : Floer.V2.StationaryBubbles D J μ 1 ![a,b] (unaryInputs D a b input) output,
      limit = discFaceBuilding μ hI 1 ![a,b] (unaryInputs D a b input) output f := by
  have hRoot := A.main_eq_root_of_outgoing_slot hRootSlot
  have ⟨hi,ho⟩ := A.original_outgoing_incoming hab h
  have hFace := identifies_original_stationary_disc_face_at_actual_mark hI A hRoot hμ
  rw [hLimit] at hFace
  subst input
  subst output
  exact hFace

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.actual_original_fibre_face_of_pruned_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.actual_original_fibre_face_of_pruned_disc
