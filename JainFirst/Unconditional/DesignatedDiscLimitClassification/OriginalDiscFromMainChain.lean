module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.OneDiscOriginalChords
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.StationaryMarks
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.OrderedRawMain
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeBubbleMass
import all JainFirst.NativeInterface.V2.Boundary

/-! Final pruning uses the actual raw maps of the original matched
chain, not an independent choice of principal presentation. Both full
chord equalities survive, with no root-order requirement. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

theorem native_pruned_exact_disc_from_original_chain
    {a b k : O} (hab : a ≠ b) {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (hU : JainFirst.Unconditional.Extraction.UnaryMarkedStripData D)
    (hNoOne : ∀ v, ((B.val.component v).ends D J).length ≠ 1)
    (C : NativeBubbledMainChain (a := a) (b := b) B input output) (hZero : ∀ i, (C.strip i).energy = 0)
    {vDisc : Fin (B.val.edges+1)} {d : HolomorphicDisc I (L k) (J k)}
    (hDisc : B.val.component vDisc = .disc k d)
    (hOther : ∀ v, v ≠ vDisc → v ∈ nativeBubbleVertices B → NativeConstantComponent (B.val.component v)) :
    input = output ∧ Nonempty (NativeOneDiscShape B a b k d vDisc) := by
  have hMain (v : Fin (B.val.edges+1)) (hv : ((B.val.component v).ends D J).length = 2) :
      Nonempty (NativeRawUnaryMain a b (B.val.component v)) := by
    obtain ⟨i,rfl⟩ := (C.contains_all v).2 hv
    exact ⟨C.raw i⟩
  have hCompZero (v : Fin (B.val.edges+1)) (hv : ((B.val.component v).ends D J).length = 2) :
      (B.val.component v).energy D J = 0 := by
    obtain ⟨i,rfl⟩ := (C.contains_all v).2 hv
    exact (C.physical_energy i).symm.trans (hZero i)
  obtain ⟨A⟩ := native_prune_saturated_bubbled_limit h hU hNoOne hMain hCompZero vDisc k d hDisc
    (fun v hne hLen ↦ hOther v hne ((mem_nativeBubbleVertices B v).2 hLen))
  obtain ⟨hIn,hOut⟩ := A.original_outgoing_incoming hab h
  have hDiag := (raw_unary_stationary_surface_map hU A.strip A.main_energy_zero).1
  exact ⟨hIn.symm.trans (hDiag.trans hOut),⟨A⟩⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_pruned_exact_disc_from_original_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_pruned_exact_disc_from_original_chain
