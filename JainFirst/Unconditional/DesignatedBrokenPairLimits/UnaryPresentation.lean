module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ChainShape
public import JainFirst.Unconditional.Extraction.StripChain
public import JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts

/-! Recover the exact dependent chord typing of a supplied unary limit
where the actual components have been identified with the original
two branes. The literal main configurations stay unchanged. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- A component presentation is an exact equality of the full
component, including its original domain, maps, and both chord paths. -/
structure UnaryComponentPresentation (a b : O) (c : BuildingComponent D J) where
  input : D.Generators a b
  output : D.Generators a b
  configuration : D.Configurations ![a,b] (unaryInputs D a b input) output
  exact_component : c = configComponent D J configuration

theorem UnaryComponentPresentation.ends
    {c : BuildingComponent D J} (C : UnaryComponentPresentation a b c) :
    c.ends D J = [C.output.val,C.input.val] := by
  exact (congrArg (fun w : BuildingComponent D J ↦ w.ends D J) C.exact_component).trans rfl

theorem UnaryComponentPresentation.energy
    {c : BuildingComponent D J} (C : UnaryComponentPresentation a b c) :
    c.energy D J = C.configuration.val.2.solution.energy := by
  exact (congrArg (fun w : BuildingComponent D J ↦ w.energy D J) C.exact_component).trans rfl

/-- The matching equality follows from the actual full end paths of
this representative. It is not an assumption that the building is
already the designated positive face. -/
theorem native_unary_configurations_match
    {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (C : ∀ i,UnaryComponentPresentation a b (B.val.component i)) :
    (∀ e,B.val.link e = .breaking 1 0) ∧ (∀ e,B.val.parent e = e.castSucc) ∧
      ∀ e : Fin B.val.edges, (C e.castSucc).input = (C e.succ).output := by
  have hLen (i : Fin (B.val.edges+1)) : 2 ≤ ((B.val.component i).ends D J).length := by
    simp [(C i).ends]
  obtain ⟨_,hLink,hParent,hChords⟩ := unary_convergent_end_chain h hLen
  refine ⟨hLink,hParent,fun e ↦ ?_⟩
  obtain ⟨path,hL,hR⟩ := hChords e
  rw [(C e.castSucc).ends] at hL
  rw [(C e.succ).ends] at hR
  change some (C e.castSucc).input.val = some path at hL
  change some (C e.succ).output.val = some path at hR
  exact Subtype.ext ((Option.some_inj.1 hL).trans (Option.some_inj.1 hR).symm)

/-- Read the native energy clause on the exact component configurations,
not on a different choice of representative. This is the conservation
fact directly consumed by the index calculation. -/
theorem native_unary_configurations_energy
    {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (C : ∀ i,UnaryComponentPresentation a b (B.val.component i)) :
    Tendsto (fun n ↦ (u n).val.2.solution.energy) atTop
      (𝓝 (∑ i,(C i).configuration.val.2.solution.energy)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hEnergy,_⟩ := h
  have hEq : B.energy D J = ∑ i,(C i).configuration.val.2.solution.energy :=
    Finset.sum_congr rfl fun i _ ↦ (C i).energy
  rwa [hEq] at hEnergy

/-- In a same-ended source fibre, the actual root output and actual
last input are the prescribed full chord. Even if the two names in
the external slot injection were interchanged, their full path is
the same, so no orientation premise is required in this case. -/
theorem native_unary_same_chord_exterior
    {x : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b x) x}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b x) x u B)
    (C : ∀ i,UnaryComponentPresentation a b (B.val.component i)) :
    x = (C 0).output ∧ (C (Fin.last B.val.edges)).input = x := by
  obtain ⟨hLink,hParent,_⟩ := native_unary_configurations_match h C
  obtain ⟨_,_,_,_,_,_,_,⟨external,_,hExternal,hUnpaired,_⟩,_,_,_,_⟩ := h
  have hPath (i : Fin 2) : D.endPaths ![a,b] (unaryInputs D a b x) x i = x.val := by
    fin_cases i <;> rfl
  have hRoot : ((B.val.component 0).ends D J)[0]? = some (C 0).output.val := by
    rw [(C 0).ends]
    rfl
  have hLast : ((B.val.component (Fin.last B.val.edges)).ends D J)[1]? =
      some (C (Fin.last B.val.edges)).input.val := by
    rw [(C (Fin.last B.val.edges)).ends]
    rfl
  obtain ⟨i,hi⟩ := hUnpaired 0 0 _ hRoot (by
    intro e k l he
    have hh := he.symm.trans (hLink e)
    injection hh with hk hl
    exact ⟨fun hP ↦ Nat.one_ne_zero (hk.symm.trans hP.2),fun hP ↦ Fin.succ_ne_zero e hP.1⟩)
  obtain ⟨j,hj⟩ := hUnpaired (Fin.last B.val.edges) 1 _ hLast (by
    intro e k l he
    have hh := he.symm.trans (hLink e)
    injection hh with hk hl
    refine ⟨fun hP ↦ ?_,fun hP ↦ Nat.zero_ne_one (hl.symm.trans hP.2)⟩
    rw [hParent e] at hP
    exact (Fin.castSucc_lt_last e).ne hP.1)
  have he := hExternal i
  rw [hi,hPath,hRoot] at he
  have hF := hExternal j
  rw [hj,hPath,hLast] at hF
  exact ⟨Subtype.ext (Option.some_inj.1 he).symm,Subtype.ext (Option.some_inj.1 hF)⟩

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_unary_configurations_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_unary_configurations_match

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_unary_configurations_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_unary_configurations_energy

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_unary_same_chord_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_unary_same_chord_exterior
