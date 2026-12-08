module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ProperIndex
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ExteriorOrientation
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

/-! The canonical retained proper-stage specialization. It uses
the published unary geometry and its original homeomorphism, with
no transported auxiliary chart or presumed orientation. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Pairwise
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance retainedProperExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace RetainedProper

open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {δ : ℝ} (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
  {s : Finset E} (hs : s ≠ ∅)

local notation "D" => geometry G φ P s
local notation "X" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)
local notation "toV" => toStrip G φ P s

include hRegular

/-- At the original proper stage from the paper, the literal given
original-label unary presentation of the full limit has two rigid
levels. Both external chords are recovered from the original labelled
geometry, not assumed in the classification theorem. -/
theorem indexTwo_given_full_limit
    {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (geometry G φ P s).Configurations X (unaryInputs D none (some s) input) output}
    {T : FullBuilding D J} {B : ParametrizedBuilding D J}
    (hT : Quotient.mk _ B = T)
    (h : ParametrizedConverges D J X (unaryInputs D none (some s) input) output u B)
    (hEdge : 0 < B.val.edges)
    (C : ∀ i,UnaryComponentPresentation none (some s) (B.val.component i))
    (hSource : ∀ n,(selectedSection G φ P hw hs (toV input output (u n)).val).linearization.index = 2) :
    let v := fun i ↦ toV (C i).input (C i).output (C i).configuration
    B.val.edges = 1 ∧ FullConverges D J X (unaryInputs D none (some s) input) output u T ∧
      output = (C 0).output ∧ (C (Fin.last B.val.edges)).input = input ∧
      (∀ e,B.val.link e = .breaking 1 0 ∧ B.val.parent e = e.castSucc ∧
        (C e.castSucc).input = (C e.succ).output) ∧
      ∀ i, (selectedSection G φ P hw hs (v i).val).linearization.index = 1 ∧
        IsOpen (Set.singleton (stripPoint (P.data s) (C i).input (C i).output (v i))) ∧
        IsOpen (Set.singleton (moduliPoint D X
          (unaryInputs D none (some s) (C i).input) (C i).output (C i).configuration)) := by
  let src n := toV input output (u n)
  let v i := toV (C i).input (C i).output (C i).configuration
  obtain ⟨hOut,hIn⟩ := native_unary_exterior_of_distinct_labels (by simp) h C
  obtain ⟨hLink,hParent,hMatch⟩ := native_unary_configurations_match h C
  have he := native_unary_configurations_energy h C
  have hU (n : ℕ) : (src n).val.energy = (u n).val.2.solution.energy :=
    (readback G φ P s input output (u n)).2.1
  have hV (i : Fin (B.val.edges+1)) : (v i).val.energy = (C i).configuration.val.2.solution.energy :=
    (readback G φ P s (C i).input (C i).output (C i).configuration).2.1
  have hEnergy : Tendsto (fun n ↦ (src n).val.energy) atTop (𝓝 (∑ i,(v i).val.energy)) := by
    simpa only [hU,hV] using he
  obtain ⟨hn,hEach⟩ := proper_stage_indexTwo_given_matched_levels G φ P hw hRegular hs
    (fun n ↦ (src n).val) hSource hEdge (fun i ↦ (C i).input) (fun i ↦ (C i).output)
    (fun i ↦ (v i).val) (fun i ↦ (v i).property) hOut hMatch hIn hEnergy
  refine ⟨hn,⟨B,hT,h⟩,hOut,hIn,fun e ↦ ⟨hLink e,hParent e,hMatch e⟩,fun i ↦ ?_⟩
  let e := quotientHomeomorph G φ P s (C i).input (C i).output
  let q := moduliPoint D X (unaryInputs D none (some s) (C i).input) (C i).output (C i).configuration
  have heq : e q = stripPoint (P.data s) (C i).input (C i).output (v i) :=
    quotientHomeomorph_apply G φ P s (C i).input (C i).output (C i).configuration
  have hEq : e ⁻¹' (Set.singleton (e q)) = Set.singleton q := by
    ext x'
    change e x' = e q ↔ x' = q
    exact e.injective.eq_iff
  have hi : IsOpen (Set.singleton (e q)) := heq.symm ▸ (hEach i).2
  exact ⟨(hEach i).1,(hEach i).2,Eq.mp (congrArg IsOpen hEq) (e.continuous.isOpen_preimage _ hi)⟩

end RetainedProper
end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedProper.indexTwo_given_full_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.RetainedProper.indexTwo_given_full_limit
