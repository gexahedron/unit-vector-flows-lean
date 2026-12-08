module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.MainForest
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BubbleLeaf
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.FlagDegree
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.NativeNullaryExclusion
import all JainFirst.NativeInterface.V2.Boundary

/-! There really is a nonconstant bubble in any stable native limit
containing a disc or sphere vertex. It is not enough to read the inductive
tag of an arbitrary one of those vertices (it could be a ghost). -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.DesignatedBrokenPairLimits
open JainFirst.Unconditional.NativeRetainedUnaryGeometry

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

/-- Based on the exact break spine, a genuine zero-ended nonconstant
component of the *given* arbitrary bubbled limit is forced by stability. -/
theorem native_bubbled_limit_has_nonconstant_bubble
    {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    {u : ℕ → D.Configurations X x z} {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X x z u B)
    (hNoOne : ∀ v, ((B.val.component v).ends D J).length ≠ 1)
    (hBubble : ∃ v, ((B.val.component v).ends D J).length = 0) :
    ∃ v, ((B.val.component v).ends D J).length = 0 ∧
      ¬ ∃ a, ∀ w ∈ (B.val.component v).source D J,(B.val.component v).map D J w = a := by
  classical
  obtain ⟨_,_,_,first,hFirst,hImage⟩ := unary_bubbled_main_spine h hNoOne
  let Break := breakingEdges B.val
  let P (v : Fin (B.val.edges+1)) := 0 < ((B.val.component v).ends D J).length
  have hFirstP : P first := by simp [P,hFirst]
  have hB (e : Fin B.val.edges) (he : e ∈ Break) : P (B.val.parent e) ∧ P e.succ := by
    obtain ⟨i,j,hLink⟩ := (mem_breakingEdges B.val e).1 he
    have hl := B.property.2.1 e
    rw [hLink] at hl
    obtain ⟨_,_,q,hi,hj⟩ := hl
    exact ⟨(Nat.zero_le i).trans_lt (List.getElem?_eq_some_iff.1 hi).choose,
      (Nat.zero_le j).trans_lt (List.getElem?_eq_some_iff.1 hj).choose⟩
  have hCount : (Finset.univ.filter P).card = Break.card + 1 := by
    have hc := Finset.card_erase_add_one
      (Finset.mem_filter.2 ⟨Finset.mem_univ first,hFirstP⟩)
    change ((Finset.univ.filter P).erase first).card + 1 =
      (Finset.univ.filter P).card at hc
    rw [← hImage,Finset.card_image_of_injective _ (Fin.succ_injective _)] at hc
    exact hc.symm
  obtain ⟨b,hb⟩ := hBubble
  have hNot : ∃ v, ¬P v := ⟨b,by simp [P,hb]⟩
  obtain ⟨v,hv,hDeg⟩ := native_tree_has_bubble_leaf B.val.parent P Break
    B.property.1 ⟨first,hFirstP⟩ hNot hB hCount
  have hLen : ((B.val.component v).ends D J).length = 0 :=
    Nat.eq_zero_of_not_pos hv
  refine ⟨v,hLen,?_⟩
  intro hConst
  have hDeg' := native_constant_bubble_degree_ge_two B v hLen hConst
  omega

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The no-nullary conclusion is obtained on a bubbled limit at the
actual prescribed incoming/outgoing pair, not by the bubble-free theorem. -/
theorem native_bubbled_limit_no_one_end
    (L' : O → Set M) (A : StripData form) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : form.Compatible J₀) (J' : O → SmoothAlmostComplexStructure I M)
    {a b : O}
    {input output : (geometry L' A J₀ hJ₀).Generators a b}
    {B : ParametrizedBuilding (geometry L' A J₀ hJ₀) J'}
    {u : ℕ → (geometry L' A J₀ hJ₀).Configurations ![a,b]
      (unaryInputs (geometry L' A J₀ hJ₀) a b input) output}
    (h : ParametrizedConverges (geometry L' A J₀ hJ₀) J' ![a,b]
      (unaryInputs (geometry L' A J₀ hJ₀) a b input) output u B)
    (p : M) {c : ℝ} (hc : c ≠ 0) (hH : ∀ t,A.hamiltonian (t,p) = c) :
    ∀ v, ((B.val.component v).ends (geometry L' A J₀ hJ₀) J').length ≠ 1 := by
  intro v hv
  cases he : B.val.component v with
  | main n Y x z d w =>
    rw [he,BuildingComponent.ends,List.length_ofFn] at hv
    have hn : n = 0 := by omega
    subst n
    exact native_retained_no_nullary_main L' A J₀ hJ₀ J' h p hc hH v w he
  | disc a u => simp [he,BuildingComponent.ends] at hv
  | sphere a Q u => simp [he,BuildingComponent.ends] at hv

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubbled_limit_has_nonconstant_bubble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubbled_limit_has_nonconstant_bubble

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubbled_limit_no_one_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubbled_limit_no_one_end
