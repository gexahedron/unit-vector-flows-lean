module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.NativePositiveArity
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.UnaryLabelProvenance
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.UnaryRawPositive
public import Mathlib.Data.List.OfFn
import all JainFirst.NativeInterface.V2.Boundary

/-! The full literal original-labelled unary presentation of every
bubble-free retainable limit component, prior to the index argument. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer UnaryStrip JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.NativeRetainedUnaryGeometry

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (L : O → Set M) (A : StripData form)
  (J₀ : SmoothAlmostComplexStructure I M) (hJ₀ : form.Compatible J₀)
  (J : O → SmoothAlmostComplexStructure I M)

local notation "D" => geometry L A J₀ hJ₀

/-- Original marks, ordered branes and positive strip energies,
obtained from the *given* bubble-free parametrized limit. -/
theorem native_retained_unary_presentations
    {a b : O} {input output : (D).Generators a b}
    {u : ℕ → (D).Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (hMain : ∀ i, match B.val.component i with | .main .. => True | _ => False)
    (x₀ : M) {c : ℝ} (hc : c ≠ 0) (hH : ∀ t,A.hamiltonian (t,x₀) = c) :
    Nonempty (∀ i,UnaryComponentPresentation a b (B.val.component i)) := by
  classical
  have hData := markedStripData L A J₀ hJ₀
  obtain ⟨hTwo,hLink,_,_⟩ := native_retained_unary_end_chain L A J₀ hJ₀ J h hMain x₀ hc hH
  have hFlags (i : Fin (B.val.edges+1)) :
      graphFlags B.val.parent Fin.succ B.val.link (fun _ _ ↦ none) i = [] := by
    have hRep (n : ℕ) : (List.replicate n ([] : List (OnePoint ℂ))).flatten = [] := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ,ih]
    simpa only [graphFlags,hLink,Option.toList_none,ite_self,List.nil_append,List.ofFn_const]
      using hRep B.val.edges
  refine ⟨fun i ↦ Classical.choice (show Nonempty (UnaryComponentPresentation a b
    (B.val.component i)) from ?_)⟩
  have hi := hMain i
  have hLen := hTwo i
  have hFin := B.property.2.2.2.1 i
  rw [hFlags] at hFin
  cases he : B.val.component i with
  | main n Y y z d f =>
    have hAr : n + 1 = 2 := by simpa only [he,BuildingComponent.ends,List.length_ofFn] using hLen
    obtain rfl : n = 1 := by omega
    have hLabel := native_unary_labels_of_equation A hData (fun _ _ ↦ rfl) x₀ hc hH h hLink i he
    subst Y
    obtain ⟨p,hp⟩ : ∃ p : (D).Generators a b,y = unaryInputs D a b p := ⟨y 0,by
      funext j
      fin_cases j
      rfl⟩
    subst y
    rw [he] at hFin
    have hPos := native_raw_unary_energy_pos_of_finite_stabilizer hData d f hFin
    let C : (D).Configurations ![a,b] (unaryInputs D a b p) z := ⟨⟨d,f⟩,fun _ ↦ hPos⟩
    exact ⟨⟨p,z,C,rfl⟩⟩
  | disc _ _ => simp [he] at hi
  | sphere _ _ _ => simp [he] at hi

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_retained_unary_presentations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_retained_unary_presentations
