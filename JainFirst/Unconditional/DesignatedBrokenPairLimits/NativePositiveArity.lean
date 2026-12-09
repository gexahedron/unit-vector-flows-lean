module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.NativeNullaryExclusion
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ChainShape
import all JainFirst.NativeInterface.V2.Boundary

/-! Every literal bubble-free retained unary limit has an actual chain
of unary components joined by the native two ordered chord flags. -/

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

/-- The same given bubble-free limit has exactly two chord slots on every
actual component and no ordinary nodal links. Native numbering and full
matched chord paths are read without changing representatives. -/
theorem native_retained_unary_end_chain
    {a b : O} {input output : (D).Generators a b}
    {u : ℕ → (D).Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (hMain : ∀ i, match B.val.component i with | .main .. => True | _ => False)
    (x₀ : M) {c : ℝ} (hc : c ≠ 0) (hH : ∀ t,A.hamiltonian (t,x₀) = c) :
    (∀ v, ((B.val.component v).ends D J).length = 2) ∧
    (∀ e, B.val.link e = .breaking 1 0) ∧
    (∀ e, B.val.parent e = e.castSucc) ∧
    ∀ e : Fin B.val.edges, ∃ y, ((B.val.component e.castSucc).ends D J)[1]? = some y ∧
      ((B.val.component e.succ).ends D J)[0]? = some y := by
  have hArity (i : Fin (B.val.edges+1)) : 2 ≤ ((B.val.component i).ends D J).length := by
    have hi := hMain i
    cases he : B.val.component i with
    | main n Y y z d f =>
      cases n with
      | zero =>
        exact (native_retained_no_nullary_main L A J₀ hJ₀ J h x₀ hc hH i f he).elim
      | succ n =>
        change 2 ≤ (List.ofFn _).length
        rw [List.length_ofFn]
        omega
    | disc _ _ => simp [he] at hi
    | sphere _ _ _ => simp [he] at hi
  exact unary_convergent_end_chain h hArity

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_retained_unary_end_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_retained_unary_end_chain
