module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.UnaryLabels
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.UnaryRawPositive
import all JainFirst.NativeInterface.V2.Boundary

/-! The exact representation used here is the literal filled unary
polygon, including possible stationary ones excluded from Configurations. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.DesignatedBrokenPairLimits
open JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

structure NativeRawUnaryMain (a b : O) (component : BuildingComponent D J) where
  input : D.Generators a b
  output : D.Generators a b
  domain : PolygonDomain 1
  filled : FilledPolygon (D.expand 1 ![a,b] domain) (L ∘ FloerGeometry.sideLabels ![a,b])
    (D.endPaths ![a,b] (unaryInputs D a b input) output)
  actual : component = .main 1 ![a,b] (unaryInputs D a b input) output domain filled

variable {a b : O} {component : BuildingComponent D J}

theorem NativeRawUnaryMain.ends (C : NativeRawUnaryMain a b component) :
    component.ends D J = [C.output.val,C.input.val] := by
  exact (congrArg (fun w : BuildingComponent D J ↦ w.ends D J) C.actual).trans rfl

theorem NativeRawUnaryMain.energy (C : NativeRawUnaryMain a b component) :
    component.energy D J = C.filled.solution.energy := by
  exact (congrArg (fun w : BuildingComponent D J ↦ w.energy D J) C.actual).trans rfl

/-- The exact original equation and two sides of each actual main
component determine the raw native strip, allowing energy zero. -/
theorem native_bubbled_unary_raw_main
    (A : StripData form) (hU : UnaryMarkedStripData D)
    (hA : ∀ a' b',D.pairData a' b' = A)
    (p : M) {c : ℝ} (hc : c ≠ 0) (hH : ∀ t,A.hamiltonian (t,p) = c)
    {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (v : Fin (B.val.edges+1)) (hLen : ((B.val.component v).ends D J).length = 2) :
    Nonempty (NativeRawUnaryMain a b (B.val.component v)) := by
  cases he : B.val.component v with
  | main n Y y z d f =>
    rw [he,BuildingComponent.ends,List.length_ofFn] at hLen
    have hn : n = 1 := by omega
    subst n
    have hY := native_bubbled_unary_labels_of_equation A hU hA p hc hH h v he
    subst Y
    generalize hIn : y 0 = input'
    have hy : y = unaryInputs D a b input' := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hIn
    clear hIn
    subst y
    exact ⟨⟨input',z,d,f,rfl⟩⟩
  | disc a f => simp [he,BuildingComponent.ends] at hLen
  | sphere a Q f => simp [he,BuildingComponent.ends] at hLen

/-- A stationary main in the given building must have an actual ordinary
node. Both of its ends are fixed by every strip translation, so ends
alone do not make its stabilizer finite. -/
theorem native_zero_energy_main_has_ordinary_node
    (hU : UnaryMarkedStripData D) (B : ParametrizedBuilding D J)
    (v : Fin (B.val.edges+1)) (C : NativeRawUnaryMain a b (B.val.component v))
    (hZero : (B.val.component v).energy D J = 0) :
    ∃ e p q, B.val.link e = .node p q ∧ (B.val.parent e = v ∨ e.succ = v) := by
  classical
  by_contra hNo
  have hFlags : graphFlags B.val.parent Fin.succ B.val.link (fun _ _ ↦ none) v = [] := by
    unfold graphFlags
    let block (e : Fin B.val.edges) := (if B.val.parent e = v then
      (match B.val.link e with
        | .node p _ => some p
        | .breaking _ _ => (none : Option (OnePoint ℂ))).toList else []) ++
      (if e.succ = v then
        (match B.val.link e with
        | .node _ q => some q
        | .breaking _ _ => (none : Option (OnePoint ℂ))).toList else [])
    change (List.ofFn block).flatten = []
    have hBlocks : block = fun _ ↦ [] := by
      funext e
      unfold block
      cases he : B.val.link e with
      | breaking i j => simp
      | node p q =>
        have hl : B.val.parent e ≠ v := fun hv ↦ hNo ⟨e,p,q,he,Or.inl hv⟩
        have hr : e.succ ≠ v := fun hv ↦ hNo ⟨e,p,q,he,Or.inr hv⟩
        simp [hl,hr]
    rw [hBlocks]
    simp
  have hFin := B.property.2.2.2.1 v
  rw [hFlags,C.actual] at hFin
  have hPos := native_raw_unary_energy_pos_of_finite_stabilizer hU C.domain C.filled hFin
  exact hPos.ne' (C.energy.symm.trans hZero)

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubbled_unary_raw_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubbled_unary_raw_main

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_zero_energy_main_has_ordinary_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_zero_energy_main_has_ordinary_node
