module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryMorseLegCollapse
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinarySphereBudget
import all JainFirst.Floer.StableDiscs

/-! Exclusion of the sphere-only Maslov-four binary boundary candidate
with actual marked native trees, finite or broken links, and the original
field on each arm throughout. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryBinary

open MorseCarriers OrdinaryMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct} {B : Type*}

/-- An actual boundary point on a specified component of a native disc tree. -/
abbrev TreeMark (T : MarkedDiscTree triangle J) :=
  Σ v : Fin (T.nodes + 1), (T.component v).boundary

@[expose] def TreeMark.eval {T : MarkedDiscTree triangle J} (m : TreeMark T) : TrineLevel :=
  ⟨(T.component m.1).toFun m.2, (T.component m.1).eval_mem m.2.property⟩

private theorem TreeMark.eval_eq_treeEval {T : MarkedDiscTree triangle J}
    (h : ∀ v (u : HolomorphicDisc triangleModel triangle J), T.component v = .disc u → ¬ u.val.Nonconstant)
    (m : TreeMark T) : m.eval = T.eval :=
  Subtype.ext (discTree_all_boundaryValues_eq_eval T h m.1 m.2)

/-- A finite collection of native stable maps interleaved with actual
incoming links, all running in the same original Morse model. -/
inductive InputScaffold (T : B → MarkedDiscTree triangle J) (d : ProjectiveDiffeomorph) (i : Fin 4) :
    TrineLevel → Prop where
  | ray {q} (tail : BrokenInput d q i) : InputScaffold T d i q
  | step {q} (b : B) (start finish : TreeMark (T b)) (link : GradientLink d q start.eval)
      (tail : InputScaffold T d i finish.eval) : InputScaffold T d i q

/-- The analogous output arm, read from the core towards the critical end. -/
inductive OutputScaffold (T : B → MarkedDiscTree triangle J) (d : ProjectiveDiffeomorph) (i : Fin 4) :
    TrineLevel → Prop where
  | ray {q} (tail : BrokenOutput d q i) : OutputScaffold T d i q
  | step {q} (b : B) (start finish : TreeMark (T b)) (link : GradientLink d finish.eval q)
      (tail : OutputScaffold T d i start.eval) : OutputScaffold T d i q

variable (T : B → MarkedDiscTree triangle J) (d : ProjectiveDiffeomorph)
  {i : Fin 4} {q : TrineLevel}

/-- Contract all constant map components of the actual incoming scaffold. -/
theorem InputScaffold.toBrokenInput
    (h : ∀ b v (u : HolomorphicDisc triangleModel triangle J),
      (T b).component v = .disc u → ¬ u.val.Nonconstant)
    (a : InputScaffold T d i q) : BrokenInput d q i := by
  induction a with
  | ray a => exact a
  | step b m n link _ ih =>
    have hmn : m.eval = n.eval :=
      (m.eval_eq_treeEval (h b)).trans (n.eval_eq_treeEval (h b)).symm
    exact brokenInput_of_gradientLink d link (hmn.symm ▸ ih)

/-- Contract all constant map components of the actual outgoing scaffold. -/
theorem OutputScaffold.toBrokenOutput
    (h : ∀ b v (u : HolomorphicDisc triangleModel triangle J),
      (T b).component v = .disc u → ¬ u.val.Nonconstant)
    (a : OutputScaffold T d i q) : BrokenOutput d q i := by
  induction a with
  | ray a => exact a
  | step b m n link _ ih =>
    have hmn : m.eval = n.eval :=
      (m.eval_eq_treeEval (h b)).trans (n.eval_eq_treeEval (h b)).symm
    exact brokenOutput_of_gradientLink d link (hmn ▸ ih)

/-- A sphere consuming the full budget is impossible on an actual ordinary
binary limit scaffold in the `(1,2)→0` sector. Every tree keeps its actual
boundary marks and every arm keeps its own model through all its breaks. -/
theorem no_sphere_of_sameField_binary_scaffold [Fintype B]
    (hJ : trineProductForm.Tames J) (T : B → MarkedDiscTree triangle J)
    (hbudget : (∑ b, (T b).energy trineProductForm) ≤ 4 * Real.pi)
    (D : Fin 3 → ProjectiveDiffeomorph) (hD : CommonMinimumBasins D) (a l r : Fin 3)
    (c : B) (out left right : TreeMark (T c))
    (ho : OutputScaffold T (D a) 0 out.eval)
    (hl : InputScaffold T (D l) 1 left.eval) (hr : InputScaffold T (D r) 2 right.eval)
    {b : B} {v : Fin ((T b).nodes + 1)} {s : HolomorphicSphere J}
    (hcomp : (T b).component v = .sphere s) (hs : ∃ x y, s.val x ≠ s.val y) : False := by
  have hconst := discTrees_constantDiscs_of_nonconstantSphere hJ T hbudget hcomp hs
  have hOut := ho.toBrokenOutput T (D a) hconst
  have hLeft := hl.toBrokenInput T (D l) hconst
  have hRight := hr.toBrokenInput T (D r) hconst
  rw [out.eval_eq_treeEval (hconst c)] at hOut
  rw [left.eval_eq_treeEval (hconst c)] at hLeft
  rw [right.eval_eq_treeEval (hconst c)] at hRight
  exact no_brokenPureMorseY_of_commonMinimumBasins D hD a l r ⟨(T c).eval, hOut, hLeft, hRight⟩

end JainFirst.PaperFaithful.Pearl2.OrdinaryBinary
