module

public import JainFirst.Pairwise.VertexOrderComparison
import all JainFirst.Pairwise.VertexOrderComparison
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Lean

/-! Check an actual transposition, keeping one function from ordered
units to the four-chord matrix and one edge character throughout. -/

open Function Matrix
open scoped BigOperators

namespace JainFirst.Pairwise.VertexOrder

set_option autoImplicit false
set_option maxHeartbeats 850000

local notation "Pair" => Bool × Bool

example {X X' Y V E K : Type} [Field K] [Fintype V] [Fintype X] [DecidableEq X]
    [Fintype X'] [DecidableEq X'] [Fintype Y]
    (e : X ≃ (V → Pair)) (e' : X' ≃ (V → Pair))
    (v : V) (i j : Fin 3) (f : E → Kˣ) (φ ψ : V → Fin 3 → E)
    (fixed : ∀ w, w ≠ v → φ w = ψ w) (change : ψ v = φ v ∘ Equiv.swap i j)
    (M : (Fin 3 → Kˣ) → Matrix Pair Pair K)
    (d h : Matrix X X K) (I : Matrix Y X K) (R : Matrix X Y K)
    (d' h' : Matrix X' X' K) (I' : Matrix Y X' K) (R' : Matrix X' Y K)
    (Q : Matrix Y Y K)
    (chain : Q * I = I * d) (chain' : Q * I' = I' * d')
    (homotopy : R * I = 1 + (d * h + h * d))
    (homotopy' : R' * I' = 1 + (d' * h' + h' * d'))
    (acyclic : ∀ x, ¬ Relation.TransGen (fun u w ↦ (d * h + h * d) w u ≠ 0) x x)
    (acyclic' : ∀ x, ¬ Relation.TransGen (fun u w ↦ (d' * h' + h' * d') w u ≠ 0) x x)
    (card : Nat.card Y ≤ 4 ^ Fintype.card V) :
    let q (r : Fin 3 → Kˣ) := (M r * M r) (false,false) (false,false)
    let coeff (a : Fin 3 → E) := fun k ↦ (f (a k))⁻¹
    d * d = (∑ w, q (coeff (φ w))) • (1 : Matrix X X K) →
    d' * d' = (∑ w, q (coeff (ψ w))) • (1 : Matrix X' X' K) →
    q (coeff (φ v)) = q (coeff (φ v) ∘ Equiv.swap i j) := by
  intro q coeff sq sq'
  classical
  let : Nonempty X := ⟨e.symm (fun _ ↦ (false,false))⟩
  have hc : Fintype.card Y ≤ Fintype.card (V → Pair) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]
    rw [Nat.card_eq_fintype_card] at card
    exact card
  have hr := incidence_order v q (fun w ↦ coeff (φ w)) (fun w ↦ coeff (ψ w))
    (fun w hw ↦ congrArg coeff (fixed w hw)) d h I R d' h' I' R' Q
    chain chain' homotopy homotopy' acyclic acyclic'
    (hc.trans_eq (Fintype.card_congr e).symm)
    (hc.trans_eq (Fintype.card_congr e').symm) sq sq'
  rw [change] at hr
  exact hr

end JainFirst.Pairwise.VertexOrder

#check @JainFirst.Pairwise.VertexOrder.nilpotent_of_acyclic
#check @JainFirst.Pairwise.VertexOrder.comparison_bijective
#check @JainFirst.Pairwise.VertexOrder.incidence_order

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Pairwise.VertexOrderComparison
  let required : Array Name := #[`JainFirst.Pairwise.VertexOrder.nilpotent_of_acyclic, `JainFirst.Pairwise.VertexOrder.comparison_bijective, `JainFirst.Pairwise.VertexOrder.incidence_order]
  unless env.imports.any (fun i ↦ i.module == owner && i.importAll) &&
      env.imports.any (fun i ↦ i.module == owner && i.isExported) do
    throwError "need direct public and import-all views of the implementation"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match full.getModuleIdxFor? name with
    | some idx => if full.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
    | none => acc).qsort Name.quickLt
  for head in required do
    unless names.contains head && exported.contains head && !isPrivateName head do
      throwError m!"missing public theorem from the expected origin: {head}"
    let some (.thmInfo info) := full.find? head
      | throwError m!"expected a theorem: {head}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"open theorem type: {head}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some info := full.find? name
      | throwError m!"missing declaration: {name}"
    if let .axiomInfo _ := info then throwError m!"new axiom: {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError m!"unexpected axiom in {name}: {ax}"
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("required", toJson (required.contains name)), ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"INCIDENCE_ORDER_AXIOMS {row.compress}"
  logInfo m!"INCIDENCE_ORDER_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
