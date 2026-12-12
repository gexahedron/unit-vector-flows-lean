module

public import JainFirst.Pairwise.PairSquareSupport
import all JainFirst.Pairwise.PairSquareSupport
import JainFirst.Pairwise.NativeLabelEquiv
import JainFirst.Pairwise.TrineHeightChords
import JainFirst.Pairwise.VertexInvariantQuadratic
import Lean

/-! Fix the original four labels, and use the exact six-term expression
from the following action. The assignment of the three units varies only
after choosing the binary coefficients. -/

open TauCeti
open scoped BigOperators Classical

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.V4 Floer.SplitProduct TrineAmbient PairSquare

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

example (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (rigid : ∀ x y : PairSquare.Chord D, Fintype (IsolatedStrip x y)) :
    let ch := (prescribedHeightChordEquiv D ε hH hε hπ).trans nativeLabelChordEquiv
    let a := ch (false,false)
    ∀ indexTwo : StripModuli a a → Prop,
      Ends indexTwo (fun q ↦ q.polygonClass) (total (a := a)) Minimal →
      ∃ c d : Fin 3 → ZMod 2, ∀ (K : Type) [Field K] [CharP K 2] (x : Fin 3 → Kˣ),
        (∑ z : Bool × Bool, weighted rigid x a (ch z) * weighted rigid x (ch z) a) =
          VertexQuadratic.sixTerms c d (x 0 : K) (x 1) (x 2) := by
  intro ch a idx ends
  let : Fintype (PairSquare.Chord D) := Fintype.ofEquiv _ ch
  obtain ⟨c, d, h⟩ := pairSquare_six_terms rigid a idx ends
  refine ⟨c, d, fun K _ _ x ↦ ?_⟩
  exact (ch.sum_comp (fun z ↦ weighted rigid x a z * weighted rigid x z a)).trans (h K x)

end JainFirst.Pairwise.NativeTorusWeights

#check @JainFirst.Pairwise.NativeTorusWeights.pairSquare_degree_support
set_option pp.proofs true in
#check @JainFirst.Pairwise.NativeTorusWeights.pairSquare_six_terms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Pairwise.PairSquareSupport
  let required : Array Name := #[`JainFirst.Pairwise.NativeTorusWeights.pairSquare_degree_support, `JainFirst.Pairwise.NativeTorusWeights.pairSquare_six_terms]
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
    logInfo m!"PAIR_SQUARE_AXIOMS {row.compress}"
  logInfo m!"PAIR_SQUARE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
