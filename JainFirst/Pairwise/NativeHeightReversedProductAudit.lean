module

public import JainFirst.Pairwise.NativeHeightReversedProduct
import all JainFirst.Pairwise.NativeHeightReversedProduct
import JainFirst.Pairwise.TrineKleinHilbertHeightFamily
import Lean

/-! Read back the four entries on exactly the chosen family member. -/

namespace JainFirst.Pairwise.NativeTorusWeights

open JainFirst.Analysis Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

example {K : Type} [Field K] {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters)
    [rigid : ∀ (input output : HamiltonianChord (F.data a)
      (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)]
    (lambda : Fin 3 → Kˣ) :
    let M := nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda
    M (true, false) (false, false) * M (false, false) (true, false) =
      M (true, true) (false, true) * M (false, true) (true, true) := by
  exact nativeHeightFiniteMatrix_reversed_product ε (F.data a) (F.height a)
    (F.antipode a) lambda false

end JainFirst.Pairwise.NativeTorusWeights

#check @JainFirst.Pairwise.NativeTorusWeights.nativeHeightReversal_pair_weight
#check @JainFirst.Pairwise.NativeTorusWeights.nativeHeightReversal_pair_count
#check @JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_reversed_product

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Pairwise.NativeHeightReversedProduct
  let required : Array Name := #[`JainFirst.Pairwise.NativeTorusWeights.nativeHeightReversal_pair_weight, `JainFirst.Pairwise.NativeTorusWeights.nativeHeightReversal_pair_count, `JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_reversed_product]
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
    logInfo m!"HEIGHT_PAIR_AXIOMS {row.compress}"
  logInfo m!"HEIGHT_PAIR_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
