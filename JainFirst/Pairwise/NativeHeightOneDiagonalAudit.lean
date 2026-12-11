module

public import JainFirst.Pairwise.NativeHeightOneDiagonal
import all JainFirst.Pairwise.NativeHeightOneDiagonal
import JainFirst.Pairwise.TrineKleinHilbertHeightFamily
import Lean

/-! Specialize the reversal comparison to both ordered cross-circle pairs on
the selected height family. The finite instances, parameter and character
are identical on the two sides. -/

namespace JainFirst.Pairwise.NativeTorusWeights

open JainFirst.Analysis Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

example {K : Type} [Field K] {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters)
    [rigid : ∀ (input output : HamiltonianChord (F.data a)
      (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)]
    (lambda : Fin 3 → Kˣ) (other : Bool) :
    ∃ c : Kˣ,
      nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda (other, true) (!other, true) =
        (c : K) * nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda
          (!other, false) (other, false) := by
  exact nativeHeightFiniteMatrix_cross_fibre_reversal ε (F.data a) (F.height a)
    (F.antipode a) lambda (other, false) (!other, false)

end JainFirst.Pairwise.NativeTorusWeights

#check @JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeightReversal_cross_fibre_scalar
#check @JainFirst.Pairwise.NativeTorusWeights.nativeHeightReversal_cross_fibre_finite_count
#check @JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_cross_fibre_reversal
#check @JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_eq_zero_of_one_diagonal
#check @JainFirst.Pairwise.NativeTorusWeights.nativeHeightFinite_count_eq_zero_of_one_diagonal

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Pairwise.NativeHeightOneDiagonal
  let required : Array Name := #[`JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeightReversal_cross_fibre_scalar, `JainFirst.Pairwise.NativeTorusWeights.nativeHeightReversal_cross_fibre_finite_count, `JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_cross_fibre_reversal, `JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_eq_zero_of_one_diagonal, `JainFirst.Pairwise.NativeTorusWeights.nativeHeightFinite_count_eq_zero_of_one_diagonal]
  unless env.imports.any (fun i ↦ i.module == owner && i.importAll) &&
      env.imports.any (fun i ↦ i.module == owner && i.isExported) do
    throwError "need direct public and import-all views of the implementation"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match full.getModuleIdxFor? name with
    | some idx => if full.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
    | none => acc).qsort Name.quickLt
  unless (names.filter isPrivateName).size > 0 do
    throwError "expected the private matrix lemma"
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
    logInfo m!"HEIGHT_REVERSAL_AXIOMS {row.compress}"
  logInfo m!"HEIGHT_REVERSAL_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
