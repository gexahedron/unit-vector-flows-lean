module

public import JainFirst.Floer.SpliceProfileUniqueness
import all JainFirst.Floer.SpliceProfileUniqueness
import Lean

/-! Check the full intermediate path and the literal shift in physical
coordinates, allowing two independent cut sequences. -/

namespace JainFirst.Floer.Splice

open Filter

set_option autoImplicit false

local notation "T" => ChordInterval

example {M : Type} [MetricSpace M] {g : ℕ → ℝ → T → M}
    {u v U V : C(T × T, M)} {b B m k : ℕ → ℝ}
    (huv : ∀ t, u (chordFinish, t) = v (chordStart, t))
    (hleft : Tendsto (fun n ↦ m n - 0) atTop atTop)
    (hright : Tendsto (fun n ↦ b n - m n) atTop atTop)
    (he : ∀ ε > 0, ∀ᶠ n in atTop,
      (∀ s ≤ m n, ∀ t, dist (g n s t) (u (stripParameter (s - 0), t)) < ε) ∧
      (∀ s ≥ m n, ∀ t, dist (g n s t) (v (stripParameter (s - b n), t)) < ε))
    (H : Description g U V (fun _ ↦ 0) B k)
    (hn : ∃ (s r : ℝ) (t : T), v (stripParameter s, t) ≠ v (stripParameter r, t)) :
    u = U ∧ (∀ t, v (chordStart, t) = V (chordStart, t)) ∧
      ∃ d : ℝ, ∀ s t, v (stripParameter s, t) = V (stripParameter (s + d), t) := by
  have h : Description g u v (fun _ ↦ 0) b m := ⟨huv, hleft, hright, he⟩
  obtain ⟨hU, d, hV⟩ := h.free_right H hn
  refine ⟨hU, fun t ↦ ?_, d, fun s t ↦ ?_⟩
  · rw [← huv, hU, H.joint]
  · rw [hV, compactStripShift_finite]

end JainFirst.Floer.Splice

#check @JainFirst.Floer.Splice.Description.prescribed
#check @JainFirst.Floer.Splice.Description.free_right
#check @JainFirst.Floer.Splice.Description.free_left
#check @JainFirst.Floer.Splice.Description.opposite

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Floer.SpliceProfileUniqueness
  let required : Array Name := #[`JainFirst.Floer.Splice.Description.prescribed, `JainFirst.Floer.Splice.Description.free_right, `JainFirst.Floer.Splice.Description.free_left, `JainFirst.Floer.Splice.Description.opposite]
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
    logInfo m!"PROFILE_UNIQUENESS_AXIOMS {row.compress}"
  logInfo m!"PROFILE_UNIQUENESS_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
