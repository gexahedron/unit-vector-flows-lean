module

public import JainFirst.Floer.SpliceDistance
import all JainFirst.Floer.SpliceDistance
import Lean

/-! Test the original compact squares in a chart given only at the
chord, then check every constant from the implementation. -/

namespace JainFirst.Floer.Splice

open Filter Set
open scoped Topology

set_option autoImplicit false

local notation "T" => ChordInterval

example {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : C(T × T, M)) (c : C(T, M))
    (hu : ∀ t, u (chordFinish, t) = c t) (hv : ∀ t, v (chordStart, t) = c t)
    (F : T → M → E) (G : T → E → M)
    (hF : ∀ t, ContinuousAt (Function.uncurry F) (t, c t))
    (hG : ∀ t, ContinuousAt (Function.uncurry G) (t, 0))
    (hzero : ∀ t, F t (c t) = 0) (hback : ∀ t, G t 0 = c t)
    (l r m : ℕ → ℝ)
    (hl : Tendsto (fun n ↦ m n - l n) atTop atTop)
    (hr : Tendsto (fun n ↦ r n - m n) atTop atTop)
    (w : ℕ → ℝ → T → M) (g : ℕ → C(T × T, M))
    (hL : ∀ n s, s < m n - 1 → ∀ t, w n s t = u (stripParameter (s - l n), t))
    (hR : ∀ n s, m n + 1 < s → ∀ t, w n s t = v (stripParameter (s - r n), t))
    (hband : ∀ n, ∀ s ∈ Icc (m n - 1) (m n + 1), ∀ t, ∃ a b : ℝ,
      |a| ≤ 1 ∧ |b| ≤ 1 ∧ w n s t =
        G t (a • F t (u (stripParameter (s - l n), t)) +
          b • F t (v (stripParameter (s - r n), t))))
    (hc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s t,
      dist (g n (stripParameter s, t)) (w n s t) < ε) :
    Tendsto (fun n ↦
      sSup {d : ℝ | ∃ s ≤ m n, ∃ t,
        d = dist (g n (stripParameter s, t)) (u (stripParameter (s - l n), t))} +
      sSup {d : ℝ | ∃ s ≥ m n, ∃ t,
        d = dist (g n (stripParameter s, t)) (v (stripParameter (s - r n), t))}) atTop (𝓝 0) :=
  splice_distance (g := fun n s t ↦ g n (stripParameter s, t)) (w := w) hu hv hl hr
    (Tube.ofContinuous c F G hF hG hzero hback) 1 1 zero_lt_one
    (Eventually.of_forall hL) (Eventually.of_forall hR) (Eventually.of_forall hband)
    zero_le_one hc

end JainFirst.Floer.Splice

#check @JainFirst.Floer.Splice.half_strip_limits
#check @JainFirst.Floer.Splice.splice_distance

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Floer.SpliceDistance
  let required : Array Name := #[`JainFirst.Floer.Splice.half_strip_limits, `JainFirst.Floer.Splice.splice_distance]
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
    logInfo m!"SPLICE_DISTANCE_AXIOMS {row.compress}"
  logInfo m!"SPLICE_DISTANCE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
