module

public import JainFirst.Topology.CutWeightedEnds
import all JainFirst.Topology.CutWeightedEnds
import Lean

/-! The contract check uses ordinary real charts and closed old tails.
It takes no proper ray, chart at an end, or compact core as an input. -/

open Filter Function Set Topology TopologicalSpace
open JainFirst.Topology JainFirst.Topology.ProperRay

example {X B R : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [Fintype B] [CommRing R] [CharP R 2] [TopologicalSpace R] [DiscreteTopology R]
    (loc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ V : Set ℝ, IsOpen V ∧ Nonempty (U ≃ₜ V))
    (w : X → R) (hw : Continuous w) (v : B → R)
    (c : B → Ici (0 : ℝ) → X) (hc : ∀ i, Continuous (c i))
    (escape : ∀ i K, IsCompact K → ∀ᶠ t in atTop, c i t ∉ K)
    (wt : ∀ i, ∀ᶠ t in atTop, w (c i t) = v i)
    (sep : ∀ i j, i ≠ j → ∃ s t, Disjoint (c i '' Ici s) (c j '' Ici t))
    (exhaust : ∀ u : ℕ → X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ x, Tendsto (u ∘ σ) atTop (𝓝 x)) ∨
       ∃ i, ∀ t, ∀ᶠ k in atTop, u (σ k) ∈ c i '' Ici t)) :
    ∑ i, v i = 0 := by
  refine cut_weighted_ends ?_ w ((IsLocallyConstant.iff_continuous w).2 hw) v c hc ?_ wt ?_ ?_
  · intro x
    obtain ⟨U, hU, hx, V, hV, ⟨e⟩⟩ := loc x
    exact ⟨U, hU, hx, _, hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding⟩
  · intro i K hK
    obtain ⟨s, hs⟩ := eventually_atTop.1 (escape i K hK)
    exact ⟨s.val, fun t h ↦ hs t h⟩
  · intro i j h
    obtain ⟨s, t, hd⟩ := sep i j h
    exact ⟨s, t, hd.mono (image_mono fun _ hr ↦ (show s < _ from hr).le)
      (image_mono fun _ hr ↦ (show t < _ from hr).le)⟩
  · intro u
    obtain ⟨σ, hσ, h | ⟨i, h⟩⟩ := exhaust u
    · exact ⟨σ, hσ, Or.inl h⟩
    refine ⟨σ, hσ, Or.inr ⟨i, fun t ↦ ?_⟩⟩
    filter_upwards [h (rayStep t)] with k hk
    obtain ⟨s, hs, he⟩ := hk
    exact ⟨s, lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one)
      (show t.val + 1 ≤ s.val from hs), he⟩

set_option pp.proofs true in
set_option pp.deepTerms true in
#check @JainFirst.Topology.cut_weighted_ends

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Topology.CutWeightedEnds
  let required : Array Name := #[`JainFirst.Topology.cut_weighted_ends]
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
    logInfo m!"CUT_ENDS_AXIOMS {row.compress}"
  logInfo m!"CUT_ENDS_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
