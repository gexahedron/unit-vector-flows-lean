module

public import JainFirst.Floer.ContinuationEnergyTightness
import all JainFirst.Floer.ContinuationEnergyTightness
import JainFirst.Floer.StripDomain
import Lean

/-! Check the original error-term formulation on both native domains and
enumerate every declaration originating in the implementation, including
private and generated constants. -/

open Filter MeasureTheory Set JainFirst.Floer
open scoped Topology

-- Native domains, an explicit o(1) remainder and a numerical eventual bound.
example {ι : Type*} [Fintype ι] {S : Set (ℝ × ℝ)} (hS : S = openStrip ∨ S = closedStrip)
    (u : ℕ → ℝ × ℝ → ℝ) (v : ι → ℝ × ℝ → ℝ)
    (hu : ∀ n, IntegrableOn (u n) S) (hv : ∀ j, IntegrableOn (v j) S)
    (a : ι → ℕ → ℝ) (sep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop)
    (P : ι → Set (ℝ × ℝ)) (fin : ∀ j, (P j).Finite)
    (read : ∀ j C, IsCompact C → C ⊆ S \ P j →
      Tendsto (fun n ↦ ∫ z in C, u n (z + (a j n, 0))) atTop (𝓝 (∫ z in C, v j z)))
    (q : ℤ) (even : Even q) (bound : q ≤ 1) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (energy : ∀ᶠ n in atTop, (∫ z in S, u n z) = (∑ j, ∫ z in S, v j z) + Real.pi * q + r n)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ C : ι → Set (ℝ × ℝ), (∀ j, IsCompact (C j) ∧ C j ⊆ S \ P j) ∧
      ∃ N : ℕ, ∀ n ≥ N,
        (∫ z in S \ ⋃ j, (fun w : ℝ × ℝ ↦ w + (a j n, 0)) '' C j, u n z) < ε := by
  let L := (∑ j, ∫ z in S, v j z) + Real.pi * q
  have ht : Tendsto (fun n ↦ ∫ z in S, u n z) atTop (𝓝 L) := by
    have h : Tendsto (fun n ↦ L + r n) atTop (𝓝 (L + 0)) := tendsto_const_nhds.add hr
    rw [add_zero] at h
    exact h.congr' (energy.mono fun _ hEq ↦ hEq.symm)
  obtain ⟨I, hI, rfl⟩ : ∃ I : Set ℝ, IsLocallyClosed I ∧ S = {z : ℝ × ℝ | z.2 ∈ I} := by
    rcases hS with h | h
    · exact ⟨Ioo 0 1, isOpen_Ioo.isLocallyClosed, h⟩
    · exact ⟨Icc 0 1, isClosed_Icc.isLocallyClosed, h⟩
  obtain ⟨C, hc, h⟩ := energy_tightness_of_even_defect hI u v hu hv a sep P fin read
    q ht even bound ε pos
  exact ⟨C, hc, eventually_atTop.1 h⟩

set_option pp.proofs true in
set_option pp.deepTerms true in
#check @JainFirst.Floer.energy_tightness_of_even_defect

#check @JainFirst.Floer.even_energy_defect_eq_zero

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Floer.ContinuationEnergyTightness
  let required : Array Name := #[`JainFirst.Floer.energy_tightness_of_even_defect,
    `JainFirst.Floer.even_energy_defect_eq_zero]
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
    logInfo m!"TIGHTNESS_AXIOMS {row.compress}"
  logInfo m!"TIGHTNESS_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
