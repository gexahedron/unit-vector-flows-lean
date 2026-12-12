module

public import JainFirst.Pairwise.SmallRoundTrip
import all JainFirst.Pairwise.SmallRoundTrip
import Lean

/-! Consumer check with two given families and the closed transverse
interval. The same forward perturbation supplies the central direction. -/

namespace JainFirst.Pairwise.NativeRelativeContinuation

open Set TauCeti MeasureTheory JainFirst.Floer
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

example {E H M Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (form : SmoothTwoForm I M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B : StripData form,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |A.hamiltonian (t, x)| ≤ δ) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |B.hamiltonian (t, x)| ≤ δ) →
      ∀ P Q : Λ → ContinuationHamiltonian I M, SmoothWindow P → SmoothWindow Q →
      ∀ F G : Λ → ContinuationData form,
        (∀ b, F b = (cylindricalContinuationBetween A B).perturbHamiltonian (P b) 1) →
        (∀ b, G b = (cylindricalContinuationBetween B A).perturbHamiltonian (Q b) 1) →
      ∃ r : ℝ, 0 < r ∧ ∀ bf br c : Λ, ‖bf‖ < r → ‖br‖ < r → ‖c‖ < r →
        (⨆ T : Ici (0 : ℝ), ∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
          ⨆ x, |(((compactRoundTrip A (F bf) (G br)).data T).perturbHamiltonian
            (P c) (relativeScale T)).curvature z x|) < Real.pi := by
  obtain ⟨δ, hd, h⟩ := small_round_trip (Λ := Λ) form
  refine ⟨δ, hd, ?_⟩
  intro A B ha hb P Q hp hq F G hf hg
  obtain ⟨r, hr, h'⟩ := h A B (fun t ht ↦ ha t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hb t (Ioo_subset_Icc_self ht)) P Q hp hq
  refine ⟨r, hr, ?_⟩
  intro bf br c hbf hbr hc
  have he : openStrip =ᵐ[volume] (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    have hu : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
      ext z
      simp [openStrip]
    rw [hu, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq (by filter_upwards with x using Iff.rfl) Ioo_ae_eq_Icc
  have eq (f : ℝ × ℝ → ℝ) :
      (∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, f z) = ∫ z in openStrip, f z :=
    setIntegral_congr_set he.symm
  simp_rw [eq]
  exact (h' bf br c hbf hbr hc (F bf) (G br) (hf bf) (hg br)).2.2

end JainFirst.Pairwise.NativeRelativeContinuation

#check @JainFirst.Pairwise.NativeRelativeContinuation.small_round_trip

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Pairwise.SmallRoundTrip
  let required : Array Name := #[`JainFirst.Pairwise.NativeRelativeContinuation.small_round_trip]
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
    logInfo m!"SMALL_ROUND_TRIP_AXIOMS {row.compress}"
  logInfo m!"SMALL_ROUND_TRIP_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
