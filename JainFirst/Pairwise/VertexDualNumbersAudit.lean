module

public import JainFirst.Pairwise.VertexDualNumbers
import all JainFirst.Pairwise.VertexDualNumbers
import all JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineFrozenEndNeighbourhoods
import Lean

/-! Feed the two complete native crossing fibres to the diagonal test.
The return equivalence and its action on classes come from the physical swap. -/

open TauCeti
open scoped BigOperators ContDiff Manifold Classical

namespace JainFirst.Pairwise.VertexDualNumbers

open GenericCirculation Floer Floer.SplitProduct TrineAmbient NativeTorusWeights
open VertexQuadratic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable (ε : ℝ) (D : StripData trineProductForm)
  (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
  (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          (D.complexStructure.tangentEndomorphism (t, p) v))
  (hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, swapLast p)
      (mfderiv I₃ I₃ swapLast p v) =
        mfderiv I₃ I₃ swapLast p
          (D.complexStructure.tangentEndomorphism (t, p) v))

local notation "Ch" => HamiltonianChord D (nativeLabels false) (nativeLabels true)
local notation "ch" o:max => (nativeLabelChordEquiv (prescribedHeightChord D ε hH o false) : Ch)

include hρ hP in
example {V E : Type} [Fintype E] (G : Graph V E) (hb : G.Bridgeless)
    (v : V) (φ : Fin 3 ≃ G.Incident v)
    [Fintype (IsolatedStrip (ch false) (ch true))]
    [Fintype (IsolatedStrip (ch true) (ch false))] (c d : Fin 3 → ZMod 2) :
    let x := fun i ↦ (circulation G hb (φ i).val.1 : Coeff E)
    let lam := fun i ↦ (circulation G hb (φ i).val.1)⁻¹
    let q := (∑ i : IsolatedStrip (ch false) (ch true), (nativeModuliWeight lam i.val : Coeff E)) *
      (∑ j : IsolatedStrip (ch true) (ch false), (nativeModuliWeight lam j.val : Coeff E))
    q = sixTerms c d (x 0) (x 1) (x 2) →
    q = sixTerms c d (x 1) (x 0) (x 2) →
    q = sixTerms c d (x 0) (x 2) (x 1) →
    q = 0 := by
  intro x lam q h h12 h23
  have hc : ∑ i, x i = 0 := circulation_vertex G hb v φ
  rw [Fin.sum_univ_three] at hc
  have hz : x 0 + x 1 = x 2 := by
    simpa only [CharTwo.neg_eq] using add_eq_zero_iff_eq_neg.mp hc
  have hn (i) : x i ≠ 0 := (circulation G hb (φ i).val.1).ne_zero
  have alt := invariant_quadratic c d (hn 0) (hn 1) (hn 2) hz (h.symm.trans h12) (h.symm.trans h23)
  rw [← h] at alt
  have hs (o : Bool) : nativeHeightSwappedChord ε D hH hρ hP (ch o) = ch (!o) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rw [nativeHeightSwappedChord_apply]
    exact swapLast_globalArcEndPoint o false
  have ht : ∃ e : IsolatedStrip (ch false) (ch true) ≃
      IsolatedStrip (nativeHeightSwappedChord ε D hH hρ hP (ch false))
        (nativeHeightSwappedChord ε D hH hρ hP (ch true)),
      ∀ i, (e i).val.polygonClass = nativeSwapLabelledClassMap i.val.polygonClass :=
    ⟨(nativeHeightSwapIsolated ε D hH hρ hP).toEquiv,
      nativeHeightSwapIsolated_polygonClass ε D hH hρ hP⟩
  rw [hs false, hs true] at ht
  obtain ⟨e, he⟩ := ht
  exact native_diagonal_zero G hb v φ e he alt

end JainFirst.Pairwise.VertexDualNumbers

#check @JainFirst.Pairwise.VertexDualNumbers.vertex_diagonal_zero
#check @JainFirst.Pairwise.VertexDualNumbers.native_diagonal_zero

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Pairwise.VertexDualNumbers
  let required : Array Name := #[`JainFirst.Pairwise.VertexDualNumbers.vertex_diagonal_zero, `JainFirst.Pairwise.VertexDualNumbers.native_diagonal_zero]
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
    logInfo m!"VERTEX_DUAL_AXIOMS {row.compress}"
  logInfo m!"VERTEX_DUAL_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
