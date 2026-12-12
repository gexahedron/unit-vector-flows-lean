module

public import JainFirst.Pairwise.CrossingEnergy
import all JainFirst.Pairwise.CrossingEnergy
import all JainFirst.Pairwise.GraphNativeCount
import Lean

/-! Feed the generic-field result the original base-stage matrix and
its actual finite isolated-strip carrier. -/

open Set TauCeti
open scoped BigOperators Manifold Classical

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.SplitProduct NativeTorusWeights TrineReindex TrineAmbient Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (D : StripData trineProductForm) (ε : ℝ)
    (hD : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (P : StripData (sphereProductForm (Dart E)))
    (hH : ∀ t x, P.hamiltonian (t,x) =
      0 + ∑ v, (piData D).hamiltonian (t,blockRestrict (vertexDartEquiv G φ) v x))
    (hJ : ∀ (t : ℝ) (x : Dart E → UnitSphere)
      (w : TangentSpace (sphereProductModel (Dart E)) x) (v : V) (i : Fin 3),
      P.complexStructure.tangentEndomorphism (t,x) w (vertexDartEquiv G φ ⟨v,i⟩) =
        (piData D).complexStructure.tangentEndomorphism
          (t,blockRestrict (vertexDartEquiv G φ) v x)
          (fun j ↦ w (vertexDartEquiv G φ ⟨v,j⟩)) i)

local notation "ι" => vertexDartEquiv G φ
local notation "A" => fun _ : V ↦ piData D
local notation "L" => mem_vertexConstraint_iff G φ
local notation "T" => mem_base_torus G φ
local notation "LocalChord" => HamiltonianChord D (nativeLabels false) (nativeLabels true)
local notation "GlobalChord" => HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))
local notation "ch" o:max b:max =>
  (nativeLabelChordEquiv (D := D) (prescribedHeightChord D ε hD o b) : LocalChord)



example (hε : 0 < ε) (hπ : ε < Real.pi)
    (rigid : ∀ (a b : HamiltonianChord D (nativeLabels false) (nativeLabels true)),
      Fintype (IsolatedStrip a b))
    (f : E → Kˣ)
    (hshape : ∀ (v : V) (j i : Bool × Bool), j ≠ (!i.1, i.2) →
      crossingEntry D rigid (fun k ↦ (f (φ v k).val.1)⁻¹) (ch i.1 i.2) (ch j.1 j.2) = 0)
    (henergy : ∀ (o b : Bool) (q : IsolatedStrip (ch o b) (ch (!o) b)),
      q.val.energy = Real.pi)
    (chords : Fintype LocalChord) (x y : GlobalChord)
    (hne : (nativeBaseCounts G φ (fun _ ↦ D) P hH hJ
      (fun _ ↦ chords) (fun _ ↦ rigid)).matrix f y x ≠ 0) :
    ∃ q : IsolatedStrip x y, q.val.energy = Real.pi := by
  let C := nativeBaseCounts G φ (fun _ ↦ D) P hH hJ (fun _ ↦ chords) (fun _ ↦ rigid)
  let : Fintype (IsolatedStrip x y) := C.rigid x y
  exact nativeBaseCounts_nonzero_energy G φ D ε hD P hH hJ hε hπ rigid f hshape henergy x y hne

end JainFirst.Pairwise.GraphCoefficients

#check @JainFirst.Pairwise.GraphCoefficients.nativeBaseCounts_nonzero_energy

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Pairwise.CrossingEnergy
  let required : Array Name := #[`JainFirst.Pairwise.GraphCoefficients.nativeBaseCounts_nonzero_energy]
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
    logInfo m!"CROSSING_ENERGY_AXIOMS {row.compress}"
  logInfo m!"CROSSING_ENERGY_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
