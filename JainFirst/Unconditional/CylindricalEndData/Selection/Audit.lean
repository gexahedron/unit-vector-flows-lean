module

public import JainFirst.Unconditional.CylindricalEndData.Selection.Main
public import JainFirst.Unconditional.CylindricalEndData.Boundary.Main
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity

/-!
# Audit of the selection of the regular end tuple (agent `ets`)

* One enforced axiom guard per public theorem of `Selection/` (only the standard axioms).
* `example`s: each statement of `Interfaces.lean` is proved with no further hypothesis; the classification of the
  used indices.
* **The ∀-chain with content** (no selector): for every height with the compact end hypotheses of all indices and
  every ball of the parameter space, `escapeNeighbourhood` → a collar inside it (`smallCollars`) → an end family
  over it (`endPerturbations`) → a weight below both caps (`endTupleWeightCap`) → a parameter `p*` in the ball at
  which every nonstationary strip of `Q(p*)` at every used end index `endIndex edge s k` is the zero of a realized
  section chart with the literal vertex brane and end brane, with onto derivative.
* **Non-vacuity** (invokes the height selector once, through `exists_manuscriptHeight_smallCollar_endFamilies`; not a
  source of the height, collar or family): such data exist.
-/

namespace JainFirst.Unconditional.CylindricalEndData.Selection

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endIndex_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endIndex_zero

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endIndex_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endIndex_one

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endIndex_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endIndex_two

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endIndex_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endIndex_classification

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.usedEndIndices_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.usedEndIndices_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endTupleRegular_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endTupleRegular_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endTupleRegular_iff_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endTupleRegular_iff_used

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.EndIndexRegular.of_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.EndIndexRegular.of_index_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endTupleRegular_iff_endDataRegular_of_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endTupleRegular_iff_endDataRegular_of_seed

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endTupleRegular_zero_iff_endDataRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endTupleRegular_zero_iff_endDataRegular

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endIndexRegular_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endIndexRegular_false_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endIndexRegular_image_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endIndexRegular_image_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endTupleRegular_iff_false_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endTupleRegular_iff_false_image

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endTupleResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endTupleResidual

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endTupleWeight_of_lt_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endTupleWeight_of_lt_min

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endTupleWeightCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endTupleWeightCap

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endTupleResidual_of_collarEscapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endTupleResidual_of_collarEscapes

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.endTuple_at_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.endTuple_at_height

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.exists_endTupleRegular_mem_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.exists_endTupleRegular_mem_open

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Selection.exists_endTupleRegular_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Selection.exists_endTupleRegular_mem_ball

section Examples

open Filter Function Metric Set Topology
open scoped Manifold ContDiff
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape
open JainFirst.Unconditional.CylindricalEndData.FalseEnd JainFirst.Unconditional.CylindricalEndData.ImageEnd

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local instance etsAuditFactOneLeFour : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)

/-! ### The statements, with no further hypothesis -/

example : EndTupleResidual G φ edge hR := endTupleResidual G φ edge hR
example : EndTupleWeightCap G φ edge hR := endTupleWeightCap G φ edge hR

/-- The used indices are false indices or image indices (no third kind). -/
example (s : Finset E) (k : Fin 3) :
    (∃ s' : Finset E, endIndex edge s k = (s', false)) ∨
      ∃ s' : Finset E, endIndex edge s k = imageIndex edge s' :=
  endIndex_classification edge s k

example : UsedEndIndices edge = {i : Finset E × Bool | i.2 = false ∨ edge ∈ i.1} := usedEndIndices_eq edge

/-- Shape check: with the seeds in place of the members, the tuple predicate is the seed-typed
`CylindricalRegularity.EndDataRegular` (here at `p = 0` of a family with the member properties). -/
example (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere)) (Q : EndFamily hJ₀ Up hUp a U)
    (hQ : EndMembers G φ edge hJ₀ Up hUp hR a U Q) (δ : ℝ) :
    EndTupleRegular G φ edge hJ₀ Up hUp hR a U Q 0 δ ↔
      JainFirst.Unconditional.CylindricalRegularity.EndDataRegular G φ edge hJ₀ Up hUp hR a δ :=
  endTupleRegular_zero_iff_endDataRegular G φ edge hR hQ δ

/-- The tuple is exactly the false ends and the image ends of the two packages. -/
example (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere)) (Q : EndFamily hJ₀ Up hUp a U)
    (p : HilbertParameters) (δ : ℝ) :
    EndTupleRegular G φ edge hJ₀ Up hUp hR a U Q p δ ↔
      (∀ s : Finset E, FalseEndRegular G φ edge hR a U Q p s δ) ∧
        ∀ s : Finset E, ImageEndRegular G φ edge hR a U Q p s δ :=
  endTupleRegular_iff_false_image G φ edge hR Q p δ

/-! ### The ∀-chain with content (no height selector) -/

/-- For **every** height with the compact end hypotheses of all indices and every ball `ball c r`: the escape
neighbourhood `N`, a collar `U ⊆ N`, an end family `Q` over `U` with the member properties, a weight `δ` below both
caps with both weight properties, and a parameter `p*` in the ball such that, for every stage `s` and every
`k : Fin 3`, every nonstationary strip of `Q(p*)` at the end index `endIndex edge s k` is the zero of a realized
section chart (literal vertex brane and end brane) with onto derivative. -/
example (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
        (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (c : HilbertParameters) {r : ℝ} (hr : 0 < r) :
    ∃ N : Set (Dart E → UnitSphere), N ∈ 𝓝ˢ (endChordStarts G edge hJ₀ Up hUp hR a) ∧
      ∃ U ⊆ N, EndCollar G edge hJ₀ Up hUp hR a U ∧
        ∃ Q : EndFamily hJ₀ Up hUp a U, EndMembers G φ edge hJ₀ Up hUp hR a U Q ∧
          ∃ δ > (0 : ℝ), EndTupleWeight G φ edge hR a U Q δ ∧
            ∃ p ∈ ball c r, ∀ (s : Finset E) (k : Fin 3)
              {x y : HamiltonianChord (Q.data p (endIndex edge s k)) G.vertexConstraint
                (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s k)))}
              (u : Strip (Q.data p (endIndex edge s k)) x y), u.Nonstationary →
              ∃ ch : StripSectionChart (Q.data p (endIndex edge s k)) x y 4 δ,
                ch.SectionRealized (Q.data p (endIndex edge s k)) x y (graphBranes G φ Floer.V2.Label.vertex)
                  (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s k)) ∧
                ∃ b ∈ ch.core, ch.map b = u.map ∧ ch.sectionMap b = 0 ∧
                  Function.Surjective (fderiv ℝ ch.sectionMap b) := by
  obtain ⟨N, hN, hEsc⟩ := escapeNeighbourhood G φ edge hJ₀ Up hUp hR a hEnd hFinite
  obtain ⟨U, hUN, hU⟩ := smallCollars G edge hJ₀ Up hUp hR a hFinite N hN
  obtain ⟨Q, hQ⟩ := endPerturbations G φ edge hJ₀ Up hUp hR a hEnd hFinite U hU
  obtain ⟨β, hβ, hcap⟩ := endTupleWeightCap G φ edge hR a hEnd hFinite U hU
  have hW := hcap Q (β / 2) (half_pos hβ) (half_lt_self hβ)
  obtain ⟨p, hp, hreg⟩ := exists_endTupleRegular_mem_ball G φ edge hR a hEnd hFinite U hU Q
    (fun p s k ↦ (hEsc U hUN hU Q p (endIndex edge s k)).2) (β / 2) hW c hr
  refine ⟨N, hN, U, hUN, hU, Q, hQ, β / 2, half_pos hβ, hW, p, hp, ?_⟩
  intro s k x y u hu
  have h := hreg s k u hu
  unfold ActualStripStateRegular at h
  exact h

/-! ### Non-vacuity (invokes the height selector once; not a source of witnesses) -/

/-- At the height of one invocation of the selector (`exists_manuscriptHeight_smallCollar_endFamilies`), a collar
inside the escape neighbourhood, an end family over it with the member properties, a weight with both weight
properties and a parameter at which the whole end tuple is regular exist. -/
example : ∃ (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere)) (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ)
    (p : HilbertParameters),
    EndMembers G φ edge hJ₀ Up hUp hR a U Q ∧ 0 < δ ∧ EndTupleWeight G φ edge hR a U Q δ ∧
      EndTupleRegular G φ edge hJ₀ Up hUp hR a U Q p δ := by
  obtain ⟨a, hEnd, hFinite, -, -, hSmall⟩ := exists_manuscriptHeight_smallCollar_endFamilies G φ edge hR
  obtain ⟨N, hN, hEsc⟩ := escapeNeighbourhood G φ edge hJ₀ Up hUp hR a hEnd hFinite
  obtain ⟨U, hUN, hU, Q, hQ, -⟩ := hSmall N hN
  obtain ⟨β, hβ, hcap⟩ := endTupleWeightCap G φ edge hR a hEnd hFinite U hU
  have hW := hcap Q (β / 2) (half_pos hβ) (half_lt_self hβ)
  obtain ⟨p, -, hp⟩ := exists_endTupleRegular_mem_ball G φ edge hR a hEnd hFinite U hU Q
    (fun p s k ↦ (hEsc U hUN hU Q p (endIndex edge s k)).2) (β / 2) hW 0 one_pos
  exact ⟨a, U, Q, β / 2, p, hQ, half_pos hβ, hW, hp⟩

end Examples

end JainFirst.Unconditional.CylindricalEndData.Selection
