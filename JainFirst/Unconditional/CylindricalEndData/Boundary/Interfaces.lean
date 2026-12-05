module

public import JainFirst.Unconditional.CylindricalEndData.Interfaces
public import JainFirst.Unconditional.OrdinaryStage.Interfaces
public import JainFirst.Pairwise.MixedStageRoundData
public import JainFirst.Pairwise.NativeCylindricalEndAmbientMap
public import JainFirst.Floer.RoundDiscHamiltonianTransportBrane

/-!
# Statements: the manuscript's fixed boundary structures for the cylinder ends (agent `fbs`)

**Statements only; nothing here is proved and nothing is assumed.** Brief:
`research/agents/cyl_end_data/BRIEF_BOUNDARY.md`; decision: consult 022, way 2
(`research/agents/coordinator/consults/consult-022-reply.md`, "order of work", item 1).

Manuscript (`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, 740–766, "Fixed boundary structures"): on
products of triangle Lagrangians, equators and antidiagonals take the round product structure; on a Hamiltonian
image `φ(L)` take `φ_* J_L`; every strip problem on `(P, Q)` has `J_{s,0} = J_P`, `J_{s,1} = J_Q`. For the
cylinder ends this is

* `Jref = J₀ = potentialProductStructure (Dart E)` (the round product structure of `mixedStageRoundData`), with the
  proved compatibility `Native.Slice.Block.productStructure_compatible (Dart E)`;
* `upper (s, false) = J₀` (the upper brane is the stage `edgeStage s`);
* `upper (s, true) = Φ_* J₀ = roundDiscHamiltonianPushACS Φ J₀`, where `Φ` is the actual retained outgoing map
  `nativeTraceEdgeEndMap hR hsmall edge` (the upper brane of `(s, true)` is `Φ ∘ nativeStageParam s`,
  `nativeTraceEndStageParam`).

`boundaryUpper Φ` is this family for an image diffeomorphism `Φ`. The statements below quantify over every
diffeomorphism `Φ` whose underlying map **is** `nativeTraceEdgeEndMap hR hsmall e` (a diffeomorphism is determined
by its map, so this is the actual `Φ`, not a choice); `EndMapDiffeomorph` says such a `Φ` exists, bundling the
proved homeomorphism `nativeTraceEdgeEndHomeomorph`. No new structure is chosen.

## The items of the brief

1. `EndMapInverseSmooth`, `EndMapDiffeomorph`: the explicit inverse `nativeTraceEdgeEndHomeomorphInv` is smooth, and
   `nativeTraceEdgeEndHomeomorph` is the homeomorphism of a smooth diffeomorphism of the sphere product.
2. `BoundaryCompatible`: `J₀` and every `boundaryUpper Φ i` are compatible with `sphereProductForm (Dart E)` — the
   types of the binders `hRef`, `hUpper` of `CylindricalEndData/Interfaces.lean` and
   `CylindricalRegularity/Interfaces.lean`.
3. `FalseSeedRound` (the seed of every false index is the round height datum `mixedStageRoundData a`),
   `FalseBaseCoefficientZero` (the base Cayley coefficient of every end family at every false index is `0`),
   `FalseEndGenericAxes` (`GenericHeightAxes G φ a` from the end nondegeneracy at the false indices).
4. `ManuscriptEndPerturbations` (the instance of `EndPerturbations` at these structures) and
   `ManuscriptSmallCollarEndFamilies` (the instance of `exists_height_smallCollar_endFamilies`, with the three
   conclusions of item 3 at the same selected height and for the same families).
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.Boundary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-! ## Item 1: the actual outgoing map as a smooth diffeomorphism -/

variable (E) in
/-- The explicit inverse of the actual outgoing map is smooth. -/
def EndMapInverseSmooth : Prop :=
  ∀ {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E),
    ContMDiff Iₛ Iₛ ∞ (nativeTraceEdgeEndHomeomorphInv hR hsmall e)

variable (E) in
/-- The proved homeomorphism `nativeTraceEdgeEndHomeomorph` (map `nativeTraceEdgeEndMap`, inverse
`nativeTraceEdgeEndHomeomorphInv`) is the homeomorphism of a smooth diffeomorphism of the sphere product. -/
def EndMapDiffeomorph : Prop :=
  ∀ {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E),
    ∃ Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ, Φ.toHomeomorph = nativeTraceEdgeEndHomeomorph hR hsmall e

/-! ## Item 2: the manuscript's upper boundary family and its compatibility -/

/-- **The manuscript's upper boundary structures** (tex 740–763) for the image diffeomorphism `Φ`: the round
product structure `J₀` at the false indices (stage branes), the pushed structure `Φ_* J₀ =
roundDiscHamiltonianPushACS Φ J₀` at the true indices (the image branes `Φ ∘ nativeStageParam s`). -/
def boundaryUpper (Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ) (i : Finset E × Bool) :
    SmoothAlmostComplexStructure Iₛ Mₛ :=
  bif i.2 then roundDiscHamiltonianPushACS Φ J₀ else J₀

variable (E) in
/-- **Compatibility (`hRef`, `hUpper`).** For the actual outgoing map, `Jref = J₀` and every upper boundary
structure are compatible with the product symplectic form. -/
def BoundaryCompatible : Prop :=
  ∀ {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ),
    (Φ : Mₛ → Mₛ) = nativeTraceEdgeEndMap hR hsmall e →
      (σ).Compatible J₀ ∧ ∀ i : Finset E × Bool, (σ).Compatible (boundaryUpper Φ i)

/-! ## Item 3: the false indices -/

variable (E) in
/-- **False-seed equality.** With `Jref = J₀` and the manuscript's upper family, the seed of every false index is the
round height datum. (Only the false slice `boundaryUpper Φ (s, false) = J₀` enters, so this holds for every
`Φ`, in particular for the actual one.) -/
def FalseSeedRound : Prop :=
  ∀ (Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ) (hUpper : ∀ i, (σ).Compatible (boundaryUpper Φ i))
    (a : Dart E → Vec3) (s : Finset E),
    originalHeightData hJ₀ (boundaryUpper Φ) hUpper a (s, false) = mixedStageRoundData a

variable (E) in
/-- **Zero base coefficient.** For every end family over the manuscript's structures (any height, any collar), the
Cayley coefficient of the seed about `Jref = J₀` vanishes at every false index. -/
def FalseBaseCoefficientZero : Prop :=
  ∀ (Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ) (hUpper : ∀ i, (σ).Compatible (boundaryUpper Φ i))
    (a : Dart E → Vec3) (U : Set Mₛ) (Q : EndFamily hJ₀ (boundaryUpper Φ) hUpper a U)
    (s : Finset E) (q : ℝ × Mₛ), Q.baseCoefficient (s, false) q = 0

variable (V E) in
/-- **Generic height axes from the end nondegeneracy.** The endpoint nondegeneracy of the seeds at the false
indices (the false part of the retained `hEnd`) gives `GenericHeightAxes G φ a`, the height hypothesis of the
ordinary-stage class. Stated for arbitrary `hRef`, `upper`, `hUpper` (the cylindrical binders): only the
Hamiltonian enters. -/
def FalseEndGenericAxes : Prop :=
  ∀ (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σ).Compatible (upper i)) (a : Dart E → Vec3),
    (∀ s : Finset E, NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel (s, false).1)
      (originalHeightData hRef upper hUpper a (s, false)) (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR hsmall edge (s, false))) →
    GenericHeightAxes G φ a

/-! ## Item 4: the instances at the manuscript's structures -/

variable (V E) in
/-- **The action `end-perturbations` at the manuscript's structures.** -/
def ManuscriptEndPerturbations : Prop :=
  ∀ (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ), (Φ : Mₛ → Mₛ) = nativeTraceEdgeEndMap hR (Fact.out (p := R < 1 / 8)) edge →
    ∀ hUpper : ∀ i, (σ).Compatible (boundaryUpper Φ i),
      EndPerturbations G φ edge hJ₀ (boundaryUpper Φ) hUpper hR

variable (V E) in
/-- **Consumer fit at the manuscript's structures.** At one selected common height `a` (the proved simultaneous
selector): the retained end nondegeneracy and finite chord carriers, `GenericHeightAxes G φ a`, the round false
seeds; and every neighbourhood of the chord starts contains a collar carrying an end family with `EndMembers`
whose base coefficient vanishes at every false index. -/
def ManuscriptSmallCollarEndFamilies : Prop :=
  ∀ (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ), (Φ : Mₛ → Mₛ) = nativeTraceEdgeEndMap hR (Fact.out (p := R < 1 / 8)) edge →
    ∀ hUpper : ∀ i, (σ).Compatible (boundaryUpper Φ i),
    ∃ a : Dart E → Vec3,
      (∀ i : Finset E × Bool,
        NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
          (originalHeightData hJ₀ (boundaryUpper Φ) hUpper a i)
          (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) ∧
      (∀ i : Finset E × Bool,
        Finite (EndChord G edge hR (originalHeightData hJ₀ (boundaryUpper Φ) hUpper a i) i)) ∧
      GenericHeightAxes G φ a ∧
      (∀ s : Finset E, originalHeightData hJ₀ (boundaryUpper Φ) hUpper a (s, false) =
        mixedStageRoundData a) ∧
      ∀ N : Set Mₛ,
        N ∈ 𝓝ˢ {x | ∃ (i : Finset E × Bool)
          (g : EndChord G edge hR (originalHeightData hJ₀ (boundaryUpper Φ) hUpper a i) i),
            g.val chordStart = x} →
        ∃ U ⊆ N, EndCollar G edge hJ₀ (boundaryUpper Φ) hUpper hR a U ∧
          ∃ Q : EndFamily hJ₀ (boundaryUpper Φ) hUpper a U,
            EndMembers G φ edge hJ₀ (boundaryUpper Φ) hUpper hR a U Q ∧
            ∀ (s : Finset E) (q : ℝ × Mₛ), Q.baseCoefficient (s, false) q = 0

end JainFirst.Unconditional.CylindricalEndData.Boundary
