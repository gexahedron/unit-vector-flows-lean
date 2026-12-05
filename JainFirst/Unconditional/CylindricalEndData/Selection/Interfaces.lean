module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Interfaces
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Interfaces

/-!
# Statements: residual regularity of the whole end tuple (agent `ets`)

Blueprint action `cylindrical-test-curves--end-data-regularity` ("Regularize the whole end tuple residually"): for
every height with the end hypotheses, every collar, every end family `Q` whose members have the visits of the escape
collar at the used end indices, and every weight `δ` with the false-end and the image-end weight properties,
residually many parameters `p` make every nonstationary strip of the end equation `Q(p)` at every end index used by
the cylinder — all false indices and the true indices containing the edge — between the vertex brane and the end
brane regular at `δ` in a realized chart. Decision: consult 022
(`blueprint/evidence/cylindrical-end-regularity-decision.md`): "A finite intersection of per-index residual sets
gives one common `p*`"; "the used indices are the image of `endIndex`: all false indices and true indices containing
`edge`". The parameter `p*` is not selected here: the consumers take one `p*` in the residual set at the retained
weight.

**Statements only; nothing here is proved and nothing is assumed.** `Main.lean` proves them from the two finished
residual packages (`FalseEnd/`, `ImageEnd/`), which are not edited.

## Same witnesses (∀-form)

Every statement is quantified over every height with the compact end hypotheses of all indices, every collar,
every end family over it (with the visits at the used indices) and every weight with both weight properties. No
height selector is invoked; "retained" is a convention of the consumers (the final assembly obtains `a`, the escape
neighbourhood `N`, one collar `U ⊆ N`, one family `Q` over `U` and the weight `δ` once and passes the same data).

## Statements

* `EndTupleRegular … Q p δ`: the shape of the seed-typed `CylindricalRegularity.EndDataRegular`
  (`CylindricalRegularity/Interfaces.lean:326`) with the member `Q.data p` of the end family in place of the seed
  `originalHeightData … a`: for every stage `s` and every `k : Fin 3`, every nonstationary strip of
  `Q.data p (endIndex edge s k)` between the vertex brane and the end brane of that index is
  `ActualStripStateRegular` at `δ`. Stated for arbitrary boundary structures (the predicate needs none).
* `EndTupleWeight … Q δ`: `FalseEndWeight` and `ImageEndWeight`.
* `EndTupleResidual` (the action, manuscript structures): residually many `p` make `EndTupleRegular … Q p δ`.
* `EndTupleWeightCap`: one cap `β > 0`, depending on the height and the collar only, below which every positive
  weight is an `EndTupleWeight` of every end family over the collar (the minimum of the false-end cap and the
  image-end cap), so the weight hypothesis of the action is satisfiable.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.Selection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape
open JainFirst.Unconditional.CylindricalEndData.FalseEnd JainFirst.Unconditional.CylindricalEndData.ImageEnd

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Λ" => HilbertParameters
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-! ## The regularity predicate of one end tuple (arbitrary boundary structures) -/

section General

variable {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- Regularity at the weight `δ` of the member `Q(p)` at **one** end index `i`: every nonstationary strip of
`Q.data p i` between chords from the vertex brane to the end brane of `i` is regular in a realized chart with the
vertex brane and the end brane `nativeTraceEndStageBrane … i`. -/
def EndIndexRegular (a : D → Vec3) (U : Set Pt) (Q : EndFamily hRef upper hUpper a U) (p : Λ)
    (i : Finset E × Bool) (δ : ℝ) : Prop :=
  ∀ {x y : HamiltonianChord (Q.data p i) G.vertexConstraint
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))}
    (u : Strip (Q.data p i) x y), u.Nonstationary →
    ActualStripStateRegular B₀ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i) δ u

/-- **Regularity of the end tuple of the member `Q(p)`** at the weight `δ`: the shape of the seed-typed
`CylindricalRegularity.EndDataRegular` (`CylindricalRegularity/Interfaces.lean:326`) with `Q.data p` in place of
the seed. For every stage `s` and every `k : Fin 3` (the three ends `endIndex edge s` of the stage, through which
the cylinder carries the end equations), every nonstationary strip of `Q.data p (endIndex edge s k)` between the
vertex brane and the end brane of that index is regular in a realized chart. -/
def EndTupleRegular (a : D → Vec3) (U : Set Pt) (Q : EndFamily hRef upper hUpper a U) (p : Λ) (δ : ℝ) :
    Prop :=
  ∀ (s : Finset E) (k : Fin 3)
    {x y : HamiltonianChord (Q.data p (endIndex edge s k)) G.vertexConstraint
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s k)))}
    (u : Strip (Q.data p (endIndex edge s k)) x y), u.Nonstationary →
    ActualStripStateRegular B₀
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s k)) δ u

/-- The used end indices: the image of `endIndex edge` over all stages and all three ends. -/
def UsedEndIndices : Set (Finset E × Bool) :=
  range fun sk : Finset E × Fin 3 ↦ endIndex edge sk.1 sk.2

end General

/-! ## The selection at the manuscript structures -/

variable {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)

/-- **Both weight properties** of the end family `Q` at the weight `δ`: the false-end weight (`FalseEnd`) and the
image-end weight (`ImageEnd`). -/
def EndTupleWeight (a : D → Vec3) (U : Set Pt) (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ) : Prop :=
  FalseEndWeight G φ edge hR a U Q δ ∧ ImageEndWeight G φ edge hR a U Q δ

/-- **The action `cylindrical-test-curves--end-data-regularity`** (manuscript boundary structures). For every height
`a` with the compact end hypotheses of all end indices, every collar `U` of the chord starts (`EndCollar`), every
end family `Q` over `U` whose members have the visits of the escape collar at the used indices `endIndex edge s k`,
and every weight `δ` with both weight properties: residually many parameters `p` make the whole end tuple of
`Q(p)` regular at `δ`. One residual set for all stages and all three ends. -/
def EndTupleResidual : Prop :=
  ∀ (a : D → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (U : Set Pt), EndCollar G edge hJ₀ Up hUp hR a U →
    ∀ Q : EndFamily hJ₀ Up hUp a U,
      (∀ (p : Λ) (s : Finset E) (k : Fin 3),
        EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (endIndex edge s k)) (endIndex edge s k)) →
      ∀ δ : ℝ, EndTupleWeight G φ edge hR a U Q δ →
        ∀ᶠ p in residual Λ, EndTupleRegular G φ edge hJ₀ Up hUp hR a U Q p δ

/-- **The cap.** At every height with the compact end hypotheses and for every collar there is one cap `β > 0`
(depending on the height and the collar only, chosen before the end family) below which every positive weight has
both weight properties for every end family over the collar. -/
def EndTupleWeightCap : Prop :=
  ∀ (a : D → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (U : Set Pt), EndCollar G edge hJ₀ Up hUp hR a U →
    ∃ β > (0 : ℝ), ∀ (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ), 0 < δ → δ < β →
      EndTupleWeight G φ edge hR a U Q δ

end JainFirst.Unconditional.CylindricalEndData.Selection
