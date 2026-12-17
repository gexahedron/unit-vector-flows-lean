module

public import JainFirst.Unconditional.CylindricalEndData.Interfaces

/-!
# Statements: a common collar that the nonstationary end strips escape

Agent `esc` (5 Dec 2026). **Statements only; nothing here is proved and nothing is assumed.**
Brief: `research/agents/cyl_end_data/BRIEF_ESCAPE.md`; consult 022 (`research/agents/coordinator/consults/
consult-022-reply.md`, "order of work", item 2, first sentence): "First fix a common collar inside a proved escape
neighbourhood, then construct and retain `Q` and `F`."

## The objects (all from `CylindricalEndData`, unchanged)

* the seed of index `i` at the height `a`: `originalHeightData hRef upper hUpper a i`;
* the end chords `EndChord G edge hR A i` (vertex brane to `range (nativeTraceEndStageParam … edge i)`, for
  `i.2 = true` the outgoing-image brane);
* the collars `EndCollar … a U`, the permitted region `endFreeRegion … a U` (interior times, outside the moving
  collar `{(t, x) | chordFlow t 0 x ∈ U}`), the end families `EndFamily … a U` and `EndMembers`.

## The statements

* `endChordStarts a`: the (finite) set of chord starts of **all** end indices `i : Finset E × Bool` of the seeds.
* `EndEscape a U A i`: every nonstationary (finite-energy) strip of the datum `A` at the index `i` has a point
  `(s, t)` of the open strip (`t ∈ (0, 1)`) whose time–target value `(t, u(s, t))` lies in the permitted region.
* `EndVisits a U A i`: the visits in the form consumed by the Sard–Smale engines of this code base (the exact
  shape of `StagePerturbation.RequiredVisits`, consumed by `StageRegularity.JointCentersExist` and
  `jointSection_fredholm_onto_of_universalAtVisit`): an open nonempty set of points of the open strip with value
  in the permitted region, nonzero perturbed time derivative and injective time–target localization.
* `CollarEscapes a U`: `EndEscape` and `EndVisits` for every end family over `U`, every parameter and every index.
* **Item 1, `EscapeNeighbourhood`**: at every height with the compact end hypotheses (`hEnd`, `hFinite` of
  `EndPerturbations`) there is a neighbourhood `N` of the chord starts of all end indices such that every collar
  `U ⊆ N` has `CollarEscapes`.
* **Item 2, `RetainedEscapeCollar`**: at one height with `hEnd`, `hFinite` (the selector of
  `exists_height_smallCollar_endFamilies`), an escape neighbourhood `N`, one collar `U ⊆ N` and one end family over
  `U` with `EndMembers` whose members all have `EndEscape` and `EndVisits`.

No regularity is assumed. The argument (to be proved in `Escape/Neighbourhood.lean`) is the manuscript's
(tex 2615–2632, used at tex 2678–2680): disjoint closed neighbourhoods of the chord points, each inside an end
Darboux chart (`exists_chordFlow_endDarbouxChart`) of every chord starting there; a strip contained in their union
lies in one of them, so in one exact chart, and finite energy with compact confinement gives zero area
(`chordFlowStrip_energy_eq_zero_of_compactDarboux_image`), hence the strip is stationary.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.Escape

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "P" => originalHeightData hRef upper hUpper
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- The chord starts of **all** end indices of the seeds at the height `a`. -/
def endChordStarts (a : Dart E → Vec3) : Set Mₛ :=
  {x | ∃ (i : Finset E × Bool) (g : EndChord G edge hR (P a i) i), g.val chordStart = x}

/-- **Escape.** Every nonstationary strip of the datum `A` at the end index `i` is not contained in the moving
collar of `U`: it has a point `(s, t)` with `t ∈ (0, 1)` whose time–target value lies in the permitted region. -/
def EndEscape (a : Dart E → Vec3) (U : Set Mₛ) (A : StripData (sphereProductForm (Dart E)))
    (i : Finset E × Bool) : Prop :=
  ∀ (input output : EndChord G edge hR A i) (u : Strip A input output), u.Nonstationary →
    ∃ z ∈ Floer.openStrip, (z.2, stripMap u.map z) ∈ endFreeRegion hRef upper hUpper a U

/-- **Visits** in the form the Sard–Smale engines consume (the shape of `StagePerturbation.RequiredVisits`): every
nonstationary strip of `A` at the index `i` has an open nonempty set of points of the open strip whose time–target
value lies in the permitted region, with nonzero perturbed time derivative and injective time–target
localization (regular time-slice-injective points). -/
def EndVisits (a : Dart E → Vec3) (U : Set Mₛ) (A : StripData (sphereProductForm (Dart E)))
    (i : Finset E × Bool) : Prop :=
  ∀ (input output : EndChord G edge hR A i) (u : Strip A input output), u.Nonstationary →
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧
      ∀ z ∈ W, z ∈ Floer.openStrip ∧
        (z.2, stripMap u.map z) ∈ endFreeRegion hRef upper hUpper a U ∧
        stripTimeDerivative A u.map z ≠ 0 ∧
        (𝓝 (z.2, stripMap u.map z)).comap (fun w ↦ (w.2, stripMap u.map w)) ≤ 𝓝 z

/-- The escape and visit property of the collar `U`: for **every** end family over `U`, every parameter and
every end index (all of `Finset E × Bool`). -/
def CollarEscapes (a : Dart E → Vec3) (U : Set Mₛ) : Prop :=
  ∀ (Q : EndFamily hRef upper hUpper a U) (p : HilbertParameters) (i : Finset E × Bool),
    EndEscape G edge hRef upper hUpper hR a U (Q.data p i) i ∧
      EndVisits G edge hRef upper hUpper hR a U (Q.data p i) i

/-- **Item 1 (escape neighbourhood).** At every height with the compact end hypotheses of `EndPerturbations`
there is a neighbourhood `N` of the chord starts of all end indices such that every collar inside `N` has the
escape and visit property for every end family over it. -/
def EscapeNeighbourhood : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i)),
    ∃ N : Set Mₛ, N ∈ 𝓝ˢ (endChordStarts G edge hRef upper hUpper hR a) ∧
      ∀ U ⊆ N, EndCollar G edge hRef upper hUpper hR a U →
        CollarEscapes G edge hRef upper hUpper hR a U

/-- **Item 2 (the retained collar).** At one height with the compact end hypotheses, an escape neighbourhood `N`,
one collar `U ⊆ N` (with the escape and visit property for every end family over it) and one end family over `U`
with `EndMembers` whose members all escape and have the visits. -/
def RetainedEscapeCollar : Prop :=
  ∃ a : Dart E → Vec3,
    (∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) ∧
    (∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i)) ∧
    ∃ N : Set Mₛ, N ∈ 𝓝ˢ (endChordStarts G edge hRef upper hUpper hR a) ∧
      (∀ U ⊆ N, EndCollar G edge hRef upper hUpper hR a U →
        CollarEscapes G edge hRef upper hUpper hR a U) ∧
      ∃ U ⊆ N, EndCollar G edge hRef upper hUpper hR a U ∧
        CollarEscapes G edge hRef upper hUpper hR a U ∧
        ∃ Q : EndFamily hRef upper hUpper a U, EndMembers G φ edge hRef upper hUpper hR a U Q ∧
          ∀ (p : HilbertParameters) (i : Finset E × Bool),
            EndEscape G edge hRef upper hUpper hR a U (Q.data p i) i ∧
              EndVisits G edge hRef upper hUpper hR a U (Q.data p i) i

end JainFirst.Unconditional.CylindricalEndData.Escape
