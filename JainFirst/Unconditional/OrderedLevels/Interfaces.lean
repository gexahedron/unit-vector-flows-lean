module

public import JainFirst.Unconditional.EquationPassage.Interfaces
public import JainFirst.Pairwise.NativeSelectedStageEnergyBound
public import JainFirst.Pairwise.NativeGraphSelectedBreakWeights

/-!
# Ordered principal levels: statements

Blueprint action `ordered-levels` ("Order required ordinary principal levels"). Inputs: `degree-energy-bound`
(`nativeSelectedStage_fixedIndex_uniform_energy_bound`, `Pairwise/NativeSelectedStageEnergyBound.lean:69`) and
`equation-convergence` (`principalEquationPassage`, `EquationPassage/Main.lean:29`). Consumers:
`energy-equality`, `class-stabilization`, `ordinary-low-dimensional-compactification`.

**The required sequences.** For a member `P` of the class `𝒫(a, F, aL)`, a weight `δ` with
`StageWeight G φ P δ` (the hypothesis of `degree-energy-bound`, supplied by `mixed-regularity--selected-weight`)
and an integer `k`: a sequence `u m` of original strips of `P.data s`, `s ≠ ∅`, with fixed ends `x, y`, whose
retained `selectedSection` chart derivatives at zero all have Fredholm index `k`. Index one and index two are the
required cases; the statement is made for every `k`. The base stage `∅` has no retained index in this
construction (see `degree-energy-bound`); the general form `MemberOrderedLevels` covers every stage for every
bounded-energy sequence.

**A principal level** of `u` along a subsequence `σ` is a centre sequence `c` with its translated strips
`levelWindow (u ∘ σ) c` (the windows of `equation-convergence`), a finite set `Z ⊆ complexStrip` and a map `v`:
the level carries a fixed positive amount `χ` of original energy near its centre (`LevelCarries`), there is no
energy concentration off `Z` at any positive threshold, in particular at the threshold of `equation-convergence`
(`NoConcentrationOff`), and `v` is a principal limit of the translated strips on `complexStrip \ Z`
(`EquationPassage.PrincipalLimit`: locally uniform convergence, smoothness, the Floer equation of `P.data s`,
both boundary conditions, all jets).

**Full order, one subsequence, every level.** `OrderedLevelsAlong`: one strictly increasing `σ` for all levels;
the centres are in strict order and pairwise separated (`LevelsOrdered`); every level is principal; and the
levels exhaust the sequence at the local scale (`LevelsExhaust`): away from all centres every window has
uniformly small mass. The last clause is what "every required level" means; without it the empty family would
satisfy the statement.

**Not stated by `OrderedPrincipalLevels`**: the export below supplies, for the same witnesses, the filled limit
strip with its chords (removal of singularities of the level limit across `Z`, its finite energy), essentiality
and the concentration masses. Owned by the consumers: the matching of the chords, the bubbles at `Z`,
nonstationarity of a level with `Z ≠ ∅`, the neck energy and the energy identity (`energy-equality`, with
`no-neck`), classes (`class-stabilization`), the unary configurations and all other building clauses
(`ordinary-low-dimensional-compactification`).

**Consumer export.** `OrderedSelectedProfiles` is the same statement with, for every level, the selected profile
`GraphCoefficients.ActualStageSelectedProfile` of the existing general extraction whose concentration set is `Z`
and whose filled strip has complex map `v` (same `σ`, same centres). It lets the consumers keep the same selected
witnesses and use the further profile fields (filled limit strip with its chords, essentiality, concentration
masses, compact-mass convergence).

Every `def … : Prop` below is a statement; the proofs are in `Main.lean` (`orderedPrincipalLevels`,
`orderedSelectedProfiles`, `memberOrderedLevels`), through `Assembly.lean`, `Nondegenerate.lean` and
`NoConcentration.lean`.
-/

@[expose] public noncomputable section

open Filter Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.OrderedLevels

open JainFirst.Floer JainFirst.Pairwise JainFirst.StripCompactness JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.EquationPassage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

/-! ## Any fixed strip datum -/

section General

variable {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord A L₀ L₁}

/-- The translated strips of one level: the original strips `u n` translated by the centres `c n`, exactly the
windows `(u m).longitudinalShift (c m)` of `equation-convergence`. -/
def levelWindow (u : ℕ → Strip A x y) (c : ℕ → ℝ) : ℕ → Strip A x y :=
  fun n ↦ (u n).longitudinalShift (c n)

/-- **Full order of the levels.** The centre sequences are pairwise separated in their index order
(`c j - c i → ∞` for `i < j`) and eventually strictly increasing in the level index. -/
def LevelsOrdered {N : ℕ} (c : Fin N → ℕ → ℝ) : Prop :=
  (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
    ∀ᶠ n in atTop, StrictMono fun i ↦ c i n

/-- **The levels exhaust the sequence at the local scale.** For every `η > 0` there is a distance `R` such that,
eventually, every window of `longitudinalWindowMass` radius `2` whose centre is at distance at least `R` from all
level centres has original mass below `η`. -/
def LevelsExhaust (u : ℕ → Strip A x y) {N : ℕ} (c : Fin N → ℕ → ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
    (∀ i, R ≤ |r - c i n|) → (u n).longitudinalWindowMass r 2 < η

/-- **The level is not empty.** Eventually the original mass of a fixed window around the centre is at least
`χ`. -/
def LevelCarries (χ : ℝ) (u : ℕ → Strip A x y) (c : ℕ → ℝ) : Prop :=
  ∃ R > (0 : ℝ), ∀ᶠ n in atTop, χ ≤ (u n).longitudinalWindowMass (c n) R

/-- **No energy concentration off `Z`.** `Z` lies in the closed strip and the strips `w` satisfy the hypothesis
`WindowEnergySmall δ w Z` of `equation-convergence` at every positive threshold `δ`. -/
def NoConcentrationOff (w : ℕ → Strip A x y) (Z : Finset ℂ) : Prop :=
  (Z : Set ℂ) ⊆ complexStrip ∧ ∀ δ > (0 : ℝ), WindowEnergySmall δ w Z

variable (A L₀ L₁) in
/-- **One principal level** of the sequence `u` with centres `c`, exceptional set `Z` and limit `v`: it carries
`χ`, its translated strips do not concentrate off `Z`, and `v` is their principal limit on `complexStrip \ Z`. -/
def PrincipalLevel (χ : ℝ) (u : ℕ → Strip A x y) (c : ℕ → ℝ) (Z : Finset ℂ) (v : ℂ → M) : Prop :=
  LevelCarries χ u c ∧ NoConcentrationOff (levelWindow u c) Z ∧
    PrincipalLimit A L₀ L₁ (levelWindow u c) Z v

variable (A L₀ L₁) in
/-- **Every principal level, in full order, on one subsequence.** `σ` is one strictly increasing subsequence;
the centres `c i` (indexed along the subsequence) are in full order; every level `i` is principal for
`u ∘ σ`, with exceptional set `Z i` and limit `v i`; and the levels exhaust `u ∘ σ`. -/
def OrderedLevelsAlong (χ : ℝ) (u : ℕ → Strip A x y) (σ : ℕ → ℕ) {N : ℕ} (c : Fin N → ℕ → ℝ)
    (Z : Fin N → Finset ℂ) (v : Fin N → ℂ → M) : Prop :=
  StrictMono σ ∧ LevelsOrdered c ∧
    (∀ i, PrincipalLevel A L₀ L₁ χ (u ∘ σ) (c i) (Z i) (v i)) ∧ LevelsExhaust (u ∘ σ) c

end General

/-! ## Every member of the class of ordinary-stage families -/

section Members

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

-- The exponent fact of the retained `W^{1,4}` section spaces, the same instance constant as in the statement of
-- `degree-energy-bound` (`NativeSelectedStageEnergyBound.lean:49`), so that the index expressions coincide.
attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- **Action `ordered-levels`.** For every member `P`, every weight `δ` with `StageWeight G φ P δ` and every
index `k` there are a level cost `χ > 0` and a bound `B`, chosen before the stage, the chords and the sequence,
such that every sequence of original strips of a nonempty stage `P.data s` with fixed ends whose retained
`selectedSection` indices all equal `k` has, along one subsequence `σ`, finitely many principal levels (centres
`c`, exceptional sets `Z`, limits `v`) in full order exhausting it, with `N χ ≤ B`. -/
def OrderedPrincipalLevels : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) (k : ℤ),
    ∃ χ > (0 : ℝ), ∃ B : ℝ, ∀ (s : Finset E) (hs : s ≠ ∅) (x y : mixedStageChord G (P.data s) s)
      (u : ℕ → Strip (P.data s) x y),
      (∀ m, (fderiv ℝ (selectedSection G φ P hw hs (u m)).chart.sectionMap 0).index = k) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) (Z : Fin N → Finset ℂ)
        (v : Fin N → ℂ → Dart E → UnitSphere), (N : ℝ) * χ ≤ B ∧
        OrderedLevelsAlong (P.data s) G.vertexConstraint (edgeStage s) χ u σ c Z v

/-- **Consumer export of `ordered-levels`.** The same statement, with for every level the selected profile of
the existing general extraction (`GraphCoefficients.ActualStageSelectedProfile`, i.e.
`Floer.V4.NativeSelectedStripProfile` for the sphere-product form and inclusion) whose concentration set is the
exceptional set `Z i` and whose filled strip has complex map `v i`: the same `σ` and centres. -/
def OrderedSelectedProfiles : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) (k : ℤ),
    ∃ χ > (0 : ℝ), ∃ B : ℝ, ∀ (s : Finset E) (hs : s ≠ ∅) (x y : mixedStageChord G (P.data s) s)
      (u : ℕ → Strip (P.data s) x y),
      (∀ m, (fderiv ℝ (selectedSection G φ P hw hs (u m)).chart.sectionMap 0).index = k) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
        (p : ∀ i : Fin N, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
        (N : ℝ) * χ ≤ B ∧
        OrderedLevelsAlong (P.data s) G.vertexConstraint (edgeStage s) χ u σ c
          (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap)

/-- **General extraction for every stage** (package P3 of the plan). For every member there is a level cost
`χ > 0`, chosen before the stage, such that every sequence of original strips of any stage `P.data s` (the base
stage included) with fixed ends and energy at most `B` has ordered principal levels with selected profiles,
with `N χ ≤ B`. -/
def MemberOrderedLevels : Prop :=
  ∀ P : OrdinaryStageFamily G φ a F aL, ∃ χ > (0 : ℝ), ∀ (s : Finset E)
    (x y : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s))
    (u : ℕ → Strip (P.data s) x y) (B : ℝ), (∀ m, (u m).energy ≤ B) →
    ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
      (p : ∀ i : Fin N, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
      (N : ℝ) * χ ≤ B ∧
      OrderedLevelsAlong (P.data s) G.vertexConstraint (edgeStage s) χ u σ c
        (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap)

end Members

/-! ## The window lemma (package P2 of the plan) -/

section Window

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)

/-- **No concentration off the concentration set of a selected profile** (package P2). For every strip datum
`A` of the sphere-product form on the literal stage pair and every selected profile of a sequence `u` with
centres `c`, the translated strips `levelWindow u c` do not concentrate off the profile's concentration set, at
any positive threshold. (From the profile's compact-mass convergence and the integrability of the limit
density.) -/
def ProfileNoConcentration : Prop :=
  ∀ {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {x y : HamiltonianChord A G.vertexConstraint (edgeStage s)} {u : ℕ → Strip A x y} {c : ℕ → ℝ}
    {χ : ℝ} (p : GraphCoefficients.ActualStageSelectedProfile G u c χ),
    NoConcentrationOff (levelWindow u c) p.concentration

end Window

end JainFirst.Unconditional.OrderedLevels
