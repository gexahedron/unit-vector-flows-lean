module

public import JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
public import JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import JainFirst.Native.NativeRelativeHilbertFamily
public import JainFirst.Native.CompatibleCayleyTangentCoordinates

/-!
# Statements for `cylindrical-test-curves--end-perturbations`

Survey `eps` (5 Dec 2026). **Statements only; nothing here is proved and nothing is assumed.**
Plan: `research/agents/cyl_end_data/survey/PLAN.md`. Decision: route A of consult 021
(`blueprint/evidence/cylindrical-regularity-decision.md`).

The action: "At the retained common height `a`, construct one separable-Hilbert-parameterized family `Q(p)` of
compatible isolated-end data, one datum per end index `i ∈ Finset E × Bool`, that varies only the time-dependent
complex structure, at interior times and outside fixed neighbourhoods of the chords: every member keeps the
height Hamiltonian, the common lower slice at time `0`, the prescribed upper slice at time `1` and the chord germs,
hence the endpoint nondegeneracy and the finite chord carriers; `Q(0)` is the aligned Cayley reference, and the
perturbation directions are dense in the permitted class."

## Objects

* `P a i = originalHeightData hRef upper hUpper a i = sphereHeightStripData (Cayley path Jref → upper i) a`: the
  seed of index `i` (aligned Cayley reference with the height Hamiltonian), the isolated-end equation of
  `EndDataRegular` (`CylindricalRegularity/Interfaces.lean:326`). The pair of index `i` is the vertex brane and
  `nativeTraceEndStageBrane … edge i` (for `i.2 = true` the outgoing-image brane, treated directly).
* A **collar** `U` (`EndCollar`): a closed set of points containing in its interior the start of every chord of
  every index. All indices have the same Hamiltonian, hence the same chord flow; the moving collar
  `{(t, x) | chordFlow t 0 x ∈ U}` contains every chord graph `{(t, γ t)}`.
* The **permitted region** `endFreeRegion a U = chordFlowFreeTarget (P a (∅, false)) U`: interior times
  `t ∈ (0, 1)` and points outside the moving collar. Its complement contains the two time-boundary slices (and all
  times outside `(0, 1)`) and an open neighbourhood of every chord graph.

## The family (`EndFamily`): a new structure, not an instance of an existing class

The field shape is that of `NativeCylindricalAdmissible.Family` (`Pairwise/NativeCylindricalAdmissibleFamily.lean:65`),
i.e. the output of the generic engine `exists_nativeRelativeHilbertFamily_of_relativelyCompactFreeRegion`
(`Pairwise/CobordismFixedBoundaryHilbertFamilyOnFreeRegion.lean:42`), on the sphere product with the sphere
inclusion/normalization of `HeightStagePerturbation`:

* the Cayley chart is centred at the **common lower slice** `Jref` (the same for every index);
* the seed is represented by its base coefficient: `J(P a i) = Jref (1 + C₀) (1 − C₀)⁻¹`;
* the member at `p` is `Jref (1 + C₀ + c(p)) (1 − C₀ − c(p))⁻¹`, `c(p) = nativeRelativeHilbertCoefficient …` of the
  ball chart of the separable Hilbert space at `p`: the dense compatible directions with cutoff active exactly on
  the permitted region;
* one parameter `p : HilbertParameters` for all indices; one datum per index, reused through `endIndex` downstream.

Why not an existing class: `OrdinaryStageFamily`/`HeightStagePerturbation` are round (`J₀`) at both boundary times,
centred at the constant `J₀`, carry the ordinary-stage Hamiltonian `mixedStageRoundData a` and the stage branes
only; the end seeds have the boundary slices `Jref`, `upper i`, a time-dependent seed and the outgoing-image brane.
`NativeCylindricalAdmissible.Family` lives on the cobordism target `Target D`, not on the sphere product.

## The statements

* `EndMembers` — the properties every member keeps (record statement, after "every member keeps").
* `EndPerturbations` — the action: for the retained height (`hEnd`, `hFinite`, the binders of
  `exists_selectedHeight_all_finite`) and **every** collar `U`, a family exists all of whose members satisfy
  `EndMembers`. The collar is quantified universally so that the regular selection (`end-data-regularity`) can
  first shrink it to the escape radius of nonstationary strips.
* The two first lemmas of the decision: `HeightFinalFrameCommonLower` and `ChordDataReferenceIndependent`.

`Assembly.lean` proves `EndPerturbations` from the package statements.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

/-! ## The two first lemmas (generic in the references) -/

section FirstLemmas

variable {E : Type} [Fintype E]

/-- **First lemma of the decision (lower alignment).** For arbitrary references with one common lower slice
`Jref`, the final-frame data of their height equations at one common height `a` have one common lower slice.
The consult's form (`consult-021-reply.md:58–66`): `Q a i := chordFinalFrameData (sphereHeightStripData (refs i) a) hσ`. -/
def HeightFinalFrameCommonLower : Prop :=
  ∀ {ι : Type} (refs : ι → StripData (sphereProductForm (Dart E)))
    (Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)),
    (∀ i, (refs i).complexStructure.freezeSmooth 0 = Jref) →
    ∀ (a : Dart E → Vec3) (i j : ι),
      (chordFinalFrameData (sphereHeightStripData (refs i) a)
          (sphereProductForm_isSymplectic (Dart E))).complexStructure.freezeSmooth 0 =
        (chordFinalFrameData (sphereHeightStripData (refs j) a)
          (sphereProductForm_isSymplectic (Dart E))).complexStructure.freezeSmooth 0

/-- **Second first lemma (reference independence of the chord data).** Two strip data with the same Hamiltonian
have the same chord flow, the same endpoint nondegeneracy against any pair of parametrized branes (the
`chordEndpointPairs`/`chordEndpointDifference` argument of
`exists_nativeTraceEnds_simultaneous_finite_chords_prescribedReferences`), and finite chord carriers together.
Applied to the seed and to every member of the end family (same Hamiltonian). -/
def ChordDataReferenceIndependent : Prop :=
  ∀ (A B : StripData (sphereProductForm (Dart E))), A.hamiltonian = B.hamiltonian →
    chordFlow A = chordFlow B ∧
    (∀ {F₀ H₀ N₀ F₁ H₁ N₁ : Type} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
      [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
      [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
      [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
      (j₀ : N₀ → Dart E → UnitSphere) (j₁ : N₁ → Dart E → UnitSphere),
      NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) A j₀ j₁ ↔
        NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) B j₀ j₁) ∧
    ∀ L₀ L₁ : Set (Dart E → UnitSphere),
      Finite (HamiltonianChord A L₀ L₁) ↔ Finite (HamiltonianChord B L₀ L₁)

end FirstLemmas

/-! ## The end family -/

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Fₛ" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "P" => originalHeightData hRef upper hUpper
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- The isolated-end chords of index `i` of a datum `A`: from the vertex brane to the end stage brane of `i`
(for `i.2 = true` the outgoing-image brane). -/
abbrev EndChord (A : StripData (sphereProductForm (Dart E))) (i : Finset E × Bool) :=
  HamiltonianChord A G.vertexConstraint
    (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))

/-- A closed collar of the chord starts of **every** end index of the seed at the height `a`. -/
def EndCollar (a : Dart E → Vec3) (U : Set Mₛ) : Prop :=
  IsClosed U ∧ ∀ (i : Finset E × Bool) (g : EndChord G edge hR (P a i) i), g.val chordStart ∈ interior U

/-- The permitted region: interior times, outside the moving collar of `U` under the common height flow (the
flow of every index; the representative `(∅, false)` is immaterial, `ChordDataReferenceIndependent`). -/
abbrev endFreeRegion (a : Dart E → Vec3) (U : Set Mₛ) : Set (ℝ × Mₛ) :=
  chordFlowFreeTarget (P a (∅, false)) U

/-- **The end family** `Q(p)`: one datum `data p i` per parameter `p` of the separable Hilbert space and end
index `i`, in the native Hilbert/Cayley representation centred at the common lower slice `Jref` (the field shape
of `NativeCylindricalAdmissible.Family`, consumed by the native Sard–Smale engines): base coefficient of the seed,
cutoff active exactly on the permitted region, joint smoothness, unchanged Hamiltonian, frozen to the seed at
`p = 0` and off the permitted region. -/
structure EndFamily (a : Dart E → Vec3) (U : Set Mₛ) where
  /-- The Cayley coefficient of the seed `P a i` about `Jref`. -/
  baseCoefficient : Finset E × Bool → ∀ q : ℝ × Mₛ,
    TangentSpace (sphereProductModel (Dart E)) q.2 →L[ℝ] TangentSpace (sphereProductModel (Dart E)) q.2
  /-- The compact support of the ambient Hilbert fields of index `i`. -/
  support : Finset E × Bool → Compacts (ℝ × (Dart E → Vec3))
  /-- The smooth cutoff of index `i`. -/
  cutoff : Finset E × Bool → ℝ × (Dart E → Vec3) → ℝ
  /-- The radius of the parameter ball of index `i`. -/
  radius : Finset E × Bool → ℝ
  /-- The member: one strip datum per parameter and end index. -/
  data : HilbertParameters → Finset E × Bool → StripData (sphereProductForm (Dart E))
  base_valid : ∀ i (q : ℝ × Mₛ), (baseCoefficient i q).toLinearMap ∈
    ((hω).symplecticFormAt q.2).compatibleCayleyBall (Jref.almostComplexStructureAt q.2)
  base_eq : ∀ i (q : ℝ × Mₛ), (P a i).complexStructure.tangentEndomorphism q =
    compatibleCayleyFormula (show Fₛ →L[ℝ] Fₛ from Jref.toEndomorphism q.2) (baseCoefficient i q)
  cutoff_smooth : ∀ i, ContDiff ℝ ∞ (cutoff i)
  cutoff_range : ∀ i, range (cutoff i) ⊆ Icc (0 : ℝ) 1
  cutoff_active : ∀ i (q : ℝ × Mₛ),
    cutoff i (q.1, sphereProductInclusion (Dart E) q.2) ≠ 0 ↔ q ∈ endFreeRegion hRef upper hUpper a U
  cutoff_support : ∀ i, tsupport (cutoff i) ⊆ interior (support i : Set (ℝ × (Dart E → Vec3)))
  radius_pos : ∀ i, 0 < radius i
  sameHamiltonian : ∀ p i, (data p i).hamiltonian = (P a i).hamiltonian
  jointSmooth : ∀ i, JointStripComplexSmooth (fun p ↦ (data p i).complexStructure)
  coefficient : ∀ p i (q : ℝ × Mₛ),
    (fun C : TangentSpace (sphereProductModel (Dart E)) q.2 →L[ℝ]
        TangentSpace (sphereProductModel (Dart E)) q.2 ↦
      C.toLinearMap ∈ ((hω).symplecticFormAt q.2).compatibleCayleyBall
          (Jref.almostComplexStructureAt q.2) ∧
        (data p i).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show Fₛ →L[ℝ] Fₛ from Jref.toEndomorphism q.2) C)
      (baseCoefficient i q +
        nativeRelativeHilbertCoefficient (sphereProductForm (Dart E)) Jref
          (sphereProductInclusion (Dart E)) (sphereProductNormalize (Dart E)) (support i) (cutoff i)
          ((OpenPartialHomeomorph.univBall (0 : HilbertParameters) (radius i)) p) q)
  frozen : ∀ p i (q : ℝ × Mₛ), p = 0 ∨ q ∉ endFreeRegion hRef upper hUpper a U →
    (data p i).complexStructure.tangentEndomorphism q = (P a i).complexStructure.tangentEndomorphism q

/-- **What every member keeps** (the record, after "every member keeps"), for every parameter `p` and index `i`:
the height Hamiltonian; the common lower slice `Jref` at time `0`; the prescribed upper slice `upper i` at time `1`;
the chord germs (the seed's structure on the moving collar, a neighbourhood of every chord graph); the seed at
`p = 0`; hence the endpoint nondegeneracy and the finite chord carriers of the seed; and the common lower slice of
the final-frame data of all indices (what the cylinder construction consumes). -/
def EndMembers (a : Dart E → Vec3) (U : Set Mₛ) (Q : EndFamily hRef upper hUpper a U) : Prop :=
  ∀ (p : HilbertParameters) (i : Finset E × Bool),
    (Q.data p i).hamiltonian = (P a i).hamiltonian ∧
    (Q.data p i).complexStructure.freezeSmooth 0 = Jref ∧
    (Q.data p i).complexStructure.freezeSmooth 1 = upper i ∧
    (∀ q : ℝ × Mₛ, chordFlow (P a i) q.1 0 q.2 ∈ U →
      (Q.data p i).complexStructure.tangentEndomorphism q =
        (P a i).complexStructure.tangentEndomorphism q) ∧
    Q.data 0 i = P a i ∧
    NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (Q.data p i)
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i) ∧
    Finite (EndChord G edge hR (Q.data p i) i) ∧
    ∀ j : Finset E × Bool,
      (chordFinalFrameData (Q.data p i) (sphereProductForm_isSymplectic (Dart E))).complexStructure.freezeSmooth 0 =
        (chordFinalFrameData (Q.data p j)
          (sphereProductForm_isSymplectic (Dart E))).complexStructure.freezeSmooth 0

/-- **The action `cylindrical-test-curves--end-perturbations`.** At the retained height (with the compact end
hypotheses of `exists_selectedHeight_all_finite`), for every collar of the chord starts there is an end family all
of whose members keep the seed data listed in `EndMembers`. -/
def EndPerturbations : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (U : Set Mₛ), EndCollar G edge hRef upper hUpper hR a U →
      ∃ Q : EndFamily hRef upper hUpper a U, EndMembers G φ edge hRef upper hUpper hR a U Q

/-! ## Packages -/

/-- **Package F (construction).** For every height and collar an end family exists (the generic free-region engine
applied per index with base `P a i` and the open, relatively compact permitted region). -/
def FamilyExists : Prop :=
  ∀ (a : Dart E → Vec3) (U : Set Mₛ), EndCollar G edge hRef upper hUpper hR a U →
    Nonempty (EndFamily hRef upper hUpper a U)

/-- **Package M (member properties).** Every end family satisfies `EndMembers`, at a height with the compact end
hypotheses (used for the nondegeneracy and finiteness conclusions). -/
def MembersOfFamily : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (U : Set Mₛ) (Q : EndFamily hRef upper hUpper a U),
    EndMembers G φ edge hRef upper hUpper hR a U Q

/-- **Package K (small collars; for the consumers).** At a height with finite chord carriers, every neighbourhood
of the set of chord starts contains a collar. Not an input of `EndPerturbations`; it makes the universally
quantified collar usable (the escape radius of `end-data-regularity` is such a neighbourhood). -/
def SmallCollars : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (N : Set Mₛ),
    N ∈ 𝓝ˢ {x | ∃ (i : Finset E × Bool) (g : EndChord G edge hR (P a i) i), g.val chordStart = x} →
      ∃ U ⊆ N, EndCollar G edge hRef upper hUpper hR a U

end JainFirst.Unconditional.CylindricalEndData
