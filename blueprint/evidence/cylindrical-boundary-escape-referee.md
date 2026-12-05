# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: cylindrical-test-curves--fixed-boundary-structures and cylindrical-test-curves--end-escape-collar

Source: `research/agents/weight_actions/cylenddata/referee2/REPORT.md`

## Referee `beref` (5 Dec 2026): `cylindrical-test-curves--fixed-boundary-structures` and `--end-escape-collar`

Transcribed by the coordinator from the referee's final message (the referee could not write this file). The
referee's own file is `research/agents/cyl_end_data/referee2/beref_Check.lean` (287 lines).

**Verdict:** both actions are **ACCURATE WITH WORDING**. The Lean is sound, matches the manuscript and has clean
axioms. One record change is H: on `end-escape-collar`, the same-witness wording must be fixed before the node is
recorded as Formalized. Everything else is M or L.

### Check module

Strict `leanq check --agent beref --memory-mb 8192` exited 0 with no messages in 40.3 s (source sha256
`ceb09579…5037`). 21 enforced guards, all `[propext, Classical.choice, Quot.sound]`. `Boundary.Main` and
`Escape.Main` import into one module with no instance clash. Every module under review has a current build receipt
(source, artifact and direct dependencies match).

Consequences with content, `fixed-boundary-structures`:

- **B1 `endMap_literal`.** The bundled diffeomorphism's map is `nativeTraceEdgeEndMap` and its inverse is
  `nativeTraceEdgeEndHomeomorphInv`. The brane at `(s, true)` is that same diffeomorphism composed with
  `nativeStageParam s`.
- **B2 `endMap_holomorphic`.** `dΦ_x (J₀ v) = manuscriptUpper (s,true) (Φ x) (dΦ_x v)`: the push-forward relation
  (a pull-back would give `dΦ(J'v) = J₀(dΦ v)` instead).
- **B3 `manuscript_seeds`.** At every height, the seeds of `(∅,false)` and `(univ,false)` equal
  `mixedStageRoundData a`. Every true seed has slice `J₀` at time 0 and `Φ_*J₀` at time 1.
- **B4.** `¬ HeightStage G ∅`.

Consequences with content, `end-escape-collar`:

- **E1 `endVisits_false_requiredVisits`.** For any structures, `EndVisits … (s,false)` implies
  `StagePerturbation.RequiredVisits G a U A s`: same chords via `range_nativeStageParam`, and the same free target
  (`endFreeRegion_eq_round`).
- **E2 `manuscript_collar_chain`.** Fix the manuscript structures and any height with `hEnd` and `hFinite`. Using
  only the ∀-forms (`escapeNeighbourhood`, `smallCollars`, `endPerturbations`, `falseBaseCoefficientZero`), the
  chain gives an escape neighbourhood N, a collar U ⊆ N and an end family Q over U with `EndMembers`; zero base
  coefficients at the false indices; for every p and s, the visits at `(insert edge s, true)`, `(∅,false)` and
  `(univ,false)`, with upper slices `Φ_*J₀` and `J₀`.
- **E3 `manuscript_nonvacuous`.** One invocation of `exists_nativeCylindricalEnds_aligned_references` at the
  manuscript structures feeds E2, and gives `RequiredVisits` at every stage.

### Q1. Boundary structures

- **The map is the actual one.** `nativeTraceEdgeEndDiffeomorph` (Diffeomorph.lean:76–80) is built from
  `nativeTraceEdgeEndHomeomorph`, and its map is `nativeTraceEdgeEndMap` by `rfl` (:90).
  `eq_nativeTraceEdgeEndDiffeomorph` (:99) shows it is the only diffeomorphism with that map. The inverse is smooth
  (:55) via `nativeSphereEndDiffeomorph_eq_actual` (NativeCylindricalEndsLagrangian.lean:69).
- **Same map for the brane and the disc character.** The true brane is `nativeTraceEdgeEndMap ∘ nativeStageParam`
  (NativeCylindricalEndsSimultaneousImage.lean:191–196). The disc character of the image brane is transported by
  the same homeomorphism (NativeCylindricalEndCoefficients.lean:76–79).
- **J₀.** It is `potentialProductStructure` (the Riemann-sphere product structure), the structure of
  `mixedStageRoundData` and of the stage and vertex disc moduli; its compatibility is proved.
- **Convention.** `roundDiscHamiltonianPushACS Φ J = pullback Φ.symm J`
  (RoundDiscHamiltonianTransportBrane.lean:35–37). With `pullback h J = (dh)⁻¹ J_{h·} dh` (TauCeti
  Pullback.lean:136–138), this is `Φ_*J₀`: the manuscript's φ_*J_L on Φ(L); it matches `imageStructure` of the
  image disc moduli (GraphNativeDiscTransport.lean:85–86), and B2 confirms it.
- **Binder types.** `boundaryCompatible` (Structures.lean:72) and `manuscriptUpper_compatible` (:104) are in exactly
  the types of `hRef` and `hUpper`. E2 and E3 use them directly in `EndFamily`, `endPerturbations` and
  `escapeNeighbourhood`.
- **False seeds.** `falseSeedRound` (FalseSeed.lean:101) holds for every Φ, every a and every s, so ∅ and the full
  stage are included (B3). `mixedStageRoundData a` is the reference datum of `HeightStagePerturbation`. However,
  the stage packages are stated only for `HeightStage` (StageRegularity/Interfaces.lean:396–414), which excludes ∅
  (B4) and the full stage under `FinalDisjoint`. Extending them is the obligation of
  `false-end-residual-regularity`, which already records it; it is not this action's.
- **Statement vs Lean.** Nothing in the statement is missing from the Lean. The Lean additionally gives
  `falseBaseCoefficientZero` (:117) and `falseEndGenericAxes` (:141): adapter facts for
  `false-end-residual-regularity` that should not enter this statement. `endPerturbations_manuscript`
  (Main.lean:115) is an instance of `end-perturbations`. `exists_manuscriptHeight_smallCollar_endFamilies` (:124),
  `manuscriptSmallCollarEndFamilies` and `boundaryStructures` re-invoke the height selector (Main.lean:73), so they
  are non-vacuity corollaries only.
- **All `(s, true)` or only those containing the edge?** All of them, which is correct. `upper` is a total function
  on `Finset E × Bool`. The manuscript's rule applies to every Hamiltonian image Φ(edgeStage s), and any other
  value at the unused indices would be a new choice of structure.

### Q2. Escape collar

- **Quantifier order** (Escape/Interfaces.lean:108–116): ∀ height with `hEnd` and `hFinite`, then ∃ N ∈ 𝓝ˢ(chord
  starts of all `i : Finset E × Bool`), then ∀ U ⊆ N with `EndCollar`, ∀ Q, ∀ p, ∀ i, ∀ strip `u.Nonstationary`.
  Correct; it covers the outgoing-image indices, ∅ and the full stage.
- **Visit form.** `EndVisits` (:89–96) has exactly the shape of `RequiredVisits`
  (StagePerturbation/Interfaces.lean:122–130), and E1 compiles the implication. It supplies the open-set,
  free-region, nonzero-derivative and injectivity hypotheses of `surjective_stripWeightedUniversal_of_hilbertWindow`.
  The bounded window comes from shrinking W, and the support interior from `cutoff_active` plus `cutoff_support`.
- **Zero-energy argument.** Sound for every datum with the seed Hamiltonian, whatever its complex structure. The
  ball sits in the end Darboux chart of the seed; the chart depends only on the chord flow, which is transferred by
  `chordFlow_eq_of_hamiltonian` (Neighbourhood.lean:218–222).
  `chordFlowStrip_energy_eq_zero_of_compactDarboux_image` (ConfinedHamiltonianStrip.lean:39–53) holds for arbitrary
  `StripData`, which is compatible by construction. For a finite-energy strip (`Strip.finiteEnergy`) confined in a
  chart where both boundary branes are linear isotropic and transverse, the energy is the area; the area is
  topological, and here it is zero. So the members' agreement with the seed on the moving collar is not used. This
  matches the manuscript, where stationarity follows from local exactness alone (lines 2615–2632).
- **Same witness.** `retainedEscapeCollar` (Escape/Main.lean:48–54) gets its height from
  `exists_height_smallCollar_endFamilies`, which goes through Assembly.lean:67 to a fresh
  `exists_nativeCylindricalEnds_aligned_references`. That height cannot be identified with the retained one. The
  closing theorem must be `escapeNeighbourhood` (Neighbourhood.lean:285), applied at the retained height together
  with `smallCollars` (Collars.lean:48) and `endPerturbations` (Main.lean:45) at the same height, exactly as E2
  does. `retainedEscapeCollar` is a non-vacuity corollary only. "Fixed and retained" cannot be a Lean conclusion.
  It is a convention for the consumers: the final assembly obtains a, N, U and Q once, and every downstream theorem
  is quantified over all U ⊆ N with `EndCollar` and all Q. The escape agent's note ("Consumers take a, N, U, Q from
  retainedEscapeCollar") must not be followed.

### Q4. Inputs

- **`fixed-boundary-structures`:** `compact-end-branes` is used (`nativeSphereEndDiffeomorph_eq_actual` (:69) and
  `nativeTraceEdgeEndMap_mpullback` (:172) both live in its file). The statement of `transverse-test-image` is not
  used; only the definition and smoothness of the map sit in its file (SimultaneousImage.lean:79, 105). The
  false-seed conclusion uses the Cayley reference paths of `transverse-test-image--aligned-reference-family`.
- **`end-escape-collar`:** `end-perturbations` is used. `endPair_nondegenerate` (Neighbourhood.lean:100–112)
  re-derives exactly the content of `cylindrical-test-curves--end-nondegeneracy`, which is not an ancestor at
  present, so that arrow is missing. `hFinite` (`compact-end-chords-finite`) and the height
  (`common-height-family`) are used directly, but both are already ancestors.

### Required changes

#### `fixed-boundary-structures` (ACCURATE WITH WORDING)

- **M1 — split the false-seed conclusion** (an independent conclusion that holds for every Φ and every height).
  Statement becomes: "The actual end map Φ = nativeTraceEdgeEndMap is a smooth diffeomorphism of the sphere product
  with its explicit inverse. With the common lower structure J₀ (the round product structure) and the upper
  structures J₀ at the false indices (s, false) and the push-forward Φ_*J₀ = (Φ⁻¹)^*J₀ at the true indices
  (s, true), whose upper brane is Φ(edgeStage s), J₀ and every upper structure are compatible with the product
  form." New node `cylindrical-test-curves--false-end-round-seeds` (Formalized): title "The false end seeds are the
  round height datum"; statement "With Jref = J₀ and upper(s, false) = J₀, for every height a and every stage s
  (∅ and the full stage included) the seed of the false end index (s, false) is the round height datum
  mixedStageRoundData a."; needs `fixed-boundary-structures` and `transverse-test-image--aligned-reference-family`;
  consumer `false-end-residual-regularity`; evidence `falseSeedRound` (Boundary/FalseSeed.lean:101,
  `cayleyPath_self`); adapters compiled for the consumer: `falseBaseCoefficientZero` (:117),
  `falseEndGenericAxes` (:141).
- **M2 — theorem list and evidence.** Remove `boundaryStructures` and `endPerturbations_manuscript` from THEOREMS
  and from checks. Evidence sentence: "endPerturbations_manuscript and manuscriptEndPerturbations are instances of
  end-perturbations; exists_manuscriptHeight_smallCollar_endFamilies, manuscriptSmallCollarEndFamilies and
  boundaryStructures re-invoke the height selector and are non-vacuity corollaries, not a source of the height.
  falseBaseCoefficientZero and falseEndGenericAxes are compiled for the consumer false-end-residual-regularity and
  are not claimed by this action."
- **M3 — state the convention in the evidence:** "Convention: roundDiscHamiltonianPushACS Φ J₀ = pullback Φ⁻¹ J₀
  (RoundDiscHamiltonianTransportBrane.lean:35) and pullback Φ (Φ_*J₀) = J₀ (manuscriptUpper_true_pullback,
  Structures.lean:97), i.e. dΦ ∘ J₀ = (Φ_*J₀ ∘ Φ) ∘ dΦ: the manuscript's φ_*J_L, as for the image disc moduli
  (imageStructure, GraphNativeDiscTransport.lean:85)."
- **L1 — assumptions.** Replace "Φ_*J₀ on the outgoing image" with "Φ_*J₀ on every Hamiltonian image
  Φ(edgeStage s) (the cylinder uses those with edge ∈ s; another value at the unused true indices would be a new
  choice of structure)".
- **L2 — inputs.** Drop `transverse-test-image` (its statement is unused). Keep
  `cylindrical-test-curves--compact-end-branes`.
- **L3 — files.** Add `JainFirst/Pairwise/NativeCylindricalEndAmbientMap.lean` and
  `JainFirst/Pairwise/NativeCylindricalEndsLagrangian.lean`, and put line numbers in the evidence.
- **L4 — referee path:** the REFEREE file must hold this report.

#### `end-escape-collar` (ACCURATE WITH WORDING; H1 is required)

- **H1 — same witness.** Statement ending: replace "one such collar U and an end family over it are fixed and
  retained" with "At that height a collar U ⊆ N and an end family over U with the member properties of
  end-perturbations exist." Add to the assumptions: "Retention is a convention of the consumers, not a Lean
  conclusion: the final assembly obtains the height once (common-height-family), then N (escapeNeighbourhood), one
  collar U ⊆ N (smallCollars) and one end family Q over U (endPerturbations) at that height, and passes these same
  U and Q to every downstream theorem, each stated for every collar U ⊆ N and every end family over it." Evidence:
  "escapeNeighbourhood (Escape/Neighbourhood.lean:285) is the closing theorem, applied at the retained height with
  the conjuncts hEnd, hFinite of the one selector invocation, together with smallCollars (Collars.lean:48) and
  endPerturbations (Main.lean:45) at that same height. retainedEscapeCollar (Escape/Main.lean:48) re-invokes the
  height selector through exists_height_smallCollar_endFamilies and is a non-vacuity corollary only, not a source
  of the height, collar or family for downstream actions." Apply the same correction to REPORT, note, CHANGE and
  the check row ("Non-vacuity corollary; re-invokes the selector").
- **M1 — state the visit form.** Statement becomes: "For every height a at which every end index has nondegenerate
  chord endpoints and finitely many end chords — in particular the one retained common height, without a new
  selection — there is a neighbourhood N of the chord starts of all end indices such that, for every collar U ⊆ N
  (closed, every chord start in its interior), every end family Q over U, every parameter p and every end index i
  (the outgoing-image indices and the stages ∅ and full included), every nonstationary strip u of Q(p)(i) between
  the vertex brane and the end brane of i has a nonempty open set of points (s, t) of the open strip at which
  (t, u(s, t)) lies in the permitted region of U, ∂ₜu − X_H(u) ≠ 0 and the time–target map is locally injective
  (the visit form RequiredVisits of the Sard–Smale engines); in particular u leaves the moving collar. At that
  height a collar U ⊆ N and an end family over U with the member properties of end-perturbations exist."
- **M2 — inputs.** Add `cylindrical-test-curves--end-nondegeneracy`.
- **L1 — assumptions.** Add: "The escape uses only the Hamiltonian (local exactness in end Darboux charts); it
  holds for every datum with the seed Hamiltonian, whatever its complex structure
  (exists_endEscapeNeighbourhood_visits, Neighbourhood.lean:266); agreement with the seed on the moving collar is
  not used."
- **L2 — evidence.** Add line numbers (Interfaces.lean:80, 89, 108; Neighbourhood.lean:100, 143, 236–238). At a
  false index `EndVisits` is literally `RequiredVisits` (referee check E1).
- **L3 — Lean docstrings (optional).** Escape/Interfaces.lean:34–36 and Escape/Main.lean:10–16 present
  `retainedEscapeCollar` as the retained collar.

### Separate note (L)

The retained height must be the witness of the one selector invocation at
`(hJ₀, manuscriptUpper hR edge, manuscriptUpper_compatible hR edge)`. The hEnd/hFinite properties depend only on
the Hamiltonian, so a height selected at other structures transfers via
`nondegenerateChordEndpoints_iff_of_hamiltonian` and `chordEquivOfHamiltonian`. It must be transferred explicitly,
never re-selected.
