# Design decision for re-typing the cylinder over the end family (consult 023)

Tracked copies of the decision, its request and the audit cited by the blueprint records of the Claude lane (the `research/` folder is not tracked). Sources are named above each document.


---

## Decision: consult 023, reply of GPT Astra 6

Source: `research/agents/weight_actions/cylretyping/consult-023-reply.md`

**Decision: use (ii), preserving the seed API, in an isolated worktree owned by the cylinder-source maintainer. Record eight of the nine actions by A; use B only for whole-cylinder chord finiteness, where the member proof genuinely transfers the seed result.**

The [audit](research/agents/cyl_end_data/audit/AUDIT.md:11) supports generalization: the two Cayley-specific proof steps need precisely the boundary slices supplied by `EndMembers`. That does not justify changing 884 existing call sites, nor maintaining a parallel cylinder stack.

Add generalized declarations under distinct names, parameterized by `AlignedEndReferences`, and retain the existing seed declarations. **Preserve old computational definitions, exposedness and reduction behavior.** Existing theorem names can become seed specializations where their types and attributes remain unchanged. Do not assume that replacing every old definition with an apparently equivalent wrapper preserves `rfl`, `change`, or `import all` consumers. Where necessary, leave the old definition verbatim and prove its equality with the generalized seed instance. Unchanged downstream sources compiling is an acceptance condition.

The constructor must satisfy these exact requirements:

- `.ofEndFamily Q hQ p` uses `Q.data p i`. If the generalized construction retains `sphereHeightStripData`, prove its equality with `Q.data p i` at the retained height before using its final frame.
- The compact ends are literally the final frames of `Q.data p (endIndex edge s k)`, transported through the existing coordinate diffeomorphism.
- `finalFrame_freezeSmooth_zero_eq` proves one lower structure independent of **both** `p` and the index. Use the manuscript boundary structures from 022.
- Retain one family `F(p,s)` around each constructed baseline. Prove the baseline at `p = 0` equals the seed cylinder. Never invoke a height selector again.

The Codex owner of the completed cylinder sources should perform the core work under a narrowly assigned maintenance brief; the Claude coordinator should integrate it. Rule 5 remains in force for ordinary `weight_actions` agents. Use a branch/worktree with private build outputs, while respecting the same global two-process queue. Core edits still invalidate transitive imports despite API compatibility: schedule the rebuild and integration with the continuation and quotient lanes. Validate against their accepted source snapshots and land the core refactor plus constructor in **one integration commit**, not successive partial changes in the shared checkout.

The file order is:

1. Introduce the bundle and `.seed` upstream of `NativeCylindricalOriginalEndSplitData`; generalize that file’s construction and boundary proofs.
2. Add the generalized `ActualFamily` interface in `NativeCylindricalAdmissibleFamily`. Put `.ofEndFamily` and the literal-member constructor under `CylindricalEndData`, avoiding an import from core files into that downstream lane.
3. Extend readback, window and end-geometry declarations; extend only the graph/brane/transversality attachments needed by member consumers, following their import order.
4. Add member Fredholm statements and attachments, then regularity and continuation consumer fits. Finish with seed-compatibility examples, strict checks of affected imports, and enforced axiom audits.

For recording, use this rule: **keep a separate seed action active only when its mathematical conclusion is an actual prerequisite of the chosen member proof.** Reusing proof text, a generic engine, or a declaration for source compatibility does not qualify.

Accordingly:

- Apply **A** to both perturbation readbacks, `all-strip-fredholm`, all three window actions, and both end-geometry actions. Keep their IDs, state their member contracts, and mark them Open until those contracts are checked. Preserve the seed statements, proofs and original records as explicitly scoped evidence.
- Apply **B** to `whole-cylindrical-chords-finite`. Keep its Formalized seed statement, explicitly at the retained height. Add an Open member-finiteness action using that result and the chord equivalence from equal zero Hamiltonians on the same boundary labels. Move every member-dependent consumer to the new action. This is a genuine short transfer, so retaining its seed prerequisite follows the pruning policy.
- Retain the seed `common-spectral-weight` as input to the new `member-end-gaps`. Add `member-frozen-neighbourhoods`. Prune `actual-ambient-extension`, preserving its records and Lean outside the active graph.

Keep `aligned-reference-cylinder` strictly a construction action. Remove its Fredholm prerequisite and its bundled analytical conclusions. Treat b1–b8 as a work breakdown, not permission to bundle independent conclusions: Hamiltonian vanishing belongs to its existing action; chord protection needs its own statement; independent end-order or forbidden-carrier obligations must be separated if required by the proof. Apply the ten scope corrections, retaining only actual prerequisites.

**`all-strip-fredholm` becomes Open for the joint member statement.** For each required stage/profile, its window must precede `(p,b)` and the strip. Apply the arbitrary-parameter uniform engine to `(p,b) ↦ F(p,s)(b)`, with baseline `A(0,s)` and a proved common frozen set. The current seed-family Fredholm theorem does not supply that uniformity. Put the combined positive cap in `end-family-weight-cap`; do not infer it from separately chosen caps depending on `p`.

`cross-regularity` and `stationary-regularity` keep their IDs and Open statuses. Their general theorems remain useful evidence; close them only after attaching the actual member families, selections and common bounds. Add their real prerequisite arrows instead of hiding those prerequisites in the constructor. `selection-conjugacy` remains Formalized: its current statement is already genuinely generic.

The next agents should first record these scope corrections and agree the core/member interfaces. The boundary/escape referee and false-end adapter survey should finish independently of the refactor. False-end package adaptation—including empty and full stages—image-end decay/regularity, and compact spectral-gap transfer can proceed in parallel. Use the fixed-height escape theorem, `smallCollars`, and `endPerturbations` on the retained `a`; the existential assembly corollaries must not select another height.

Once the constructor exists, attach readbacks and member finiteness, prove common frozen neighbourhoods, then obtain joint Fredholm windows and the combined cap. Member regularity attachments and diagonal transfer follow; generic operator work can start earlier. Coordinate continuation bounds and selected endpoints with their owners.

Only after all required bounds are available retain `δ`, select the end tuple `p*`, and then select `b*_s`. Every subsequent construction uses the same `A*_s = F(p*,s)(b*_s)`.

Read-only review completed; no edits or builds.


---

## Request of consult 023

Source: `research/agents/weight_actions/cylretyping/consult-023-request.md`

## Consult 023 (5 Dec 2026, 18:45 CET): decide how to carry out and record the re-typing of the cylinder

You are consulted to DECIDE an engineering and recording question of a Lean 4 formalization (Floer-theoretic proof
of Jain's first unit-vector-flow conjecture). The project owner delegated the design decisions of this thread to
you (consults 021 and 022). You have read-only access to the repository in the working directory. Do not edit
anything; do not build. Give one decision with reasons, not a menu.

Standing rules of the project owner (binding): formalize the manuscript's route; no shortcut that adds mathematical
uncertainty to reuse code; the blueprint must correspond to the full proof (node policy: `AGENTS.md`, "Blueprint
nodes and pruning": one self-contained statement per node, honest status, same selected witnesses, keep only
prerequisites of the chosen proof, preserve pruned Lean and records).

### Read

1. Your decisions: `blueprint/evidence/cylindrical-regularity-decision.md` (021) and
   `blueprint/evidence/cylindrical-end-regularity-decision.md` (022). In 022 you wrote, for
   `cylindrical-test-curves--aligned-reference-cylinder`: "construct F(p,s) from the literal final-frame data of
   Q.data p (endIndex edge s k) … Remove the current bundle of counts, finiteness and Fredholm conclusions from this
   constructor node. Retype their separate actions to the same constructed families, retaining honest statuses."
2. The audit made for that instruction: `research/agents/cyl_end_data/audit/AUDIT.md` (all of it) and
   `research/agents/cyl_end_data/audit/audit.json`. Main findings: the explicit Cayley path is used in exactly two
   proof steps of the cylinder stack (`JainFirst/Pairwise/NativeCylindricalOriginalEndSplitData.lean:240-244` lower
   slice at t = 0, `:430-432` upper slice at t = 1), and both facts are conjuncts of `EndMembers` for every member
   `Q(p)`; nevertheless every Formalized action typed through `hRef upper hUpper` to `originalFinalData`,
   `actualSharedData`, `ActualFamily` is today a statement about the Cayley seed cylinder. The audit lists nine
   Formalized actions to re-type (`perturbation-end-readback`, `perturbation-lower-readback`,
   `whole-cylindrical-chords-finite`, `all-strip-fredholm`, `cylindrical-window`, `cylindrical-window--complex-structure`,
   `cylindrical-window--hamiltonian`, `end-blocks--constant-boundary-interval`, `end-blocks--constant-projection`),
   one superseded (`actual-ambient-extension`), ten needing only a scope wording, a split of the constructor into
   (a) the constructor and (b1–b8) separate actions (about 750 new Lean lines), and a recommended Lean approach:
   generalize in place with one bundled argument `AlignedEndReferences` (seed constructor `.seed hRef upper hUpper`,
   member constructor `.ofEndFamily Q hQ p`), which changes proofs in one file but signatures and call sites in 63
   files (884 occurrences, about 1,300 mechanically edited lines) and forces their rebuild; parallel modules would
   cost 3,000–3,500 lines.
3. The working conditions: `blueprint/coordination.md` (several sessions work in ONE shared checkout and push to
   `main` many times a day; the cylinder sources under `JainFirst/Pairwise/` belong to completed lanes of another
   session; other active lanes — continuation weight/end jets, native quotient coverage — import them);
   `research/agents/weight_actions/RULES.md` (this lane's rule 5: no edits of base modules; strict builds go through
   a queue with two Lean processes for all sessions together, so rebuilding some hundred modules takes hours and
   invalidates the other sessions' artifacts while it runs).
4. Today's results of this lane that are typed to the seed: `JainFirst/Unconditional/CylindricalRegularity/`
   (general theorems `residual_cross_levelRegular`, `family_stationary_levelRegular`,
   `Conjugacy.levelRegular_of_actualStripStateRegular`, and seed instances), `JainFirst/Unconditional/CylindricalFredholm/`,
   `JainFirst/Unconditional/CylindricalEndData/` (end family; `Boundary/`: manuscript structures; `Escape/`: escape
   collar).

### Decide

1. **Lean approach.** (i) In-place generalization of the cylinder sources with the bundled `AlignedEndReferences`
   argument, all call sites edited; (ii) in-place generalization that KEEPS the existing declarations as the seed
   instances (new generalized declarations under new names in the core files, old names redefined or re-proved as
   `… (.seed hRef upper hUpper)` so that the 884 call sites and the other sessions' sources compile unchanged), with
   only the consumers that need members moved to the general names; (iii) purely additive parallel modules in this
   lane's folders (no base edit); (iv) something else. Take into account: mathematical risk (none intended in any
   option), definitional-unfolding breakage of existing `rfl`-style proofs under (ii), rebuild cost and disruption of
   the other sessions, ownership of the files, and that the result must be the literal construction your decision
   022 prescribes (final frames of `Q.data p (endIndex edge s k)`, the one lower slice independent of `p`, no
   re-invocation of the height selector). Say who should do it and in what isolation (branch/worktree and one
   integration commit, or directly in the shared checkout), and the order of files.
2. **Blueprint recording.** Two honest ways were found: (A) the nine actions keep their ids, are restated for the
   families `F(p, s)(b)` over the end family, and become Open (with "proved over the Cayley seed" as evidence) until
   re-proved; (B) the nine Formalized actions keep their status with a scope sentence ("over the Cayley seed
   references"), and the re-typed statements become NEW Open actions (the audit's b1–b8) that take the constructor
   and, where the proof is a transfer from the seed (same chords, same frozen neighbourhoods), the seed action as
   inputs; consumers that use the selected datum `A*_s = F(p*, s)(b*_s)` move their arrows to the new actions; a
   seed action that no member action uses is pruned and preserved. Decide A or B (or a mix per action — then give
   the rule), with reasons from the node policy, and say what happens to today's two Open actions
   `cross-regularity` and `stationary-regularity` and to the Formalized `all-strip-fredholm` (whose member version
   must be joint over `(p, b)`) under your choice.
3. **Order of work** for the next agents, given that the false-end adapter survey and the referee of the boundary
   structures and escape collar are running: what to do first, what can run in parallel, what must wait for the
   generalized constructor.

Up to 1,100 words. Lead with the decision.


---

## Audit: cylindrical actions and the Cayley references

Source: `research/agents/weight_actions/cylretyping/AUDIT.md`

## Audit: which cylindrical actions are tied to the Cayley end references (agent `ret`, 5 Dec 2026)

Brief: `research/agents/cyl_end_data/BRIEF_AUDIT.md`. Decisions applied: consult 021
(`blueprint/evidence/cylindrical-regularity-decision.md`) and consult 022
(`research/agents/coordinator/consults/consult-022-reply.md`). Blueprint read with
`git show origin/main:blueprint/milestones.json` (origin/main `f6a7d25`). No cylinder Lean file differs between local
HEAD `36cbc9a` and origin/main, so all `file:line` below refer to the working tree; files marked "untracked" belong to
lanes still in progress. Read-only: nothing compiled, nothing edited outside `research/agents/cyl_end_data/audit/`.
Machine-readable rows: `audit.json` (same folder).

### 1. Main finding

The explicit Cayley path enters the whole cylinder stack in **exactly two proof steps**, both in
`JainFirst/Pairwise/NativeCylindricalOriginalEndSplitData.lean`:

* `:240-244` (`originalFinalData_common_lower`): the lower slice at `t = 0` is read from the seed by
  `nativeCylindricalEndReferenceData_lower`;
* `:430-432` (`originalFinalData_upper`): the upper slice at `t = 1` by `nativeCylindricalEndReferenceData_upper`.

For every member `Q(p)` both facts are conjuncts of `EndMembers`
(`JainFirst/Unconditional/CylindricalEndData/Interfaces.lean:207-208`: `freezeSmooth 0 = Jref`,
`freezeSmooth 1 = upper i`); the index- and `p`-independence of the final-frame lower slice is
`finalFrame_freezeSmooth_zero_eq` (`CylindricalEndData/FirstLemmas.lean:120`). Every other use of `originalReference`
(`NativeCylindricalGraphSelectedHeight.lean:59-60`, `CylindricalGraphFredholmTransversality.lean:218`) only equates
height flows, which depend on the Hamiltonian alone (`nativeTraceEnds_heightFlow_reference_eq`,
`NativeCylindricalEndsSimultaneousImage.lean:252`). All downstream modules use only: zero Hamiltonian of the final frame
(`rfl`), `actualSharedData_at_selected_end` / `_at_moving_lower` / `_moving_lower_intertwines`,
`actualCompactLower_compatible`, `originalLower`, and Hamiltonian-only objects (`originalMovedLower`, `lowerEmbedding`,
chord carriers). No downstream proof uses the time dependence, a formula or a bound of the Cayley path. (The other
uses of the Cayley lemmas are the seed statements themselves, about `Q(0)` by design:
`NativeCylindricalEndsAlignedReferences.lean:89-94`, `NativeCylindricalRetainedSpectralWeight.lean:129-152`,
`CylindricalEndData/Construction.lean:50-56`, `CylindricalEndData/Boundary/FalseSeed.lean:87-102`.)

Consequence: **no Formalized cylinder action is class H except the seed itself**
(`transverse-test-image--aligned-reference-family`). The Formalized actions that are typed to the Cayley objects
(class C) are all re-typable mechanically; the only non-mechanical new work is uniformity in `p` (one joint `(p,b)`
Fredholm attachment, a frozen-set lemma, a spectral-gap transfer).

But be exact about what is proved today: **every Formalized action typed through `hRef upper hUpper` to
`originalFinalData` / `actualSharedData` / `ActualFamily` is a statement about the Cayley seed cylinder
`A(0,s)` and its family, not about `A*_s`.** In particular:

* `continuation-data` item (3) is only about the seed baseline: `CylindricalContinuationFamily` over `actualSharedData`
  (`JainFirst/Unconditional/ContinuationData/Interfaces.lean:167-181`, `CylindricalMoving.lean:473`).
* `cylindrical-test-curves--actual-ambient-extension`, `--perturbation-end-readback`, `--perturbation-lower-readback`,
  `--whole-cylindrical-chords-finite`, `--all-strip-fredholm`, `cylindrical-window`, `cylindrical-window--complex-structure`,
  `cylindrical-window--hamiltonian`, `end-blocks--constant-boundary-interval`, `end-blocks--constant-projection` are
  typed to the seed (file:line in section 4).
* The compiled shape `EndDataRegular` (`JainFirst/Unconditional/CylindricalRegularity/Interfaces.lean:326`) asserts
  regularity of the fixed seed equations `P a = originalHeightData hRef upper hUpper a`; it must be replaced by the
  selector over `Q(p)`, not instantiated.
* The evidence Lean of `end-blocks` and `cylindrical-comparison--identify-triangular-complex`
  (`NativeCylindricalActualEnd*`, `NativeCylindricalGraphEnd*`) is typed to the seed baseline `actualSharedData`.

### 2. Notation

`a`: retained height (with `hEnd`, `hFinite`); `U`: retained collar; `Q : EndFamily hRef upper hUpper a U` with
`EndMembers` (end-perturbations); `E(p,i) := chordFinalFrameData (Q.data p i)`; `L(a)`: the time-0 slice of every
`E(p,i)` (height-flow transport of `Jref`; independent of `p` and `i`); `A(p,s)`: the edge-first cylindrical datum over
`E(p, endIndex edge s k)`, `k = 0,1,2` (today's `actualSharedData` is `A(0,s)`); `F(p,s)`: the retained admissible
family around `A(p,s)` over `bufferedWindow W`; `A*_s = F(p*,s)(b*_s)`. Labels `L₀` (lower brane support, from the
height flow) and `L₁` (trace × remaining stage) do not depend on the end paths.

### 3. Counts

92 rows (85 records with the brief's prefixes + parents `cylindrical-test-curves`, `cylindrical-window`,
`transverse-test-image`, `cylindrical-continuation-energy` + `continuation-regularity`, `continuation-maps`,
`continuation-homotopies--parameter-compactification`, found through their texts and needs). In addition 27 trace
records (`trace*`, `actual-trace-*`) match only because their file names contain "Cylindrical" (the trace, not the
ends): all N, not counted.

| class | Formalized (38) | Open / conditional (54) | total (92) |
|---|---|---|---|
| G generic (Cayley only instantiates) | 9 | 7 | 16 |
| C typed to Cayley, proof uses only member properties | 11 | 12 | 23 |
| H uses the explicit Cayley path | 1 | 1 | 2 |
| N no end paths | 17 | 34 | 51 |

The two H rows are the seed itself (`transverse-test-image--aligned-reference-family`) and
`--end-perturbations`, whose `EndFamily` is typed to the seed by design (`Q(0)` = seed; correct).

### 4. Formalized actions, row by row

Class, main Lean, use at `A*_s`, recommendation. "re-type" = statement over the members, Open until re-proved.

| id | cls | main Lean (file:line) | at `A*_s`? | recommendation |
|---|---|---|---|---|
| `cylindrical-test-curves` | N | `NativeCylindricalTestConfiguration.lean:248` | yes | stay |
| `…--unique-crossings` | N | `NativeCylindricalTestConfiguration.lean:123` | yes | stay |
| `…--full-incidence` | N | `NativeCylindricalTestConfiguration.lean:215` | yes | stay |
| `…--complete-shear` | N | `NativeCylindricalTestProfiles.lean:280` | yes | stay |
| `…--compact-end-branes` | N | `NativeCylindricalEndsLagrangian.lean:253,300` | yes | stay |
| `…--end-nondegeneracy` | N | `NativeCylindricalEndsAlignedReferences.lean:50` (wrapper of generic `NativeCylindricalEndsSimultaneousImage.lean:264`); members: `CylindricalEndData/FirstLemmas.lean:67`, `EndMembers` | seed suffices (Hamiltonian only); input of end-perturbations | stay |
| `…--compact-end-chords-finite` | N | `NativeCylindricalEndsAlignedReferences.lean:63-64` | seed suffices | stay |
| `…--actual-brane-attachment` | N | `CylindricalGraphBraneAttachment.lean:60,67,101,118` (`lowerBrane` uses only the height flow) | yes (labels of every `A(p,s)`) | stay; wording: labels independent of end data; its input `--actual-ambient-extension` can be dropped. The corollaries `:189,:207,:228` (typed to `actualSharedData`) are content of `--whole-cylindrical-chords-finite` |
| `transverse-test-image` | N | `SimultaneousHamiltonianImage.lean:45` | yes | stay |
| `…--common-height-family` | N | `NativeCylindricalEndsAlignedReferences.lean:50` | yes (same `a`; never re-select for `Q(p)`) | stay |
| `…--common-full-flow` | N | `NativeCylindricalEndsAlignedReferences.lean:65`; `NativeCylindricalEndsSimultaneousImage.lean:252` | yes | stay |
| `…--independent-data-interpolation` | N | `HamiltonianImageContinuationData.lean:146` | yes | stay |
| `…--continuation-weight`, `--continuation-sewing-weight` | N | `HamiltonianImageContinuationWeights.lean:186,201` | yes | stay |
| `cylindrical-window--boundary-tails` | N | `NativeCylindricalAdmissibleWindowGeometry.lean:93,103` | yes | stay |
| `lower-cylinder-weight--fibre-restriction` | N | `NativeImageCylinderCoefficients.lean:82` | yes | stay |
| `capped-weights--finite-profile-weights` | N | trine modules; no cylinder | no | stay (out of scope) |
| `transverse-test-image--zero-h-final-frame` | G | `HamiltonianImageStripData.lean:208` (any `P`) | construction input | stay |
| `transverse-test-image--common-lower-structure` | G | `NativeCylindricalEndReferenceData.lean:126` (hyp. `hFlow`, `hLower`); Cayley supplies `hLower` at `NativeCylindricalEndsAlignedReferences.lean:83-90` | seed statement NOT enough; member version = `EndMembers` last conjunct + constructor | stay; wording "for the seed paths `Q(0)`" |
| `cylindrical-test-curves--common-spectral-weight` | G | `NativeCylindricalRetainedSpectralWeight.lean:51` (any family `P`, hyp. `hEnd`, `hFinite`); instance `:129` | yes, for `Q(p*)` and the stationary strips of `A*_s`: NOT given by the seed statement | stay, wording "for the seeds"; new atomic `--member-end-gaps` (transfer: `EndSpectralRealization`, `NativeInterface/V2/Strips.lean:145-164`, uses `J` only on the chord graph, where `Q(p)` = seed by the collar conjunct `CylindricalEndData/Interfaces.lean:209-211`) |
| `…--literal-product-split` | G | `NativeCylindricalSplitData.lean:116` (any `Q : Fin 3 → StripData`, `h₀`, `c`) | construction input | stay; wording: "any three zero-H end data with one common lower slice" instead of "the aligned original references" |
| `…--whole-end-paths` | G | `NativeCylindricalSelectedSplitData.lean:70` (hyp. `hZero`); `NativeCylindricalEdgeFirstSplitData.lean:274` | construction input | stay; wording |
| `…--moving-lower-readback` | G | `NativeCylindricalSelectedSplitData.lean:86` (hyp. `hLower`); `NativeCylindricalEdgeFirstSplitData.lean:295` | construction input | stay; wording: drop "fixed original aligned reference family" |
| `…--admissible-perturbations` | G | `NativeCylindricalAdmissibleFamily.lean:65,108` (any base); `NativeCylindricalAdmissibleVisits.lean:189`; Cayley instance `NativeCylindricalAdmissibleFamily.lean:190,195`, `Visits.lean:239` | construction input (constructor applies `exists_family` to `A(p,s)`) | stay; wording: "around any zero-H base over the buffered window" |
| `cylindrical-window--end-bounds` | G | `NativeCylindricalAdmissibleWindowGeometry.lean:172,183,194` (any zero-H `A`) | yes (hyp. from re-typed `--hamiltonian`) | stay; wording |
| `cross-block-bubbles--nonstationary-residual-level` | G | `NativeCylindricalMatchedChainNonstationary.lean:58,105` (any `A`) | yes | stay |
| `cylindrical-test-curves--actual-ambient-extension` | C | `NativeCylindricalOriginalEndSplitData.lean:293,307,353,375,443`; Cayley only at `:240-244`, `:430-432` | yes — seed statement NOT enough | **superseded** by the constructor (a) below |
| `…--perturbation-end-readback` | C | `NativeCylindricalAdmissibleReadback.lean:145,160,175,192,204,217` | yes | **re-type** |
| `…--perturbation-lower-readback` | C | `NativeCylindricalAdmissibleReadback.lean:239,254` | yes | **re-type** |
| `…--whole-cylindrical-chords-finite` | C | `NativeCylindricalGraphSelectedHeight.lean:102,118,138`; `NativeCylindricalGraphFiniteChords.lean:113,122` | yes | **re-type** (~30-line zero-H chord transfer) |
| `…--all-strip-fredholm` | C | `CylindricalFredholm/Statements.lean:100,120,141`; `Main.lean:70,77,104,125`; `FamilySections.lean:80,139`; generic engine `CobordismFixedBoundaryFamilyUniformWeightFredholm.lean:53` | yes; also uniformity in `p` missing | **re-type** (joint `(p,b)`) |
| `cylindrical-window` | C | `NativeCylindricalAdmissibleWindowFamily.lean:80,92,108,125` (wrappers of generic `NativeCylindricalAdmissibleWindow.lean:54,114`) | yes | **re-type** |
| `cylindrical-window--complex-structure` | C | `NativeCylindricalAdmissibleWindowFamily.lean:71`; `Readback.lean:121`; `WindowContinuation.lean:175` | yes | **re-type** |
| `cylindrical-window--hamiltonian` | C | `NativeCylindricalAdmissibleReadback.lean:114,131,138`; `WindowContinuation.lean:167,186` | yes | **re-type** |
| `end-blocks--constant-boundary-interval` | C | `NativeCylindricalAdmissibleEndGeometry.lean:66,72` (wrappers of generic `NativeCylindricalDiagonalActual.lean:149`) | yes | **re-type** |
| `end-blocks--constant-projection` | C | `NativeCylindricalAdmissibleEndGeometry.lean:79,86,120,126` (wrappers of `NativeCylindricalDiagonalActual.lean:161,265`) | yes | **re-type** |
| `continuation-data` | C | items (0),(1) N; item (2) `CompactPairs.lean:159` = item (0) `:91` at the seeds; item (3) `Interfaces.lean:167-181`, `CylindricalMoving.lean:473` over the seed baseline only | item (3) no (replaced by `--selected-comparison-endpoints`); item (2) at `Q(p*)` is again an instance of item (0) | stay; wording: "(2) for the seed end data, an instance of (0); (3) over the seed baseline `A(0,s)` only" |
| `transverse-test-image--aligned-reference-family` | H | `NativeCylindricalEndReferenceData.lean:39,57,70,77,84,92`; `NativeCylindricalEndsAlignedReferences.lean:41` | only as seed `Q(0)` | stay; wording "these are the seed paths `Q(0)`" |

Open and conditional rows (status unchanged) are in `audit.json`. Their statements already name the selected data;
the C ones have Lean shapes typed to the Cayley objects that must be re-typed when the generalization lands:
`--end-family-weight-cap` (`CylindricalFredholm/Statements.lean:120`), `--end-data-regularity`
(`CylindricalRegularity/Interfaces.lean:326,335`, to be replaced by the selector), `--diagonal-split-transfer`
(`:351`), `--selection-conjugacy` (`:309`; generic core `Conjugacy/Main.lean:63`, instance `:108`, untracked),
`--cross-regularity` (`:243`; generic `Cross/Main.lean:66`, instance `:116`, untracked), `--stationary-regularity`
(`:247`; generic `StationaryMain.lean:69`, instance `:118`, untracked), `--diagonal-regularity` (`:254`),
`--all-strip-regularity` (`:208`), `--selected-comparison-endpoints` (`ContinuationData/Interfaces.lean:167`),
`end-blocks`, `cylindrical-comparison--identify-triangular-complex`. The CrossBlock rows are G (generic in `A`);
continuation-analysis, cylindrical-continuation-energy, capped-weights (proper stage), cylindrical-comparison
(index, end complexes) are N.

### 5. Re-typed statements (Formalized C rows; ids kept; Open until re-proved; old records preserved)

1. `cylindrical-test-curves--perturbation-end-readback`: For every parameter `p` of the end family, stage `s`, Hilbert
   parameter `b`, end `k ∈ {0,1,2}` and real time `t`: on an open neighbourhood of the `k`-th selected end fibre the
   member `F(p,s)(b)` is the product of the planar structure `i` and the compact end structure
   `E(p, endIndex edge s k)` in selected-edge coordinates, intertwining through the assembly derivative the full-dart
   final-frame equation of `Q.data p (endIndex edge s k)`; its Hamiltonian is zero; and every chord path stays outside
   the closure of the free region.
2. `cylindrical-test-curves--perturbation-lower-readback`: For every `p, s, b` and every point of every member of the
   affine moving lower family (both test graphs included), at time 0 the member `F(p,s)(b)` is `i` plus the one lower
   structure `L(a)` (pulled back to selected-edge coordinates), the same for all `p` and `b`, and intertwines the
   full-dart slice `L(a)` through the assembly derivative.
3. `cylindrical-test-curves--whole-cylindrical-chords-finite`: For every `p, s, b`, the complete outgoing chord carrier
   of `F(p,s)(b)` between `L₀` (outgoing) and `L₁(s)` is finite, and at every proper stage (`edge ∉ s`) so is the
   complete incoming carrier; these are the same chord paths for all `(p,b)`.
4. `cylindrical-test-curves--all-strip-fredholm` (joint): For the retained families `F(p,s)` (all `p`, all `s`) there is
   one window `(r, η)`, `0 < η ≤ r`, chosen after the families and before `(p,b)` and the strip, such that for every `p`
   and `b` every strip of `F(p,s)(b)` in the complete outgoing carrier — and at proper stages the complete incoming
   carrier — has its native frame, tube and zero-weight reference section with Fredholm derivative and, at every
   `0 ≤ δ < η`, a native weighted section with the same symbol, a Fredholm derivative of the reference index and, for
   nonstationary strips, the physical translation slice; and one cap `β > 0` such that every `δ ∈ (0, β)` lies in all
   these windows for all stages and all `(p,b)`.
5. `cylindrical-window`: Every strip of every member `F(p,s)(b)`, for every `p, s, b`, over both test graphs and every
   intermediate moving graph, and every moving-test-curve continuation formed within one family `F(p,s)`, lies in the
   common rectangle of radii `W.C + 2` and `W.H`.
6. `cylindrical-window--complex-structure`: For every `p, s, b`, outside the common rectangle the planar projection
   intertwines the complex structure of `F(p,s)(b)` — and of every same-family continuation — with `i`.
7. `cylindrical-window--hamiltonian`: For every `p, s, b` the Hamiltonian of `F(p,s)(b)` and of every same-family
   continuation is zero; hence its Hamiltonian vector field and its planar projection vanish.
8. `end-blocks--constant-boundary-interval`: For every `p, s, b`, the incoming strips of `F(p,s)(b)` satisfy the end
   order, and an incoming strip with equal planar end coordinates has constant lower boundary.
9. `end-blocks--constant-projection`: For every `p, s, b`, every equal-end incoming strip of `F(p,s)(b)` has constant
   planar projection on the compactified source, the forbidden incoming carrier is empty, and every outgoing strip lies
   over the unique outgoing crossing.

Superseded: `cylindrical-test-curves--actual-ambient-extension` (by the constructor). Wording fixes only (stay
Formalized): `--actual-brane-attachment`, `transverse-test-image--common-lower-structure`, `--common-spectral-weight`,
`--literal-product-split`, `--whole-end-paths`, `--moving-lower-readback`, `--admissible-perturbations`,
`cylindrical-window--end-bounds`, `continuation-data`, `transverse-test-image--aligned-reference-family`; and the Open
`--selected-comparison-endpoints` still says "A* = F(b*)" (should be "A*_s = F(p*,s)(b*_s)").

### 6. Proposed split of `cylindrical-test-curves--aligned-reference-cylinder`

**(a) Constructor (keeps the id; Open).** For the retained height `a`, collar `U` and end family `Q` with `EndMembers`,
for every parameter `p` and stage `s`: construct the cylindrical datum `A(p,s)` on the edge-first cylindrical target
from the literal final-frame data `E(p, endIndex edge s k) = chordFinalFrameData (Q.data p (endIndex edge s k))`,
`k = 0,1,2`, in selected-edge coordinates, with the one lower structure `L(a)` — the time-0 slice of these final frames,
the height-flow transport of `Jref`, independent of `p` and of the end index (`finalFrame_freezeSmooth_zero_eq`) — and
the prescribed upper slices; it is a compatible zero-Hamiltonian strip datum and `A(0,s)` is the seed cylinder; retain
one admissible family `F(p,s)` around `A(p,s)` over the buffered window. No counts, finiteness, Fredholm or readback
conclusions. Inputs: `--end-perturbations`, `--literal-product-split`, `--admissible-perturbations`. Lean (after the
generalization of section 7): `AlignedEndReferences.ofEndFamily Q hQ p`, `actualSharedData` at it, one lemma
`originalLower (X p) a = originalLower (X 0) a`, choice of `exists_family`; ~100 lines.

**(b) Separate actions, in dependency order** (ids of existing records kept; all Open):

| label | action | inputs | consumers | Lean work |
|---|---|---|---|---|
| b1 | `--perturbation-end-readback` (re-typed, §5.1) | (a), `--whole-end-paths` | b5, b6, b8, `--diagonal-split-transfer`, `end-blocks` | 0 after generalization (~170 as parallel module) |
| b2 | `--perturbation-lower-readback` (§5.2) | (a), `--moving-lower-readback` | b6, `--selected-comparison-endpoints` | 0 (~40) |
| b3 | `--whole-cylindrical-chords-finite` (§5.3) | (a), `--compact-end-chords-finite`, `--actual-brane-attachment`, `--full-incidence` | b8, `--cross-regularity`, `cross-block-bubbles--relative-chain-energy-index`, `cylindrical-continuation-energy--endpoint-caps`, `continuation-analysis--common-weight`, `cross-block-equation--rigid-finiteness`, `continuation-maps` | ~30 (zero-H chord transfer) |
| b4 | **new** `--member-end-gaps`: the δ₀ and gaps of `--common-spectral-weight` are realized by `EndSpectralRealization` for every `Q(p)`, every index and every chord (same chords; `Q(p)` = seed on the chord graphs) | `--common-spectral-weight`, `--end-perturbations` | `--end-family-weight-cap`, `--stationary-regularity`, `--end-data-regularity` | ~60 |
| b5 | **new** `--member-frozen-neighbourhoods`: for every stage `s` one closed set `K(s)` such that every `F(p,s)(b)`, all `p, b`, has the complex structure of `A(0,s)` off `K(s)`, and `K(s)` contains no `(t, x)` with `t ∈ [0,1]` and `x` a chord point | (a), `--end-perturbations`, b1 | b8, `--end-family-weight-cap`, `--selected-comparison-endpoints`, `continuation-analysis--common-weight` | ~150–250 (`K(s) = closure(freeRegion) ∪ K_end(s)`, `K_end` from the transported closure of the end free region; `EndFamily.frozen`, `Family.frozen`, collar conjunct) |
| b6 | `cylindrical-window`, `--complex-structure`, `--hamiltonian` (§5.5-7) | (a), b1, b2, `--admissible-perturbations`, `projected-floer-equation` | their current consumers; b7 | 0 (~100) |
| b7 | `end-blocks--constant-boundary-interval`, `--constant-projection` (§5.8-9) | b6, `planar-fibre-rigidity` | `--diagonal-split-transfer`, `end-blocks` | 0 (~60) |
| b8 | `--all-strip-fredholm` (joint, §5.4) | (a), b1, b3, b5, `--actual-brane-attachment` | `--end-family-weight-cap`, `--selection-conjugacy`, `--cross-regularity`, `--stationary-regularity`, `--diagonal-split-transfer`, cross-block actions, `continuation-analysis--endpoint-compactness` | ~350 (rerun `FamilySections.lean:80,139` with parameter type `HilbertParameters × HilbertParameters`, base `A(0,s)`, frozen set `K(s)`) |
| — | existing `--end-family-weight-cap` | `--end-perturbations`, (a), b4, b5, b8, `continuation-analysis--common-weight` | unchanged | (its own) |

Dependency order: (a) → b1, b2, b3, b4 → b5, b6 → b7, b8 → `--end-family-weight-cap`.

Total new Lean beyond the mechanical generalization: ≈ 100 + 30 + 60 + 200 + 350 ≈ **750 lines**; all other re-typed
statements are re-instantiations (0 new lines) once the generalization compiles.

### 7. Recommended Lean approach

**In-place generalization of the reference paths by one bundled argument, with the Cayley seed as an instance**
(what consult 021 asks: "aligned reference data carrying arbitrary compatible paths with the common lower and prescribed
upper slices"; "generalization, not instantiation").

```lean
structure AlignedEndReferences (E : Type) [Fintype E] where
  lower : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)
  lower_compatible : (sphereProductForm (Dart E)).Compatible lower
  upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)
  upper_compatible : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)
  ref : Finset E × Bool → StripData (sphereProductForm (Dart E))
  ref_lower : ∀ i, (ref i).complexStructure.freezeSmooth 0 = lower
  ref_upper : ∀ i, (ref i).complexStructure.freezeSmooth 1 = upper i
-- seed: ref := nativeCylindricalAlignedReferences hRef upper hUpper,
--       ref_lower/upper := nativeCylindricalEndReferenceData_freeze_zero/one (NativeCylindricalEndReferenceData.lean:84,92)
-- member: ref := fun i ↦ Q.data p i, ref_lower/upper := EndMembers conjuncts (CylindricalEndData/Interfaces.lean:207-208)
```

Keep `ref` as the pre-height reference and keep `originalHeightData X a i := sphereHeightStripData (X.ref i) a`: the
Hamiltonian field of `sphereHeightStripData` is the same term for every reference, so all Hamiltonian-only objects
(`originalMovedLower`, `lowerEmbedding (P a (∅,false))`, `movedLowerParam`, the labels `L₀`) are equal for all `p` by
a `rfl`-proof of the Hamiltonian equality (as in `NativeCylindricalEndsSimultaneousImage.lean:252-260`); the joint
`(p,b)` family then has one chord-carrier type. For a member, `sphereHeightStripData (Q.data p i) a = Q.data p i`
(5 lines, `EndMembers` conjunct 1).

Declarations that must change:

* Proof changes (only these): `NativeCylindricalOriginalEndSplitData.lean:221-244` (`originalFinalData_common_lower`:
  replace `:240-244` by `X.ref_lower`) and `:416-432` (`originalFinalData_upper`: replace `:430-432` by `X.ref_upper`).
* Definitions re-parameterized (signature only): `NativeCylindricalOriginalEndSplitData.lean:193-198` (variable block),
  `:201` `originalReference := X.ref i`, `:205` `originalHeightData`, `:209` `originalFinalData`, `:248` `originalLower`,
  `:252`, `:272` `actualCompactEnds`, `:275` `actualCompactLower`, `:279`, `:284`, `:293` `actualSharedData`, `:307`,
  `:353`, `:375`, `:401`, `:443`; `NativeCylindricalAdmissibleFamily.lean:180-197` (`ActualFamily`,
  `exists_actualFamily`); `NativeCylindricalGraphSelectedHeight.lean:35-46` (`originalMovedLower`), `:51-61`;
  `CylindricalGraphFredholmTransversality.lean:199-218`.
* Binder/call-site edits elsewhere: 63 files, 884 occurrences of `hRef upper hUpper` (largest:
  `NativeCylindricalOriginalEndSplitData` 55, `CylindricalRegularity/Assembly` 57, `NativeCylindricalGraphEndCounts` 39,
  `NativeCylindricalGraphSelectedHeight` 37, `CylindricalFredholm/Main` 36, `CylindricalRegularity/Interfaces` 35,
  `ContinuationData/Interfaces` 31; full list: `grep -rc 'hRef upper hUpper' JainFirst --include='*.lean'`),
  plus individual `upper i` → `X.upper i`, `hUpper i` → `X.upper_compatible i`, `hRef` → `X.lower_compatible`.
  `CylindricalEndData` stays seed-typed (`X := .seed hRef upper hUpper`); `.ofEndFamily` lives there.
* Origin audits to update: `NativeCylindricalSplitOriginAudit.lean`, `NativeCylindricalAmbientExtensionOriginAudit.lean`.
* Do not re-invoke the height selectors at `X(p)` (they choose a new height): `NativeCylindricalGraphSelectedHeight.lean:138`,
  `NativeCylindricalOriginalEndSplitData.lean:443`, `CylindricalGraphFredholmWeight.lean:86`; they are meaningful at the
  seed only.

Size: ≈ 60 new lines (structure, `.seed`, `.ofEndFamily`), ≈ 10 changed proof lines, ≈ 1,300 mechanically edited lines
in ~63 modules (including untracked lanes); full rebuild of those modules through `leanq` (hours of queue time). Old
Cayley statements become the instance `X := .seed …`; an audit module with `example`s restating them preserves them.
Risk: `convert!`/`change` steps with `transparency := .all` (`NativeCylindricalOriginalEndSplitData.lean:343,349`) may need
adjustment; no new mathematics.

Alternative (not recommended): parallel generic modules leaving the proved files untouched — ≈ 3,000–3,500 lines of
copied-and-adapted code (`NativeCylindricalOriginalEndSplitData` 480, graph ends/incoming/finite chords ~650, readback
and window wrappers ~400, end geometry/counts ~400, `CylindricalGraphFredholm*` ~430, `CylindricalFredholm` ~650) and a
duplicated API.

### 8. Observations for the coordinator

1. Lane rule `RULES.md` 5 forbids lane agents editing `JainFirst/Pairwise`; the in-place generalization touches 22
   committed `Pairwise` modules and the committed `CylindricalFredholm`/`ContinuationData` modules, so it needs your
   explicit authorization (one coordinated refactor, e.g. in a throwaway worktree), and must be synchronized with the
   untracked lanes typed to the Cayley objects: `CylindricalRegularity/{Cross,Stationary,Conjugacy,Main,StationaryMain}`,
   `ContinuationWeight` (`Interfaces.lean:138-188,256-275`, `CylindricalAllEnds.lean:89,184`), `ContinuationEndJets`
   (`CylindricalContinuation.lean:64`), `CylindricalEndData`.
2. `--stationary-regularity` and `--all-strip-fredholm` take `--common-spectral-weight` as input, but at `Q(p*)` they
   need the transferred gaps (`--member-end-gaps`); the seed statement does not supply them.
3. Consumers of `continuation-data` that use item (3) at the cylinder (`continuation-analysis--common-weight`,
   `--end-jets`, `--universal-onto`, `--endpoint-compactness`, `cylindrical-continuation-energy--fixed-boundary-collar`,
   `--analytic-correction-bound`, `capped-weights--continuation-broken-class`) work at the seed baseline unless they go
   through `--selected-comparison-endpoints` (some already do via `--sections`/`--parameter-data`).
4. Consumers of the re-typed actions keep their ids; only statuses change (Open until re-instantiated), so the arrows
   need no rewiring except: drop `--actual-ambient-extension` (superseded) from `--actual-brane-attachment`'s inputs,
   add `--member-frozen-neighbourhoods` and `--member-end-gaps` where listed in section 6.
5. Nothing in the base modules looks mathematically wrong for the new route; the only content that is genuinely
   Cayley-specific is the seed and the two readback steps above.
