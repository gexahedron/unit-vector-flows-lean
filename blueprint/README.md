# Jain’s first conjecture blueprint

[Open the current blueprint](index.html) · [Dependency tree](dependency-tree.html) · [Paper](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf).

The [version 2 reading guide](../docs/v2-comparisons-20261212.md) links the new comparison arguments to their uses in the proposed proof. A node’s status describes its Lean evidence. Revising the manuscript alone leaves that status unchanged.

## Numbered results in the proof

Select **Proof results** in the status legend of the [grouped view](index.html#v2) or the [dependency tree](dependency-tree.html#v2). The list follows the numbered argument for Theorem 1.1. Open a row for the manuscript statement, its separate mathematical actions and links to the relevant graph steps and Lean declarations. Each graph step links back to the results that cite it or to the closest downstream uses. Only the [separate manuscript report](../docs/v2-results.md) includes the three corollaries.

The two percentages answer different questions. A result counts once if all its conclusions have Lean matches under the printed hypotheses. The graph counts each step needed by the chosen proof once. For example, [Lemma 3.1](index.html#v2/lem:vanishing-end-caps) asks for caps at one constant end. The [paired cap action](index.html#vanishing-end-caps) supplies what the graph uses under assumptions at both ends. The single-end conclusion keeps its own Open action.

The [proof register](v2-actions.json) is keyed by TeX labels. Its `uses` links follow the paper’s argument, including uses of individual conclusions. They guide reading without adding edges to the Lean graph. The build traverses these links from Theorem 1.1 and checks that every proof entry is reached. Follow-on results live in [the separate consequences file](../docs/v2-consequences.json). The published views contain only the proof entries.

- Use `node` when a printed conclusion is already a graph action. It inherits the statement, hypotheses and current status.
- Use `match` with the exact source declarations and an explanation when the conclusion corresponds to a general theorem or several Lean results. Check that the hypotheses suffice and that all uses retain the same witnesses.
- Use `gap` for a missing conclusion or broader quantifier. Give the exact statement and explain what the existing evidence leaves open. A supporting theorem alone cannot promote the action.

Run `python3 blueprint/build.py` and `python3 -m unittest discover -s blueprint` from the repository root. The build checks the numbered statements against the manuscript, verifies the named declarations and source digests, and generates both views and the report. Review the affected mathematical claims before updating any digest. These checks do not run Lean or replace the project’s proof acceptance process.

## Views and builds

The first-line header switch opens either the **Grouped** view (`index.html`,
the default) or the **Dependency tree** (`dependency-tree.html`). Both show the
same complete mathematical DAG, node details, status legend, hover colors and
zoom controls. The dependency tree uses one top-down layout without area or
panel boxes; it retains every dependency, including shared prerequisites.

Hovering over a node highlights its inputs in blue and outputs in orange.
The two colors must never share a stretch of line or curve, even if they
travel in the same direction. Single crossings are allowed. Each build
checks every input and output pair on the rendered paths in both views.
Unrelated arrows may use a shared lane only in the same direction.

For an authorized change to arrow routes, preserve all saved positions with

```sh
python3 blueprint/build.py --relayout 'Describe the requested arrow change' --routes-only
```

Ordinary builds reuse both frozen layouts.

```sh
python3 blueprint/build.py
```

Generate or explicitly refresh the global tree layout with:

```sh
python3 blueprint/build.py --refresh-tree-layout 'Describe the authorized layout revision'
```

This never repositions the grouped view. Status and evidence updates need only
an ordinary build. The separate tree cache is checked against the mathematical
structure, so a changed DAG cannot silently display an outdated tree.

## Current status

Both views contain **599 actions and 1,516 arrows**, with **588 Formalized, 6 Open and 5 Conditional** actions. The theorem remains Open. The [proof note](evidence/support-20261212/README.md) explains how the restriction on bubble degrees replaces gluing at a disc and why the first torus comparison needs a common auxiliary end. Its [ledger](evidence/support-20261212/migration.json) records all 20 retired and 17 new Open actions. Three previously audited strip results are used separately. The [archive](atomic/history/support-20261212.json) retains the original records and evidence.

## Previous reconciliation

The [reconciliation record](evidence/finish-reconciliation-20261211/README.md) describes the preceding inventory and its disc and compact-comparison hypotheses.

Shared fixed-K compact/moving analysis and existing compact data/section/Fredholm results are reused. The subsequent [requested visual correction](evidence/layout-integration-20261211/README.md) integrates the new actions into existing related panels and removes the detached area. The former strict comparison and all affected original contracts remain preserved outside the active proof. No status promotion or fresh Lean execution is claimed.

## Earlier proof checkpoint

The following checkpoint is historical; its counts are not the current census.


That blueprint had **660 actions and 1,600 arrows**, with **608 Formalized,
52 Open and 0 Conditional**. The [final five proof deductions](evidence/proof-reduction-0afad-final/README.md)
remove five Open applications from the actual integration parent, reducing
**57 to 52 unfinished actions**. They derive the original homotopy physical-map
continuity and three complete collar-coverage conclusions from the original
coordinate and uniqueness inputs. Every original geometric hypothesis and
surviving prerequisite closure remains; no new action or status promotion
is added.

PRs #303 and #306 had already adopted the first five deductions from the
published checkpoint. Across both stages, the ten reviewed deductions take
**61 Open + 1 Conditional to 52 Open + 0 Conditional**. The earlier
parameter-Fredholm promotion and the newer supporting endpoint proofs are
preserved and credited separately. Both complete former K phase hypotheses
are carried verbatim from current K coverage to end-complex identification.

The revised paper includes the deductions, corrects the relative boundary
shear sign and updates all 88 manuscript reference searches. Exact source
bindings, complete archived contracts and independent integration and visual
reviews accompany the reduction. This is a proof-plan reduction using accepted
results, not a new Lean build or a claim that the remaining 52 obligations
are complete.

## Previous contribution records

The entries below record states and counts at their own integrations. The
current counts and inherited hypotheses are governed by the active blueprint
and the final reduction report above.

Supplementary [independent identity-face review and input-replay documentation](evidence/identity-face-count-969b/README.md) records the unchanged original accepted proof inputs and preserves the earlier integration packets. It leaves the active proof graph and its geometry unchanged.

The [same-family raw disc convergence deduction](../docs/validation/disc-raw-full-convergence-ea06/README.md) is now **Conditional** for the same selected local S and its complete face carrier, before choosing a collar. It retains the same P/W/C, physical scale, both sides, node and marked disc. Physical jets and the separately supplied full signed labelled class remain explicit; the existing local same-zero theorems supply native recovery and integrability. Neither jets nor integrability supplies class equality. All five current prerequisites and peer reductions are unchanged; ordinary-stage heads are supporting only.

At the 7cbd integration, the active blueprint had **678 actions and 1654 arrows: 606 Formalized, 71 Open and 1 Conditional**. The [ten-action proof reduction](evidence/proof-reduction-7cbd/README.md) removes **6 Open and 4 Conditional actions**, reducing the immediate integration baseline from **82 to 72 unfinished actions**. All five original conditional clauses remain verbatim with their existing Open producers; no new action or status promotion is added. The parallel end-breaking preglue proof is preserved and credited separately. Three freshly checked topology theorems support the exact original compactification deduction; the remaining reductions apply existing results on the original data. The revised paper, complete original contracts, declaration bindings and independent integration checks are recorded in the reduction report.

Earlier, the [nine-obligation continuation reduction](evidence/proof-reduction-920f/README.md)
removes **2 Open and 7 Conditional actions**, taking the fresh main integration
baseline from **92 to 83 unfinished actions**. It derives the physical continuation
equation from the same completed zero, proves homotopy-weight constancy by two
explicit labelled homotopies, and applies seven accepted same-data theorems directly.
Every surviving mathematical contract and prerequisite closure is preserved;
no new action or status promotion is introduced. The recovered-index shortcut was
rejected because its two relative-class carriers are not yet compared, and the
original index action remains Open. The paper and the active graph are updated;
this is a proof-plan reduction, not a new Lean compilation or a proof of the full theorem.

Each active node states one self-contained mathematical action, with its own status. The graph contains only the prerequisites of the full theorem. Completed and unfinished tasks outside that proof route are preserved separately. Node counts are not a measure of mathematical completion.

Formalized means the full stated theorem has its recorded proof evidence, including any explicitly stated generic hypotheses. Open means the construction or selected-data application has not been established. Conditional means a checked deduction still needs the geometric inputs linked by its `conditionalOn` arrows. Those inputs and their statuses appear in the node details; a conditional action cannot have no inputs or only formalized premise inputs.

At the uniform-energy integration, the blueprint had **733 actions and 1875 arrows: 613 Formalized, 108 Open and 12 Conditional**. The [uniform cylindrical continuation energy bound](../docs/validation/cylindrical-continuation-energy-f3f9/README.md) is now Formalized with its original statement and all five prerequisites.

The [further eleven-obligation reduction](evidence/further-proof-reduction-7257/README.md) removes **11 additional Open actions: 108 → 97**, and reduces all unfinished actions **120 → 109**. At that historical checkpoint, the blueprint had **722 actions and 1814 arrows: 614 Formalized, 96 Open and 12 Conditional**. No action is added or promoted. All surviving prerequisite closures, selected witnesses and Conditional records are preserved; three explicit common-domain continuity/source-gauge corrections remain Open. The revised manuscript and all 88 manuscript reference searches are checked. The [preceding fifteen-action reduction](evidence/proof-reduction-abd9/reconciled-summary.md) and parallel progress are preserved without duplicate credit.

The [compact-escape implication](evidence/compact-escape-20261210/mathematics.md) is now Formalized with its original first-countability and same-map subsequence-exclusion hypotheses. The accepted hosted proof adds no Open adapter; native exclusion, arc/ray constructions and collars retain their own obligations. The latest energy-convergence Conditional result and frozen geometry are preserved.

The [whole-strip continuation preglue-closeness implication](../docs/validation/continuation-preglue-closeness-69a1/README.md) is now **Conditional** for both signs and all nine original paper families. Residual-window vanishing and complete neck/tail confinement are derived from the original total-energy limit, retaining the same selected representatives and normalized necks. Its original broken-convergence and phase-normalization producers remain Open. This contribution adds no action and leaves Open plus Conditional unchanged.

The full theorem remains Open. [Earlier count summaries](evidence/initial-choice-simplification-20261210/prior-readme-summaries.md) and the contribution notes below retain their historical scope; action counts do not measure mathematical completion.

The nearby continuation-coordinate action is now formalized for all nine original paper constructors and both breaking directions, using the same positive weight, complete endpoint paths, preglue and retained frames. The proof recovers a state in the original weighted source, tube region and core, with exact compactified-map equality and the original coordinate-value bound. All 19 roots passed fresh strict compilation; the exhaustive audit covers 199 declarations, including 121 private declarations and all 41 required public heads, with only the standard three recursive axioms. The [mathematical report](evidence/continuation-nearby-coordinates-5f89.md) records the source, independent reviews and durably published original build evidence. This promotes one action; phase-slice, gluing and final-conjecture obligations retain their separate statuses.

<!-- BEGIN homotopy-end-breaking-preglue-158e -->
The §3.1 end-breaking preglue is **Formalized** for the actual retained round-trip homotopy, both attaching ends and every proper stage. The construction keeps the central continuation map and selected data fixed, translates only the autonomous strip, and proves smoothness, both complete outer chord paths and both boundary conditions for every sufficiently large gluing neck. Thresholds are pointwise in the configuration; the supplied finite family has a common threshold by the existing finite-bound and monotonicity lemmas.

Three fresh warning-as-error roots passed. The exhaustive audit covers 76 declarations (34 private), all 21 required public heads, complete types and definition bodies, using only the standard three axioms. The independently hosted receiver and full original-contract reviews passed. [Exact acceptance](evidence/homotopy-end-breaking-preglue-158e/acceptance.json) · [Compiled contract review](../docs/validation/homotopy-end-breaking-preglue-158e/compiled-contract-review.md) · [Independent executed review](../docs/validation/homotopy-end-breaking-preglue-158e/independent-executed-contract-review.md). The current-source review rechecks all 3,036 transitive project modules against the accepted producer. Three unnecessary analytic prerequisites are replaced by the two original, still-active Proved geometric-data inputs; all other action records and consumers remain. Regular parameter selection, error estimates, correction, gluing coverage and the final conjecture retain their separate obligations. No manuscript amendment is required.
<!-- END homotopy-end-breaking-preglue-158e -->

<!-- BEGIN disc-slice-coordinates56 accepted publication -->
The original [weighted disc-face coordinates](evidence/disc-slice-coordinates56/proof-report.md) action is Formalized. One positive physical tolerance and value bound apply to every ordinary stage, including the empty stage, and every original local-S face, node and sufficiently small scale in the same retained tube and positive weight. The recovered state belongs to the actual completed source and original region and gives the literal native map. Eight fresh strict checks, the exhaustive seven-origin/67-declaration/43-private/15-public-head standard-three-axiom audit, independent contract and complete-artifact reviews, and exact current-source compatibility passed. All 2923 transitive project sources and build configurations are unchanged from the successful producer. [Acceptance](evidence/disc-slice-coordinates56/acceptance.json) records the source, run and bounded evidence scope; corrections, PDE inverses, collars and compactification retain their separate statuses. Frozen positions, panels and header are unchanged.
<!-- END disc-slice-coordinates56 accepted publication -->

<!-- BEGIN actual-continuation-endpoint-attachments-19401 -->
## Original continuation class local constancy

The original class-local-constancy action in §3.1 is Formalized for all nine
required continuation cases, including both selected moving directions.
The same retained regular member gives local constancy of the original integral
class on the full native fibre; restriction gives the original index-one
statement. The original datum, positive weight, complete endpoints, actual
moving tracks and selected parameter are unchanged. One original regularity
selection supplies all required problems at once.

Ten fresh roots, 60 rehashed compiled companions, an exhaustive nine-origin audit
of 236 declarations (150 private), all 23 complete public types and independent
original-contract/complete-packet review passed. The six pre-existing geometric
modules are credited and unchanged. No manuscript correction is needed.
[Proof and scope](evidence/continuation-class-constancy-577a/proof-map.md) ·
[Complete accepted evidence](evidence/continuation-class-constancy-577a/accepted/README.md).

The prerequisite correction replaces only the unused broader relative moving-label
parent by the proved regularity selector. The original statement and assumptions
remain verbatim. Only the target node and its five incident routes move to retain
strict prerequisite ordering; all 790 other nodes, all 2332 other routes, the
visual areas and header are preserved.

## Actual continuation caps and endpoint area corrections

The actual continuation endpoint contribution constructs the full-product caps for the same one-way strips and the literal relative family at every nonnegative neck and both independent parameters. It retains the original datum, packet weight, selected families and base parameters, complete chord paths, charts and cuts. A common transverse reparametrization attaches those caps to a globally smooth finite window of the actual collared strip. The signed smooth ambient chain has exactly those three physical pieces, labelled sides and complete seam cancellation.

For that identical chain, evaluation of the integration cochain on it, minus the original finite strip area and actual lower-collar area, equals negative-cap area minus positive-cap area. This correction tends to zero; any positive allowance is fixed before the neck, both relative parameters and solution, while the later cut index may depend on the solution. The proof derives the finite-window change-of-variables identity and compact-rectangle integrability.

The two original actions become **Conditional**: endpoint-caps on its existing fixed-boundary-collar selected-data application, and endpoint-area-bound on endpoint-caps. Their statements and all original arrows are unchanged. The constructions themselves require no supplied cap, seam, chain or area conclusion. The upstream selected-family application, whole-strip/cut-invariant class, invariant area evaluation, Maslov/index comparison and final continuation energy remain separate. No manuscript amendment is required.

All thirteen owned roots (eleven implementations and two audits) pass fresh exact-source warning-as-error checks. The exhaustive actual-origin audits require 78 public heads (56 theorems, 20 definitions and two structures), include private/generated declarations and permit only `propext`, `Classical.choice` and `Quot.sound` recursively. Independent original-contract and executable/artifact reviews pass. The evidence distinguishes the fresh owned checks from the verified inherited dependency basis; this is a scoped acceptance.

[Mathematical report](evidence/actual-continuation-endpoint-caps-19401.md) · [Exact acceptance](evidence/actual-continuation-endpoint-caps-19401/verification.json) · [Accepted proof source `ef9e339665de`](https://github.com/gexahedron/unit-vector-flows-lean/commit/ef9e339665dee67d3ce70daf437f0691c383873d).
<!-- END actual-continuation-endpoint-attachments-19401 -->

## The actual weighted off-diagonal identity

The original discrete strip weight extends to the original exact compactification and equals a product on each prescribed broken pair. Boundary parity holds separately in every weight fibre. Splitting the original finite intermediate chord carrier into its two literal blocks gives dᵁa + adᵂ = 0 for the same selected family. [Strict verification](evidence/native-cylindrical-weighted-off-diagonal-identity.json).

## The actual cross-block index-two boundary

One graph selection supplies the original weight, gradient concentration exclusion and geometric compactification. Its open dense interior is the original index-two native quotient and its boundary consists exactly of the ordered actual rigid pairs, each with a genuine closed collar. The weighted identity is still separate. [Strict verification](evidence/native-cylindrical-original-index-two-boundary.json).

<!-- BEGIN db7a-selected-broken-weights -->
## Original cross-block broken weights and minimal-disc scale support

The [selected cross-block broken-weight contribution](evidence/selected-cylindrical-broken-weights.md) formalizes exactly `cross-block-equation--broken-end-weights`. For every full-index-two source sequence of the same selected incoming cylindrical member and every prescribed nonstationary pair satisfying the class-free geometric breaking predicate, the source's original integral class eventually equals the sum of those same two strip classes. The original signed exponents add, and the original native quotient weights multiply for every original coefficient character. Actual index-two profile extraction, prescribed-center capture and physical cuts supply the limiting class comparison. The final selector retains the original cap, rate, positive weight, local packet, end parameter, selection windows and one parameter per stage, shared by its profiles. Full chords and the original inverse-circulation convention are preserved.

The class law is eventual on the entire original source sequence, and concerns the prescribed pair itself. The proof derives complementary local mass from the same selected exhaustive profiles, constructs growing physical body cuts and complete neck control, and applies the compact-image labelled homotopy theorem. A bad-subsequence argument upgrades the further-subsequence result. The retained member supplies the original geometry, energy-index identity and mass estimate; the same original selection supplies all-strip regularity. Neither supplied profiles nor a limiting class or weight identity are additional premises.

The same packet supplies explicit positive smooth insertion rescaling, uniform scaled coordinate first jets on the closed strip and Hamiltonian-corrected physical first jets of the original minimal-disc preglues on the open strip, with a common constant for every fixed finite family. The raw longitudinal insertion derivative is `2 / epsilon` at the attaching node. The full actual face nonlinear remainder action `nonlinear-estimates` remains **Open**: the completed face chart, uniform Sobolev control, boundary-compatible frames and actual quadratic remainder are still required. [Disc-scale handoff](evidence/disc-nonlinear-scale-handoff.md).

All nine owned Lean roots have exact-source strict warning-as-error acceptance; the three exhaustive actual-origin audits allow only `propext`, `Classical.choice` and `Quot.sound` recursively. [Accepted source `9f7d01f222d0`](https://github.com/gexahedron/unit-vector-flows-lean/commit/9f7d01f222d062c9c1b00f3b84a7e595852b970e) · [Producer run `47800117891`](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47800117891) · [Complete acceptance](evidence/selected-cylindrical-broken-weights.json) · [Action and manuscript review](evidence/selected-cylindrical-broken-weights-action-review.md). Cylindrical boundary classification, compactification, collars and the weighted boundary-count identity retain their separate obligations. No manuscript amendment is required for these two contributions. The full Jain theorem remains Open.
<!-- END db7a-selected-broken-weights -->

## The original coherent ordinary-stage corrections

Seven exact applications are Formalized for the same once-selected coherent family: physical equation, smooth native recovery, finite original energy, eventual nonstationarity, original signed class addition, exact eventual total-energy addition and convergence of every physical spatial chart derivative. The original datum, weight, frames, offset, zeros, full chords and complete carrier, including the empty stage, are retained. One common later neck handles nonstationarity, class and energy; no neck-parameter derivative or collar is asserted. [Accepted evidence](evidence/ordinary-coherent-applications-accepted.json).

## Actual minimal-disc pregluing on the original paper carriers

The raw face-pregluing action is Formalized by the explicit cutoff-Cayley insertion and the original Hamiltonian flow, with complete native-square maps, smooth physical restrictions, original full ordered ends and branes, exact exterior chord tails and the same marked-disc core. The construction covers the entire original stationary-bubble sum, every ordinary stage including the empty stage, and both full fibres of the same selected local trine datum. A separately retained critical configuration keeps its literal disc without reselection. Only the unused face-classification input to this universal construction is removed; residuals, correction, class surgery, collars and full-building convergence remain separate. [Accepted paper-carrier evidence](evidence/native-disc-face-preglue-paper-accepted.json) and [generic construction](evidence/native-disc-face-preglue-accepted.json).

## The original cylindrical rigid quotient

The [original cylindrical rigid-finiteness contribution](evidence/cylindrical-rigid.md) proves the complete full-index-one native translation quotient finite for each pair of distinct original full chords. It constructs the index-one no-concentration argument, the unique unbubbled profile, convergence on the entire compactified strip and isolation in the original quotient. The literal retained outgoing application at every stage and incoming application under exactly `edge ∉ s` (including `s = ∅`) discharge their actual geometric, finite-chord, compact-window and factor-cost inputs. The same datum, family selection and original positive weight are retained throughout. **One existing action becomes Conditional** on exactly the original relative energy–index identity and all-strip regularity.

All **11 additive Lean sources** passed strict warning-as-error checks before the workspace outage; their exact source-bound receipts and logs are preserved. The comprehensive nine-origin audit covers **191 originating declarations**, including **137 private/generated declarations**, and guards **28 public heads** (27 theorems and one definition); recursive axioms are confined to `propext`, `Classical.choice` and `Quot.sound`. The recovery certificate distinguishes those historical compiler results from fresh source/configuration/dependency-pin checks. The lost complete transitive artifact manifest and private compiled outputs are not claimed recovered, and this recovery phase performs no new proof compilation. Four preserved auxiliary strict checks validate the one-line upstream import replacement; the current reverse-consumer source scope is checked separately. [Exact evidence](evidence/cylindrical-rigid.json) · [Independent review](evidence/cylindrical-rigid-referee.md). [Recovery boundary](evidence/cylindrical-rigid-recovery.md).

The earlier rigid-finiteness packet concerns the complete full-index-one quotient. Its native-zero recovery and isolated-to-index-one handoff are supplied by the later contribution below, under the same retained analytic inputs. The historical compiler and recovery evidence for that earlier packet remains separate.

## Cylindrical completed zeros and isolated counts

The cylindrical native-zero recovery contribution proves that every zero near a nonstationary centre of the original certified completed section is a smooth finite-energy original native strip with exactly the same physical map. The original physical phase then shows that an isolated orbit has full Fredholm index one. Together with the earlier reverse implication, this identifies the complete original isolated and index-one carriers. For distinct full chords, the retained outgoing application at every stage and incoming application under exactly `edge ∉ s` give finiteness of the whole isolated fibre under the original all-strip regularity, weight and selector margin. Both final theorems derive energy-index from the upstream identity for that exact retained member and original section selection. No energy-index, recovery or isolated-finiteness premise is separately supplied.

The thirteen additive implementation/audit sources have exact strict acceptance recorded in [the verification evidence](evidence/cylindrical-isolated-index.json). The exhaustive audit checks twelve actual implementation origins and requires 51 exported heads: 46 theorems and five definitions. Its complete observed inventory and recursive-axiom result are recorded in that certificate; only `propext`, `Classical.choice` and `Quot.sound` are allowed. [Independent source and paper review](evidence/cylindrical-isolated-index-referee.md).

The paper's negative-to-positive arrows correspond to native `Strip A positive negative`. Existing transpose adapters preserve the identical carrier and coefficient weight, so no additional paper edit is needed for this attachment. The retained stationary/cross constructions, common weight cap, diagonal regularity, all-strip member selection, construction of comparison families at the actual retained members, chain energy-index identity and same-selected-member rigid finiteness are Formalized in their separate upstream contributions. The selected-comparison contribution's paper correction and rebuilt PDF are preserved. The two final arbitrary-member theorems retain their original regularity and selector-margin hypotheses; intermediate recovery-based APIs keep their original explicit energy-index inputs. Finiteness for an identical full-chord self-pair, downstream analysis of the comparison families, their identification with independently selected ordinary-stage complexes, the full weighted matrix and its index-two boundary are outside this contribution. This evidence-only integration preserves the actual current-main action statuses, dependencies and frozen layout.

## Cylinders over the actual retained end family

The actual cylindrical construction now uses the literal final frames of every member of the retained end family `Q(p)`. One common lower structure, the whole seed cylinder at parameter zero, the original end and moving-boundary readbacks, and the same retained families `F(p,s)(b)` are proved. One closed set, chosen before both parameters, freezes every member and misses all complete relevant chords. The existing uniform analytic engine then gives one ordinary-strip Fredholm window before `(p,b)` and the strip. Complete chord finiteness, common confinement, projected rigidity and the forbidden incoming direction are proved for these actual members. **Thirteen existing actions become Formalized.** [Mathematical report](evidence/cylindrical-aligned-members.md).

All **31 additive Lean sources** pass strict warning-as-error checks. Four exhaustive audits cover **735 originating declarations**, including **394 private/generated declarations**, and guard **202 required public heads** in **27 implementation origins**. Recursive axioms are confined to `propext`, `Classical.choice` and `Quot.sound`. [Exact verification](evidence/cylindrical-aligned-members.json) · [Independent paper/contract review](evidence/cylindrical-aligned-members-referee.md).

The combined spectral/continuation/end weight cap, transfer to the retained member's diagonal operators, cylindrical regular parameter selection, independently selected comparison endpoints, compactifications, collars and final geometric count identities retain their separate obligations. Upstream whole-end-tuple residual regularity and generic diagonal splitting and frame transport are preserved. The reviewed R45 cone argument needs no manuscript change. Two blueprint corrections use the buffered confinement rectangle and state constancy of the planar projection along the lower boundary.

The concurrent Claude BaseCorrection/Recovery contribution supplies the exact base exterior surjectivity, retained base inverse, all-stage completed correction and its six recovery/invariant applications, under the recorded original-packet and retained-weight-cap hypotheses. It uses one retained `AllStageCorrectionFamily` of pointwise choices. The newer collar design will use a distinct coherent family over the retained frames, and downstream adapters must apply to arbitrary correction zeros or the announced general family interface. [Base correction review](evidence/base-stage-correction-referee.md) · [Recovery review](evidence/stage-recovery-applications-referee.md). Base limiting conservation, stable collar coverage and compactification remain open.

## Actual first-disc geometry and cylindrical factors

The [actual first-disc and cylindrical-factor contribution](evidence/native-paper-frontier.md) closes five paper-facing actions: extraction of the actual minimal disc, convergence of the entire punctured compactified strip, attachment at the marked node, the shrinking rectangular neck estimate, and conservation of the original integral class. The same selected sequence, original datum, full chords, translations, disc, centres and scales are retained throughout; the original edge exponent and Laurent weight follow from that class equality. Complete energy and integral-class conservation are also proved for the same supplied proper-stage index-one/index-two selections; the broader all-stage actions remain Open for base P(∅) accounting. Both actual cylindrical factors now have area–Maslov and even-area-period constructions. That contribution established the original-weight base neck inverse and completed Fredholmness. The subsequent BaseCorrection/Recovery contribution now supplies the exact exterior surjectivity, retained base inverse, all-stage completed correction and its six applications under its recorded original-packet and weight-cap hypotheses. **56 new Lean sources pass strict checks; 7 exhaustive audits cover 596 originating declarations (255 private) and 165 required exported heads.** Only `propext`, `Classical.choice` and `Quot.sound` occur recursively. The full graph theorem, stable collars and selected cylindrical attachments remain open. [Exact verification](evidence/native-paper-frontier.json).

Earlier contribution paragraphs are historical checkpoints; the current result supersedes their former proper-stage first-disc profile, body, node, neck and class-conservation gaps.

## Native chain indices and full isolated fibres

The [native chain-index and compactness contribution](evidence/native-chain-index.md) proves the actual source-minus-matched-chain Fredholm/Maslov identity at the original retained weight. It derives proper-stage index-one native convergence and isolation, **finiteness of every complete original isolated fibre at every stage**, the exact critical index-two concentration shape, and index two for the actual retained pairwise Newton correction. The base case uses the unchanged original local trine packet and the actual product quotient theorem. **33 additive Lean sources** pass strict checks; 5 exhaustive audits cover 410 originating declarations, 229 private/generated declarations and 89 required public heads in 28 implementation origins, with only the standard three axioms. Five precise blueprint actions become Formalized. At that checkpoint, the retained base inverse and complete all-stage correction family remained separate; they are now supplied by BaseCorrection/Recovery. Full stable compactifications and coherent collars remain open. The manuscript, parallel-agent sources, all node positions and surviving arrow geometry are preserved. Four reviewed incoming dependency sets now record the proved route instead of stronger unfinished constructions. [Exact verification](evidence/native-chain-index.json).

The contribution paragraphs below record earlier checkpoints; this current result supersedes their former cross-ended index and whole-fibre finiteness gaps.

## Proper-stage bubble estimates

The [bubble contribution](evidence/selected-stage-bubble-index.md) concerns one source strip, one principal strip with the same complete ordered Hamiltonian chords, and a finite family of actual disc or sphere components at the original boundary labels. It retains the supplied ordinary family P, original positive StageWeight and nonempty stage. Every operator index belongs to the actual derivative of the same selectedSection chart. Principal regularity means surjectivity of that retained full derivative; its genuine nonzero translation vector gives positive index when the principal is nonstationary.

The same-ended physical energy identity and actual component area identities prove that the explicit inequality `E(principal) + Σ area(component) ≤ E(source)` implies `index(principal) + Σ Maslov(component) ≤ index(source)`. For tame component structures, each nonconstant disc costs at least two and each nonconstant sphere costs at least four. These are native determinant indices of the actual original components.

| Source index and principal | Consequence under the physical mass inequality |
| --- | --- |
| Index at most one; regular principal | Every physical component is constant. |
| Index at most two; regular nonstationary principal | Every physical component is constant. |
| Index at most two; regular principal; a nonconstant component exists | Source index is two; principal index is zero and the principal is stationary; complete incoming and outgoing chords are equal. Exactly one component is an actual nonconstant Maslov-two disc, every other component is constant, and the original physical mass inequality is an equality. |

The physical-budget formulation assumes neither complete class conservation nor a no-neck equality. A separate class-defect theorem is available when the original labelled class decomposition is already supplied. The independently proved [ordered-level theorem](../JainFirst/Unconditional/OrderedLevels/Main.lean) already gives ordered principal levels and selected profiles on one subsequence, including their filled finite-energy strips and complete chord ends. The bubble estimates above still concern one same-ended principal. Matching the levels, attaching actual bubbles at their concentration points, proving the full building's physical mass budget and multilevel index-additivity, and stable-domain bookkeeping remain separate. The [ordered-level scope review](evidence/ordered-levels-referee.md) records that contribution's exact boundary.

All six sources passed strict checks, and the exhaustive actual-origin/export/kind audit covers 145 declarations, including 86 private/generated declarations, and guards 33 public theorems in five implementation origins using only `propext`, `Classical.choice` and `Quot.sound`. The [verification receipt](evidence/selected-stage-bubble-index.json) records the exact source and artifact scope. The broader `ordinary-index-two-bubble-control` action remains Open. This supporting contribution changes no action status, statement, dependency or graph geometry, and the manuscript remains R45.

## Actual admissible cylindrical family

The [new cylindrical contribution](evidence/admissible-cylindrical-family.md) constructs one supported compatible Hilbert family around the same original full-dart datum, with its native coefficient, fixed support and cutoff active throughout the permitted free region. Complete chord paths, original end equations and the whole moving lower boundary are retained. The explicit common rectangle confines all ordinary members and the actual smoothly varying continuation data constructed from that same family. Literal compact-end homeomorphisms preserve full strips, real-translation quotients and isolated carriers; whenever the original compact isolated carrier is finite, they identify its weighted count with the ambient count under the same restricted evaluation.

Exactly these ten actions are newly Formalized:

| Action | Proved scope |
| --- | --- |
| `cylindrical-test-curves--admissible-perturbations` | Construct the actual supported compatible family. |
| `cylindrical-test-curves--perturbation-end-readback` | Retain the full original equations on open end-fibre neighbourhoods. |
| `cylindrical-test-curves--perturbation-lower-readback` | Retain the original structure on the whole moving lower boundary. |
| `cylindrical-window--end-bounds` | Bound all complete original chord paths in the prescribed rectangle. |
| `cylindrical-window--boundary-tails` | Prove one height bound and finite tail-height set for all original tracks. |
| `cylindrical-window--complex-structure` | Prove the actual exterior projection intertwines the native complex structures. |
| `cylindrical-window--hamiltonian` | Prove the native Hamiltonian field has zero planar projection. |
| `cylindrical-window` | Confine every ordinary strip and constructed moving continuation of the same family. |
| `end-blocks--constant-boundary-interval` | Prove constancy of the planar projection along the whole lower boundary for actual equal-end strips. |
| `end-blocks--constant-projection` | Prove constant planar projection on the full compactified strip. |

The 15-source [verification receipt](evidence/admissible-cylindrical-family.json) records strict source/import/configuration/five-artifact checks and three exhaustive actual-origin audits: 402 declarations, 175 private/generated declarations and 110 required exported heads in 12 implementation origins, with only the standard three axioms. The actual cross-incoming universal derivative is also proved onto under Fredholmness of the same native spatial linearization. This supports regularity; selecting regular parameters and identifying separately selected ordinary/continuation data remain open. The broader end-block complex identification, off-diagonal compactification and finite regular continuation maps are not promoted. The R45 manuscript, all statements and dependencies, and the frozen graph geometry are unchanged.

The [Fredholm-frontier review](evidence/admissible-cylindrical-fredholm-frontier.md) identifies an existing native uniform-section theorem and geometric suppliers for the ordinary supported-family specialization. The actual joint end/member specialization is now proved by the aligned end-family contribution above. The broader moving-boundary and homotopy sections, selected-endpoint attachments and combined common-weight construction retain their separate obligations.

The [paper-specific analytic attachment contribution](evidence/paper-analytic-attachments.md) closes two further complete actions: actual smooth nonlinear CR sections on every original graph-disc Maslov-two fibre, and the restored original-weight error for the literal preglue at every ordinary stage, including the protected base. It also constructs full ordinary cylindrical count sections and one joint initial compact/count weight; at that historical checkpoint, general admissible families and moving-boundary comparison/homotopy were still outstanding. The aligned end-family contribution above now closes the ordinary-family Fredholm specialization; moving-boundary and homotopy attachments remain separate. All 29 new sources passed strict local checks and exhaustive audits (795 declarations, 168 required public heads in 26 implementation origins), with independent source and contract review. Statements, arrows and frozen positions are unchanged.

The [paper-geometric attachment contribution](evidence/paper-geometric-attachments.md) closes four exact actions on the original data: actual cylindrical branes, complete finite cylindrical chord carriers, literal physical pregluing at every ordinary stage, and native tubes for every original graph-product Maslov-two evaluation fibre. All 22 sources passed strict local checks; exhaustive audits cover 692 declarations and 152 required public heads in 18 implementation origins, with independent mathematical review. At that checkpoint, full graph operator endpoints, restored-section gluing, native recovery, collars and the final finite-count witness remained open; the newer analytic package above records the subsequent progress. The integrated upstream frozen structure and positions are unchanged.

The [actual cylindrical ambient extension](evidence/actual-cylindrical-ambient-extension.json) is now formalized: its zero-H datum uses the full original dart ambient, actual unchanged factors and the same original reference equations. Strict local compilation, the 74-export origin/axiom audit and independent mathematical/artifact acceptance passed. The actual brane attachment is now supplied by the separate paper-geometric package; weighted operator transport and regularity retain their own scopes. The existing graph structure and layout are unchanged.

The [current native graph-disc and retained-data contribution](evidence/native-disc-graph-attachments.md) adds 11 strictly checked mathematical packages (47 Lean sources). It proves the exact active-factor, complete same-height native-torus fibre and same ordinary-family potential-cancellation actions. Its supporting evidence retains the open statuses of compactification, whole graph-product charts, geometric squares and selected cylindrical/continuation constructions. Both local analytic endpoints, original full native counts/stable-tree reductions, common-background potentials, and complete graph/cylinder carrier and signed-class/count attachments have their separate exact receipts. The [integration receipt](evidence/native-disc-graph-attachments.json) and [independent review](evidence/native-disc-graph-attachments-review.json) pin the sources and revised action contracts. The [earlier seven-package contribution](evidence/paper-novel-formalization.md) retains its historical verification and scope records.

The [actual vertex and all-stage Maslov identities](evidence/native-maslov-degrees.json) are formalized on the original integral classes and degree vectors. Strict canonical builds, both exhaustive origin/export/axiom audits and independent mathematical/artifact acceptance passed. The original incidence data and one ambient lift remain fixed throughout. Physical Fredholm index, regularity and geometric energy-budget attachments remain separate.

The ordinary-stage inverse, weighted shift and represented quotient are open applications to the same selected family P. Their graph now exposes one selected weight, the original physical sections, Fredholmness, full chord-end jets, the represented translation vector, its nonvanishing, and the continuous shift lift. The fixed-zero-H lemmas and unused finite-joint alternative remain preserved outside the active graph. Selected-witness bindings retain the same P, δ, section, vector and lift across each application.

The full theorem remains open. A proved implication with stated hypotheses does not mean that its missing geometric inputs have been constructed. Selected local trine results, remaining ordinary-stage constructions and independent-data cylindrical continuation retain their distinct scopes. All properties of selected data refer to the same specified witnesses.

R53 supplies chosen C0 local identifications of the full retained local-S weighted splice source and real-coordinate neighbourhoods at supplied exact native recoveries of sufficiently long corrections. P source identifications, coherent neck families and actual S/P smooth finite-energy recovery remain open. The current action graph separates these scopes. The local R45 manuscript and all prior source/record/evidence history remain preserved; local Darwin replay is pending.

The compact-window jet contribution proves all physical derivatives of the same exact native local-S correction maps converge on closed-strip chart windows, uniformly over actual correction and recovery choices. It derives compact first-gradient bounds by normalized plane/half-plane rescaling, with no energy-budget or concentration-free premise. Its class/energy adapter gives the existing strip-level broken convergence relation. The graph now separates that proved supplied-recovery implication from the Open actual-P jet convergence action. Recovery existence, spherical `FullConverges` identification, coherent packet choices and collars are separate. See [the exact verification scope](evidence/compact-window-jet-convergence.json).

The [retained cylindrical profile-mass construction](evidence/retained-cylindrical-profile-mass.json) now formalizes `cross-block-bubbles--profile-bubble-mass`, `cross-block-bubbles--residual-chain-index` and `cross-block-bubbles`. Concentration in an original full-index-two fixed-ended sequence on a retained outgoing or required incoming member supplies one strict original subsequence and one finite matched profile chain with the original full chords, physical convergence, compact-mass readback and original-energy +2π bound. Claude’s retained-member energy–index theorem and the selected regularity/translation argument give opposite total-index bounds on that same chain. One call of the original selector retains all original parameters and selections, with no standalone hEI/hMass/hReg premise. The finite full-chord prerequisite is explicit. Supporting original coefficient consumers retain their actual profile/order/complement-mass inputs; the full broken-end weight action stays Open. Full compactification, collars, the weighted boundary identity and continuation bubbling remain separate. Six now-unused proved trine translation features remain available only in the preserved catalogue/history. The exact R53 source and real-coordinate implications keep their accepted scopes.

The active proof uses the original homeomorphic native collars, geometric coverage and the equivalence between collar tails and convergence to their designated faces. The internal weighted correction sources and frames retain their original norms. The direct classwise boundary count consumes these native collars; the additional polygon Sobolev realization belongs to a stronger preserved acceptance interface. See the [reconstructed mathematical argument](evidence/open-obligation-reduction-20261210/mathematical-reconstruction.md). The stronger C∞ neck-parameter endpoint remains outside the active graph.

## Preserved work

The [original bundled records](bundled.html) preserve all 208 cards before this revision, including their complete progress lists and source references. The earlier [archived routes](archived.html) retain all 235 older records. Their Lean sources remain in place.

[The action catalogue](atomic/catalogue.json) retains the decomposed actions, including those omitted from the current graph. [Relevance decisions](atomic/decisions.json) explain which actions the chosen proof consumes. [Coverage](atomic/coverage.json) maps every original card to its decomposition or historical disposition; [the manifest](atomic/manifest.json) binds the unchanged historical records. Internal construction lemmas, superseded alternatives and verification chores do not acquire active nodes merely because they occur in a source file or a previous progress report.

## Rebuild

The graph is arranged in seven lightly shaded proof areas, divided into 34 smaller panels. Within each panel, prerequisites are above their results and dependency arrows run downward. The softly tinted area pills in the header zoom to a region; **Fit** returns to the whole proof. Node colors still indicate proof status. An Open node has a bold dark border when all its inputs are Formalized; this is recalculated on every rebuild and does not change its status. Its width adapts to zoom, staying visible in the overview without overwhelming small nodes. Connections between panels are lighter, and hovering or focusing a node highlights its incoming and outgoing arrows.

The area assignments are in `layout_areas.json`; they do not change the mathematical groups, statements or dependencies. The positions are saved in the frozen layout and reused by ordinary rebuilds. An explicitly requested visual reorganization uses `python3 blueprint/build.py --relayout "the user request"`; that command checks that the mathematical structure is unchanged.

From the repository root:

```sh
python3 blueprint/build.py
```

This regenerates the actual `blueprint/index.html`. Refresh that file after rebuilding. The optional `python3 blueprint/serve.py` serves those same files locally.

The builder checks the single-action schema, declared full-proof prerequisite closure, acyclicity, source paths, preserved original records, mathematical references and locked graph layout. Every conditional premise must have an incoming arrow, and a Formalized node cannot await an unfinished input. Selected-witness bindings must be supplied by dependencies without changing across an arrow. The source-audit receipt binds every active statement, status and input list to its review and pins every cited or checked source. Unreviewed contract changes, missing review rows and missing or changed source fingerprints are rejected. These checks detect drift; they do not prove that the inputs discharge every mathematical hypothesis. Update the affected source review when intentionally changing a contract. Edit the action catalogue, relevance decisions and `milestones.json` together; update `math-references.json` for retained actions. An explicitly requested structural revision can refreeze the layout with `--freeze` and its recorded user request.

Keep the main header limited to the title, status legend, proof-area navigation and zoom/fit controls. Verification details belong in evidence metadata, not the header. Future source deliveries must be mapped onto these precise actions; do not restore bundled cards or unnecessary tasks from an older revision.

The ordinary-stage smooth-convergence and graph vertex-disc contribution retains the original physical maps, selected profiles, full integral classes and marked conformal quotient. Its [aggregate checked scope](evidence/native-stage-vertex-disc.json) records the actual stage C0-to-all-jets theorem and original vertex evaluation homeomorphism at their earlier verification boundary. The current native-data contribution adds the actual determinant attachment; native recovery and the remaining whole graph-product endpoint/collar constructions stay separate.

The [common spectral weight for the retained cylindrical ends](evidence/retained-spectral-weight.json) is Formalized. The theorem keeps the already selected height, reference family and full original chord carriers fixed. Its implementation and exhaustive origin/export/axiom audit passed strict local Lean checks and independent mathematical review.

The [selected-stage small-energy derivative estimate](evidence/ordinary-stage-small-energy.json) is Formalized. One threshold and bound work for every stage of the same ordinary-stage member, including the base stage and both closed-strip edges, with the original full chords and strip density. Strict implementation/audit builds and independent mathematical review passed.

The [proper-stage fixed-index energy comparison](evidence/proper-stage-fixed-index-energy.json) is Formalized: for every ordinary-stage member P, every original StageWeight δ and every nonempty stage, two strips with the same full ordered ends and equal indices of their retained selectedSection chart derivatives have equal physical energies. The proof keeps P, δ, frames, planes and operators unchanged. Five strict builds, the exhaustive four-owner/export/Std3 audit and independent mathematical review passed. The unused full-end-jets arrow is removed without moving any node; the later fixed-index energy-bound action has its separate accepted proof.

## Original native marked graph-disc charts

The [marked-chart contribution](evidence/graph-disc-marked.md) closes exactly four actions: original native marked quotient charts, actual marked sliced operators, intrinsic marked indices, and marked surjectivity. All 57 additive Lean sources passed strict local checks at their exact final source, import, configuration and five-output hashes. The exhaustive audit covers 1425 declarations, including 825 private declarations and 262 required exported heads, in 56 implementation origins. Recursive axioms are exactly propext, Classical.choice and Quot.sound. Independent mathematical, same-witness, paper and scope reviews passed. Imported dependencies retain their recorded verification boundary; no fresh whole-project rebuild is claimed. See evidence/graph-disc-marked.json. All 557 actions, 1184 arrows, frozen positions, panels and header policy are preserved. Intrinsic evaluation, the full endpoint assembly and Hamiltonian-image endpoints remain Open.

The [retained proper-stage relative-index comparison](evidence/selected-stage-relative-index.json) is Formalized. For every ordinary-stage member P, every original StageWeight δ and every nonempty stage, the index difference of the actual retained selectedSection chart derivatives equals the native determinant Maslov of the original signed class u−v for any same-ended reference strip. The proof uses each retained derivative's own HasFDerivAt equality and one original lower/upper disc-class decomposition. Both strict implementation/audit builds, the exhaustive 8-declaration/two-public-head Std3 audit and independent mathematical review passed. Base-stage regularity, absolute/recovered index two, bubble-face exclusion and gluing remain separate.

The [required selected-stage fixed-index energy bound](evidence/selected-stage-energy-bound.json) is Formalized. For every P, every original StageWeight δ and every integer k, one nonnegative B works before every nonempty stage, full ordered chord pair and strip whose actual retained selectedSection chart derivative has index k. Strict implementation/audit checks, the exhaustive 6-declaration/two-public-head Std3 audit and independent mathematical review passed. Base counts use their separate product-model route; native base-index/continuation gaps and downstream all-stage base-case bookkeeping remain Open. No compactness or strip-finiteness action is promoted.

## Original graph-disc intrinsic evaluation

The [intrinsic-evaluation contribution](evidence/graph-disc-evaluation.md) formalizes the literal local intrinsic marked-evaluation derivative onto on the actual sliced CR kernels for every original vertex and mixed-stage Maslov-two fibre point. The selected original full class, quotient representative, nonlinear section, slice and derivative are retained together. All 31 additive Lean sources passed strict local checks at their exact final source, configuration, direct-import and five-output hashes. The exhaustive audit covers 626 declarations, including 370 private declarations and 66 explicitly required public heads, in 30 implementation origins. Recursive axioms are exactly propext, Classical.choice and Quot.sound. Independent mathematical, original-object, same-witness, manuscript and exact-scope review passed. See evidence/graph-disc-evaluation.json. Complete whole-graph physical endpoint assembly and Hamiltonian-image endpoints remain Open; the R45 manuscript and frozen graph geometry are unchanged.

The [full-region selected-stage zero recovery](evidence/selected-stage-zero-recovery.json) is Formalized. For every supplied P and original StageWeight δ, every zero in the full coordinate region of the same selectedSection has its literal smooth physical map, the original Hamiltonian equation, both original branes and full chord paths. Five strict builds, the exhaustive four-owner/196-declaration/13-public-API Std3 audit and independent mathematical review passed. Finite original energy and native quotient coverage remain Open. Two unused trine-criterion actions are preserved outside the active graph; every surviving node position and edge geometry is unchanged. The current blueprint has 556 actions and 1185 arrows: 428 Formalized, 124 Open and 4 Conditional.

The [retained proper-stage zero energy finiteness](evidence/selected-stage-zero-energy.json) is Formalized. For every supplied P and original StageWeight δ, every full-region zero of the SAME selectedSection has integrable original stripDensity on openStrip. The proof reference-subtracts the genuine finite ambient readout at the original native centre, retains the original positive weight and whole coordinate region, and uses the actual physical metric and equation. All four strict builds, exhaustive three-owner/63-declaration/eight-public-API Std3 audit and independent mathematical review passed. Native quotient coverage remains Open. The current blueprint has 556 actions and 1186 arrows: 430 Formalized, 122 Open and 4 Conditional; no dependencies, titles, panels, header or frozen positions changed.

The [same restored-offset physical correction](evidence/restored-trine-smooth-recovery.json) is Formalized. Every original correction packet has its literal tube map smooth on the full closed strip, with the original datum, positive weight, inverse family, moving planes, packet and generally nonzero offset unchanged. Five strict builds, the exhaustive four-owner/61-declaration/ten-public-API Std3 audit and independent mathematical review passed. Finite energy, native Strip construction, uniqueness, quotient coverage, physical jets and collars remain separate. The current blueprint has 556 actions and 1188 arrows: 443 Formalized, 109 Open and 4 Conditional; these two status updates preserve all prior node and edge positions. Concurrent proof contributions retain their reviewed prerequisite edges.

The [same-section continuous native inverse](evidence/selected-stage-actual-weighted-inverse.json) is Formalized. For every original P, StageWeight δ, nonempty stage, full end-chord pair and native centre, nearby actual native strips lift continuously into zeros of exactly the retained selectedSection. The original Hamiltonian, frame, tube, moving planes, full region and literal physical maps remain fixed. Five strict builds, an exhaustive four-owner/107-declaration/eight-public-theorem Std3 audit and independent mathematical review passed. Base-stage regularity, completed translation and quotient slice coverage remain separate. The current blueprint has 556 actions and 1188 arrows: 443 Formalized, 109 Open and 4 Conditional; these two status updates preserve all prior node and edge positions. Concurrent proof contributions retain their reviewed prerequisite edges.

The [same restored-offset physical energy](evidence/restored-trine-energy.json) is Formalized. Every original retained correction has integrable original stripDensity at its original positive weight and full original radius, without a supplied energy/native-strip, smaller-radius or later-neck premise. Four strict bindings, exhaustive three-owner/75-declaration/five-public-theorem Std3 audit and independent mathematical review passed. Native quotient construction and coherent collars remain separate. The current blueprint has 556 actions and 1188 arrows: 444 Formalized, 108 Open and 4 Conditional; this status update preserves all node positions, dependency arrows, header and proof-area controls.

The [same-section actual shift lift](evidence/selected-stage-actual-shift-lift.json) is Formalized. For every original P, StageWeight δ, nonempty stage and native centre, one named weighted curve through zero represents all sufficiently small original physical shifts in exactly the retained selectedSection. Its radius and full original chord-path readouts use that same curve. Two strict bindings, an exhaustive one-owner/37-declaration/nine-public-API Std3 audit and independent mathematical review passed. Derivative, represented tangent and quotient slice actions remain separate. The current blueprint has 556 actions and 1188 arrows: 445 Formalized, 107 Open and 4 Conditional; no dependencies, titles, panels, header or frozen positions changed.

The [three original retained-stage zero properties](evidence/restored-stage-recovery.json) have checked universal supplied-zero proofs: closed-strip smoothness, the pointwise original physical equation, and original stripDensity finite energy. Their selected-correction applications remain Conditional on the original zero construction. They retain exactly the same W, B, positive weight, full original radius, ordered ends and literal map. strip-gluing--stage-completed-correction remains Open: no zero or coherent correction family is constructed. The energy proof uses the physical equation, recorded by one reviewed prerequisite arrow. Five strict checks, the exhaustive 71-declaration/four-owner/eight-public-theorem Std3 audit and independent exact-source review passed. The blueprint has 556 actions and 1189 arrows: 445 Formalized, 104 Open and 7 Conditional. At the metadata-only step, the reviewed equation-node 12px upward move and incident rerouting remain pending; root applies that local repair before the final build. All other node positions, nonincident routes, titles, groups, panels and header are preserved.

The [same-section selected shift derivative](evidence/selected-stage-actual-shift-derivative.json) is Formalized. For every original P, StageWeight δ, nonempty stage and actual native centre, the SAME named selectedShiftLift has Banach derivative at zero equal to the SAME selectedOrbit in the unchanged selectedSection. The actual mixed-stage finite inverse, full original parametrized chord-end jets and complete raw weighted jets supply the proof directly; the selected radius is unchanged. Four strict bindings, an exhaustive three-owner/94-declaration/three-public-theorem Std3 audit and independent mathematical review passed. The full smooth local action, base-stage extension and quotient slice remain separate. The current blueprint has 556 actions and 1189 arrows: 446 Formalized, 103 Open and 7 Conditional; no dependencies, assumptions, statements, titles, panels, header or frozen positions changed.

The [same-section represented quotient](evidence/selected-stage-represented-quotient.json) is Formalized. Its original native translation quotient neighbourhood is homeomorphic to the actual-represented phase-zero carrier of the SAME retained section, at the original weight and full chords. The physical phase is constructed from the exact selectedOrbit; its slope uses the same named shift lift derivative. Four strict checks, the exhaustive three-owner/98-declaration/four-public-API Std3 audit and independent review passed. The blueprint has 556 actions and 1190 arrows: 447 Formalized, 102 Open and 7 Conditional. One genuine derivative prerequisite is added, with only the quotient node and its incident routes adjusted locally to preserve top-to-bottom order. All other positions, panels, titles and header are unchanged.

The [original graph-disc endpoint contribution](evidence/graph-disc-endpoints.md) proves the complete unchanged `DiscEndpointAcceptance` for every original full native vertex and mixed-stage Maslov-two evaluation fibre, with prescribed Hamiltonian-image endpoints on the same supplied ordinary-stage member `P.data s`, at finite `q > 2`. All 35 additive Lean sources passed strict local checks with warnings as errors; the exhaustive audit covers 478 declarations, including 304 private declarations and 93 required public heads, in 33 implementation origins, using only `propext`, `Classical.choice` and `Quot.sound`. The [exact verification evidence](evidence/graph-disc-endpoints.json) distinguishes direct inherited replays from exact-byte producer reuse. This closes the two graph-regrouping and prescribed-transport construction actions and their `round-minimal-disc-charts` parent, with the original statements, hypotheses and prerequisites unchanged. The transported-source `imageMaslov` convention remains explicit. Global gluing, collar coverage/coherence, compactification, smoothing/index attachment and finite-count/boundary-identity constructions retain separate obligations; this contribution does not establish an unconditional Jain theorem.

The [same-section smooth local translation](evidence/selected-stage-smooth-translation.json) is Formalized. For every retained regular original nonempty-stage Cᵤ, finite compact averaged observations, finite-dimensional IFT and jointly C∞ shifted moments construct a smooth partial local action in its regional completed-zero charts. Full-regional recovery and finite energy identify it with the original physical shifts; the open partial domain has identity, valid inverse and composition laws. It retains original P/δ/Cᵤ, full chords and branes, and locally agrees with the SAME named fᵤ with SAME orbitᵤ derivative; stationary and zero-kernel cases are included. Fourteen strict bindings, exhaustive thirteen-owner/288-declaration/83-private/25-public-API recursive Std3 audit and independent full-contract mathematical review passed. Ambient Sobolev translation smoothness, base-stage extension and native quotient coverage remain separate. The current blueprint has 556 actions and 1191 arrows: 453 Formalized, 96 Open and 7 Conditional; no dependencies, assumptions, statements, titles, panels, header or frozen positions changed.

The [full native base-stage regularity](evidence/native-base-stage-regularity.json) is Formalized. One INITIAL complete original local selection retains every packet field and the SAME F/aL/δ for all ordinary members. A reference native product cap precedes that choice; the same retained weight lies below all actual realized base end gaps. Actual product chord nondegeneracy and exact-centre realized native charts with onto derivative hold for every original base strip, including stationary and empty-product cases. No arbitrary previously selected weight is upgraded. Twenty-two strict current bindings, the exhaustive21-origin/601-declaration/421-private/84-public-head Std3 audit with62 theorem/22 definition source-declared kinds and independent exact-source full-contract review passed. At that contribution's checkpoint the blueprint had 558 actions and 1199 arrows: 456 Formalized, 94 Open and 8 Conditional; no dependencies, assumptions, statements, titles, panels, header or frozen positions changed.

The [retained-family diagonal transfer](evidence/retained-diagonal-transfer.json) is Formalized. The joint Fredholm window retains every certified product frame at the same actual family and is combined with the original planar cap and end correspondence. One positive cap precedes p, b and the weight; end regularity at that weight gives realized-chart regularity for every required diagonal strip, including the incoming empty-stage case. Exact-source strict checks, the exhaustive actual-origin/public-kind/Std3 audit and independent full-contract review passed. The current blueprint has 608 actions and 1404 arrows: 489 Formalized, 114 Open and 5 Conditional; statements, assumptions, selected witnesses, input arrows, frozen positions, panels and header are unchanged.

The [actual local-S restored equation](evidence/trine-restored-equation.json) is Formalized after the archived uniform-radius necessity review. One positive source radius and one later threshold are fixed before every member of the complete original finite carrier and every base neck. The same gauges, original positive weight and generally nonzero offset are retained; the equation is continuous in the neck at each fixed state of that fixed closed ball. Coherent corrections and collars remain separate actions. Current graph: 608 actions and 1404 arrows: 500 Formalized, 104 Open and 4 Conditional.

The [recovered PR27 proof package](evidence/draft-pr27-recovered.json) formalizes the original five coherent recovery/convergence actions and discharges exactly the two already accepted PR26 application premises. Original statements, hypotheses, selected witnesses and dependency arrows are preserved. Current graph: 609 actions and 1416 arrows: 538 Formalized, 67 Open and 4 Conditional.

The [recovered PR29 proof package](evidence/draft-pr29-recovered.json) formalizes the original three coherent class, exact-energy and full-index actions with the original retained cap. Original statements, hypotheses, selected witnesses and dependency arrows are preserved. Current graph: 609 actions and 1416 arrows: 541 Formalized, 64 Open and 4 Conditional.

The [retained native continuation regular selector](evidence/draft-pr57-recovered.json) formalizes one common regular auxiliary parameter for the same required paper continuation families and every full native solution. Original endpoints, tracks, positive weight, chart/state derivative and selected witnesses remain fixed; no energy or index cutoff is imposed. Relative homotopy regularity, geometric energy/index attachment, compactification, gluing and count identities retain their separate obligations. Current graph: 609 actions and 1416 arrows: 542 Formalized, 63 Open and 4 Conditional.

## Local-S broken-strip slice closeness

The original local-S weighted tube accepts every sufficiently late strip in an actual broken-pair sequence after adjustment of translation and neck. The original two phases vanish and only the physical values are required small. [Strict verification](evidence/native-trine-retained-slice-closeness.json).

## Ordinary broken-strip slice closeness

For the original selected packet, every sufficiently late strip of an ordinary breaking sequence is read into the exact retained weighted source and two-phase slice. The empty stage uses the original accepted packet already retained by the common-collar construction; nonempty stages only need StageWeight. [Strict verification](evidence/native-ordinary-retained-slice-closeness.json).

## Native coverage near a breaking face

For the original selected ordinary and local-S families, every sufficiently late strip in a sequence converging to a broken face belongs to that face’s original gluing collar, at arbitrarily large necks. [Strict verification](evidence/native-breaking-face-coverage.json).

## The parameter at a native breaking face

For the original ordinary and local-S collars, a sequence of collar parameters with full native convergence to its broken face tends to zero. Quantitative coverage and injectivity of the same collar suffice. [Strict verification](evidence/native-breaking-face-parameter-limit.json).

## Native convergence to the original bubble-free strip chain

The exact native full building of the given strip chain is the limit of the original bubble-free breaking sequence. The proof uses the supplied translations and actual filled levels, with the original energies and integral classes. [Strict verification](evidence/native-strip-chain-convergence.json).

## Smooth limits on exact continuation end windows

The original shifted continuation sequence has one subsequence converging smoothly up to both branes, outside the given finite concentration set. The compact and moving cylindrical endpoints retain their own equations and labels. [Strict verification](evidence/native-continuation-end-window-passage.json).

## Continuation small-energy derivative estimate

For each retained compact or moving cylindrical comparison member, one positive threshold and one constant give the original closed-strip derivative bound (central windows and both exact ends). [Strict verification](evidence/native-continuation-small-energy.json).

## Central continuation limits

For the original fixed compact members and both moving cylindrical directions, small-energy windows off the given concentration points give locally uniform subsequences. Every such limit satisfies the original equation and tracks and converges in all within-chart jets of the real closed strip. [Strict verification](evidence/native-continuation-central-limits.json).

## Ordered continuation levels

For the required retained fixed problems, one subsequence has its original central limit and ordered escaping limits with the exact endpoint equations. Their original energies share the original total bound, every noncentral level pays a fixed positive cost, and escaping compact windows outside the family have vanishing energy. [Strict verification](evidence/native-ordered-continuation-levels.json).

## Removable continuation punctures

The actual retained limit maps extend over their finite interior and boundary punctures. Both native boundary tracks, the original equation, and the limiting map’s physical energy are preserved. The selected family is not re-extracted. [Strict verification](evidence/native-continuation-removable-punctures.json).

## Unique limits in the original continuation fibre

The [accepted continuation limit-uniqueness proof](../docs/validation/continuation-limit-uniqueness-268b/hosted-48425471339-recovered-readable-v1/mechanical-acceptance.json) identifies limits of the same original native continuation sequence, retaining the supplied family member, full chords and literal central component. Only the original nonstationary autonomous factor is quotiented by translation. The proof covers same-end, opposite-end and interior/broken comparisons; the central component may have zero energy. The universal actual-family theorem applies directly to the nine stored paper families; no separately compiled nine-constructor eliminator is claimed. This one action is **Conditional** on its two unchanged original convergence producers. Existence, extraction, index preservation and compactification retain their separate obligations. The original statement, assumptions, arrows and frozen geometry are preserved.

## Continuation physical phase 0b33: accepted conditional deduction

**Conditional.** `paperPhaseContract` and `nonempty_paperPhaseContract` in `JainFirst/Unconditional/ContinuationPhysicalPhase/PaperPhaseContract.lean` prove the complete unchanged phase-slice conclusion for every supplied original `RetainedPaperFrames` value satisfying its `PaperPhasePredecessor` certificate. The construction covers all nine original paper problems, every stored member and both breaking signs. It constructs one fixed normalized smooth compact physical covector and continuous phase, nonzero and surjective functionals on the literal original weighted sources, whole-region signed pullback, closed codimension-one kernels and dual-norm continuity through the same original equation gauges. The retained problem, preglue, weight, full ends, trace planes and full tube radius are preserved; only thresholds increase.

The primary deduction is bound to source `22ae26adfe77c13985f3ca9af270aec517201d19`. The separately compiled integration at `e781f88e356706c1aa09a6e30b2601e0ef811de2` contains `paperRetainedIsContinuous_phasePredecessor`, which transfers the original full-fibre readout law and projects the same native/C1 gauge witness to C0, and `equationRetainedPaperPhaseContract`, which applies the deduction to the literal `continuousRetainedPaperFrames` certified by predecessor `ce64be11f681e2d7f4a14d503af8c8fc723df174`. That adapter and selected-family application are integration-only; they are not included in the primary-only main payload, and no equality with an earlier arbitrary retained selector is asserted.

Exact producer run `48425272066`, attempt `1`, job `148737072694`, and its accepted original-artifact, fresh-receipt, source/output/input and complete audit reviews provide the executable evidence. The integration audit covers 34 owners, 265 required public heads, 57 expanded definition bodies and exhaustive actual-origin recursive standard-three-axiom checking. The equation-continuity prerequisite remains Open. This records the complete checked deduction from that prerequisite, without claiming its construction or an unconditional selected-family application on main.

Accepted complete evidence: blueprint/evidence/continuation-physical-phase-20261209-0b33/acceptance/primary-publication-archive-preservation-d053b6bc-20261210.json.

OriginalPacketCylindricalWeight remains a separate premise of paperNearbyCoordinates_of_retained; it is neither a phase premise nor discharged here. The accepted integration covers the exact primary implementation subset; no separate fresh primary Audit receipt is asserted.

Immutable integration-only references: https://github.com/gexahedron/unit-vector-flows-lean/blob/e781f88e356706c1aa09a6e30b2601e0ef811de2/JainFirst/Unconditional/ContinuationPhysicalPhase/EquationPredecessor.lean ; https://github.com/gexahedron/unit-vector-flows-lean/blob/ce64be11f681e2d7f4a14d503af8c8fc723df174/JainFirst/Unconditional/ContinuationEquationContinuity/Retained.lean


<!-- BEGIN continuation-local-fullness-4f58 -->
## Accepted native local-fullness theorem

The [accepted continuation local-fullness theorem](../docs/validation/continuation-local-fullness-4f58/verification-82ac107a.json) proves the original native conclusion under its injectivity, continuity and same-derivative index-one witnesses. Its exact Conditional action, guards, sources and accepted evidence are preserved in the [cofinal-route before-history](atomic/history/proper-ray-native-simplification-20261210-before.json). This chosen route archives the stronger physical-parameter action. The correction, actual index attachment, native continuity and coverage constructions retain their separate obligations; the accepted theorem and all nine original continuation cases remain available as source formalizations.
<!-- END continuation-local-fullness-4f58 -->


<!-- BEGIN continuation-energy-convergence-5b52 -->
## Energy convergence for the original continuation recoveries

The [accepted energy-convergence proof](evidence/continuation-energy-convergence-5b52/accepted-d1fe/acceptance.json) proves convergence of the energies of the original corrected continuation maps to the sum of the two broken-level energies. It remains conditional on the original coherent correction family and the physical Floer equation for those same maps. The supplied family, original positive weight, common threshold, literal correction states, phase, full endpoint paths and boundary tracks are retained for all nine paper constructors, both signs and the entire real-neck tail.

The original weighted correction bound gives unweighted L2 control of the longitudinal velocity error. Literal preglue convergence, compact coefficient continuity and quadratic integral comparison then give the energy limit. Smooth recovery and finite energy are constructed internally for the same maps. Neither the corrected-energy limit nor continuity of the state selector is assumed. The [independent original-contract review](evidence/continuation-energy-convergence-5b52/accepted-d1fe/independent-review.md) binds all 91 checked public types and 18 complete definition bodies to the successful hosted proof.

Only `continuation-maps--breaking-energy-convergence` moves from Open to Conditional. Its five direct prerequisite arrows are replaced by the two original geometric suppliers; no action is added or removed. The old predecessors retain their other consumers. Construction of the coherent corrections and proof of their same-map physical equation remain separate Open obligations, and the full Jain theorem remains Open.
<!-- END continuation-energy-convergence-5b52 -->

## Original homotopy small-energy estimate (2026-12-10, f15f)

The action continuation-homotopies--parameter-small-energy is proved by ContinuationHomotopySmallEnergy.retained_homotopy_small_energy. Its original statement, assumptions and three prerequisites are preserved. The fresh hosted build of source 0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6 passed all 22 owned roots; the complete compiled audit and independent reviews cover 21 implementation origins, 135 required public heads and 433 declarations (234 private), using only the standard three recursive axioms. This update changes exactly one Open action to Proved, adds no action or arrow, and preserves the current frozen geometry and every peer action. See [accepted evidence](../docs/validation/continuation-homotopy-small-energy-f15f/accepted-s2/acceptance.json) and [metadata review](../docs/validation/continuation-homotopy-small-energy-f15f/accepted-s2/metadata-review.json). The compiled estimate uses product-domain max-norm balls; the Euclidean-disc consequence with a doubled constant, the same target norm and derivative operator norm is documented in the contract review. Another target or derivative norm adds its fixed norm-equivalence factor. This conversion is not a separate compiled theorem.
