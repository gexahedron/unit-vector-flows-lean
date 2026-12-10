# Twenty-nine fewer unfinished obligations on the integrated proof route

The integrated graph now has **770 actions: 616 Proved, 144 Open and 10 Conditional**. Its 2110 dependency arrows retain every remaining prerequisite of the same graph-theoretic target. Relative to the start of this audit, unfinished actions decrease from 183 to 154. The mathematical simplifications account for 28 of those reductions; the accepted moving-track label proof in PR #182 accounts for the additional one.

## Accounting

| Checkpoint | Proved | Open | Conditional | Active actions | Open + Conditional |
| --- | ---: | ---: | ---: | ---: | ---: |
| Start of this audit, 717b2450 | 608 | 169 | 14 | 791 | 183 |
| Reconstructed reduction merged in PR #225 | 615 | 155 | 9 | 779 | 164 |
| Parallel simplification and peer evidence, bb695709 | 615 | 146 | 10 | 771 | 156 |
| This additional collar-parameter reduction | 615 | 145 | 10 | 770 | 155 |
| Integrated peer proof, PR #182 at 7dc2df90 | 616 | 144 | 10 | 770 | 154 |

PR #225 removed fourteen Open obligations and discharged five Conditional obligations. The [parallel simplification](../../../blueprint/evidence/native-proof-simplification-20261210/mathematics.md) subsequently retired eight more Open actions, including the positive-energy nonstationarity consequence reviewed here. That overlap is counted once. This final change adds the remaining collar-parameter retirement and the revised paper.

The mathematical simplifications eliminate or discharge **23 former Open obligations and five former Conditional obligations**, giving 28 fewer unfinished actions. The separately accepted [PR #182](https://github.com/gexahedron/unit-vector-flows-lean/pull/182) proves `capped-weights--continuation-moving-track-labels`; its proof credit is preserved in the integration rather than attributed to this simplification. Thus **24 former Open obligations and five former Conditional obligations** have left the unfinished set, for a total reduction of **29**.

The numerical Open count falls by 25, from 169 to 144. One further action, `continuation-maps--breaking-value-uniqueness`, moved from Open to Conditional in the peer evidence update and remains unfinished; that status transfer receives no completion credit. This integration preserves the accepted peer sources and evidence and introduces no additional Open action or unproved adapter.

The interrupted historical report used 172 Open / 11 Conditional. Three earlier Open-to-Conditional changes were already present in this audit's starting snapshot; they are preserved and are not credited as simplifications. The later Open-to-Conditional change in the table is likewise excluded from both the 28-obligation simplification total and the 29-obligation integrated total.

## Two checked consequences, counted once

**Nonstationarity of disc recoveries — already retired on current main.** The surviving disc-class-addition action supplies the same original recovery with energy 2π at its one common positive scale threshold. The accepted generic `native_tail_nonstationary_of_energy_pos` theorem then gives nonstationarity directly. Its source is unchanged and matches the existing strict compilation and named recursive axiom audit. There is no new cutoff, recovery, datum or weight. The actual scale-injectivity problem remains Open. This is one of the parallel eight retirements, not another retirement by the final patch.

**Convergence of the disc collar parameter — the additional retirement.** The retained native reading, normalization, slice closeness and value-uniqueness supply representations in the same injective collar at arbitrarily small original scales. The accepted generic `tendsto_parameter_zero_of_cofinal_neck` theorem supplies convergence of the recorded parameter to zero. The quantitative same-family clause remains explicit; the original correction, class, local fullness, coverage and forward full-convergence work remains Open. The opposite implication still requires the physical boundary-window and native gauge attachment.

Relative to `bb695709`, the new target prerequisite closure is exactly the previous closure minus `collar-coverage--disc-collar-parameter-limit`. No new ancestor premise appears. Quantitative disc coverage is attached directly to compactification after its old intermediate parameter-limit record is removed, preserving its mathematical role.

## The designated-boundary route is preserved

Current main correctly avoids requiring every arbitrary `FullConverges` building to be a designated counted face. The repository's rerooting theorem gives a distinct convergent building and refutes that stronger acceptance contract. The count instead uses the original class fibre compactified by its designated broken-strip and Maslov-two-disc ends. `FaceCollars.exists_compactification` and `PSS.BoundaryCompactification` have exactly that scope.

This supersedes the preliminary audit's overly strong recommendation to retain `face-list--disc-limits` and use `CompactificationFibreAcceptance`. The final patch does not reintroduce either requirement. The selected-profile, disc, node, energy, class, designated-subsequence and uniqueness obligations remain explicit. The changed `strip-gluing` action stays Open for the genuine class-preserving counted-end correspondence, including multiplicities.

## Manuscript revision

The active TeX and 54-page PDF are rebuilt. The abstract attributes finite rigid-strip counts to the relative area-index relation, compactness and regularity. Before equal disc potentials imply the square is zero, the text uses “Floer cochain space” and “strip-counting operator.” It explains the compact one-dimensional boundary argument and the same-threshold class-to-index/energy deductions, uses “Maslov-two discs” for the point-constraint discussion, and states the relative-homotopy limits for each fixed relative parameter while retaining the original selected comparisons.

All 73 labels, 37 citation commands and 22 theorem statement environments are unchanged. The paper review rechecked all 88 recorded manuscript reading locations, including 20 page-range shifts and 3 updated search phrases. The original fonts are preserved. Three pdfLaTeX passes had no undefined references/citations, missing characters, overfull boxes or font substitution. Twelve pages, including every revised passage and the bibliography, were visually inspected.

## Existing external formalizations

The [external-source review](external-reuse-review.md) checks pinned TauCeti gluing, compactness and boundary regularity results, Atlas one-manifold classification, and DeepMind formal-papers. None supplies an additional counted reduction after its actual target, boundary, right-inverse, native-class and compiler-version requirements are included. No unsupported zero-cost import is claimed.

A possible further retirement of the disc-collar construction was also reviewed. Its current interval-neighbourhood local-fullness statement still needs an exact compiled conversion to an open embedding. That adapter is retained; the candidate is not counted.

## Verification

The unchanged `blueprint/build.py` validates source fingerprints, exact active action contracts, final-proof reachability, DAG, mathematical references and frozen structure/layout, and regenerates the actual active HTML and SVG. Every surviving node position and existing surviving edge route, panel frame and viewport is preserved. Original retired records and all Lean sources remain available.

The simplification changes no Lean source, compiler configuration or validator. The integration preserves PR #182’s already accepted proof sources and evidence unchanged. It reuses existing accepted strict proofs and their source identities; it does not claim a fresh whole-project kernel build or completion of the full Jain theorem.

Exact review and migration records are under `blueprint/evidence/proof-reduction-2653/`, with the generated migration receipt at `blueprint/evidence/v2-obligation-reduction-2653-migration.json`.
