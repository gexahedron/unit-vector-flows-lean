# Isolated equation-continuity / physical-phase integration

Status: **source saved; compilation and audit execution pending**. This tree does not promote the action to formalized or import the adapter into the ordinary phase branch.

## Exact sources

| Role | Commit |
|---|---|
| Complete base tree and first parent: equation-continuity PR134 | `05da16d29d15be9f2c6eaf62e405aadd1fa69b3c` |
| Second parent: complete owned physical-phase directory | `8d97f174ae83909a0a607e1d7e922d0c77c52904` |
| Adapter source provenance | `1fbd72c1c54cf8e2f2048f29ab456cffef53d77d` |

All 36 files in the phase directory at the second parent are reused with their original Git blob identifiers. The additions are `EquationPredecessor.lean`, `EquationIntegrationAudit.lean`, and the three diagnostic files in this directory. All other source files, project configuration, shared gates, and workflows come unchanged from the first parent's tree. The helper adapter commit is provenance rather than an extra parent, so unrelated helper-branch history is not integrated.

## Concrete mathematical attachment

The current native C1 contract retains background continuity and offset continuity before its original local-ball existential. The adapter projects that exact existential through `h.2.2` to the phase construction's C0 interface, preserving its supplied source gauge, positive radius, neighborhood, and native-region clause. It transfers the predecessor's whole-fibre readout laws to the same retained compact or moving frame family. The final definition `equationRetainedPaperPhaseContract` and theorem `nonempty_equationRetainedPaperPhaseContract` then apply the complete phase construction to the upstream `continuousRetainedPaperFrames` in all nine original paper cases.

The output contract includes a fixed normalized smooth physical phase, compact interior support, the original full-radius reference chart, an exact pullback on the whole original nonlinear source region, a nonzero continuous source functional with closed codimension-one kernel, and local dual-norm continuity through any same supplied original gauge carrying its native C0 witness. The adapter assumes no phase conclusion and no separate feature-continuity hypothesis. These are source statements awaiting elaboration against the pinned dependency.

## Exhaustive owned audit

The new audit imports all **34 implementation modules** both publicly and with `import all`. Its complete public inventory has **261 heads**: 188 theorems, 53 definitions, 10 inductive declarations, and 10 constructors. It expands all 53 contract definitions and recursively inspects every declaration owned by those modules, including generated and private declarations. The only permitted recursive axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The checking body beginning at `for contractName in contractDefinitions do` is byte-identical to the phase audit at the second parent. Only the module/head/contract inventory and explanatory header have been extended for the six actual adapter declarations. The original `Audit.lean` and `NativeCoreAudit.lean` remain byte-identical to the pinned phase source.

`inventory.json` records every owned source blob, every required public head, the full owned import graph, and all 23 direct external project imports resolved to blobs on the dependency tree. Its package-import list is backed by the pinned Lake manifest. `contribution.json` supplies the exact 34 roots and the integration audit for a later invocation of the unchanged common gate.

## Build and publication boundary

The Lean toolchain, Lake manifest, and lakefile are byte-identical on both source pins; the toolchain is Lean 4.36.0. All seven workflows in the exact base tree were inspected. Their automatic triggers are pull requests, except that `lean-ci.yml` also accepts pushes to `main`. Publishing a new non-main branch without a pull request therefore does not start a build under these workflow definitions. No workflow or common gate is altered and no dispatch is requested by this checkpoint.

The native-core run on the separate phase branch does not validate this integration tree. Source reviews of the contract and adapter do not constitute a compiler pass. Compiler repairs, full exact-root compilation, exhaustive audit execution, and final pinned review remain necessary before promoting the action or integrating either predecessor or phase work.

## Historical source pins

The earlier adapter at `8fe928fb8d5f3c4af60ca1f82f15c13cd8fb09cf` was reviewed against predecessor `36b150cad95f67da2dd14a0b91942531d300764c`. Those objects remain historical evidence. This integration uses the current exact selector at `05da16d29d15be9f2c6eaf62e405aadd1fa69b3c`; it does not assert equality with the old selected family. The six adapter heads and complete phase output remain the same, while the C1-to-C0 proof projects the stronger predecessor through `h.2.2`.
