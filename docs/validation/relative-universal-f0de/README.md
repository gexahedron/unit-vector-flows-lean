# Original relative continuation universal surjectivity

Claim [#209](https://github.com/gexahedron/unit-vector-flows-lean/issues/209) owns `continuation-analysis--parameter-universal-onto`. The implementation and evidence are in [PR #212](https://github.com/gexahedron/unit-vector-flows-lean/pull/212).

## Verification status

All seven implementation modules and the complete Audit are compiled and independently accepted at `7afb324518f43bec6f66dd2b96c7b1e8c15a630d`, tree `32b941a28c6930553464ddf3f7bed33ea9306c1d`. [Run 48569955019, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48569955019) passed all 45 fresh module invocations, including the retained-coefficient construction and Audit.

The accepted result is conditional on the native section/atlas and the geometric Fredholm property of that same section. It preserves the original action statement and assumptions. The immutable source, original compiler evidence and independent mathematical review are under [checkpoint-20261210/evidence/hosted-7afb3245-48569955019/final-outcome/](checkpoint-20261210/evidence/hosted-7afb3245-48569955019/final-outcome/). Failed trial diagnostics remain preserved separately.

## Mathematical result

Fix the original graph, stage, complete input and output chords, opposite comparison members, original relative family, retained weight and an actual native cylindrical round-trip solution. Let `S` be its retained tube and let the smooth finite coefficient functions be the ones realizing that same family in that tube. Write their literal moving section as

\[
\Psi : X\times\bigl(\mathbb R\times(\Lambda\times\Lambda)\bigr)\longrightarrow Y,
\]

where `X` is the original weighted state space, `Y` is the original weighted equation space and the real coordinate is the neck length. At `p₀ = (T,c)` with `T > 0`, the terminal theorem proves

\[
D_{(x,t)}\bigl[\Psi(x,(t,c))\bigr]_{(0,T)}\text{ Fredholm}
\quad\Longrightarrow\quad
D\Psi_{(0,p_0)}\text{ surjective}.
\]

The hypothesis is Fredholmness of the actual derivative of this same section, with both relative Hilbert coordinates fixed. It is not a Fredholm hypothesis about a separately constructed operator. The conclusion retains all state, real-neck and relative directions.

The public terminal declaration is `JainFirst.Pairwise.NativeRelativeContinuationUniversal.retained_moving_section_surjective_of_geometricFredholm` in `GeometricFredholm.lean`. It is generic over the supplied tube, background, domain and coefficient witnesses. A neighboring producer may therefore apply it directly to its own retained tuple, provided it supplies the stated native readbacks and exact same-section Fredholm premise. No equality between independent existential choices is used.

## Proof structure

| Module | Deduction |
|---|---|
| `ParameterDerivative` | Identifies the relative-parameter column of the actual section derivative with the original effective translated Hamiltonian directions. |
| `TranslatedDirections` | Transfers the existing uniform approximation into closure of the parameter range in the retained weighted equation space. The compact union of the translated supports is used; separated windows are not assumed. |
| `Surjectivity` | Applies the existing Fredholm-cokernel and unique-continuation argument to the actual state operator and parameter directions. The real-neck column remains available in the full derivative. |
| `Section` | Obtains these operator readbacks from the literal `spatialRelativeSection` formed from the supplied tube and coefficients. |
| `Actual` | Supplies the needed free-region visit from the original cylindrical geometry, retaining the selected comparison members and complete chords. |
| `GeometricFredholm` | Derives Fredholmness of the state restriction from the stated state-and-neck Fredholm premise by removing one finite-dimensional parameter direction. |
| `RetainedCoefficients` | Constructs one reference and its associated coefficient tuple, defines the section literally from them, and returns smoothness, center vanishing, native realization on the retained core and moving neck neighborhood, and the conditional onto implication. |

The finite-dimensional restriction concerns the real neck coordinate only. No finite-dimensionality of the relative Hilbert parameter space is assumed.

## Original witnesses and scope

The retained-coefficient construction invokes the selected reference producer once and constructs `G/F` for that same reference. Its packet has no hidden Fredholm field. Fredholmness appears only in the final implication for the literal packet section.

For the original proper-stage application, the incoming and outgoing spectral-rate certificates are projections of the already retained `OriginalPacketCylindricalWeight`. The incoming projection uses `edge ∉ s`. The weight is not selected again. The generic stage quantification covers the empty stage as well as the other proper stages.

Surjectivity here concerns positive finite necks in the original cylindrical family. It does not assert relative-direction surjectivity at the zero-neck identity face or at a broken limit, and it does not supply the distinct compact fixed-boundary total-onto theorem required by broader downstream applications.

## Remaining attachments and blueprint application

The conditional application retains two existing obligations:

1. `continuation-analysis--parameter-sections`: the native section and atlas for this identical retained tuple, state completion, domain and weight.
2. `continuation-analysis--parameter-fredholm`: Fredholmness of this identical section's derivative in the state and real-neck variables, with the relative pair fixed.

The reviewed blueprint proposal adds the existing Fredholm action as an explicit prerequisite; it creates no new mathematical node and preserves the original target statement and assumptions. It must not identify separately selected native-section and Fredholm witnesses.

Peer simplification has removed the former parameter-regularity parent. That parent stays pruned. Current direct consumers concern ordered levels, bubble extraction, end-breaking pregluing, and the index-zero and index-one level-control arguments. Their broader compact or ordinary scope is not closed by the cylindrical theorem alone.

The Open-to-Conditional update records a checked deduction from these two attachments. It leaves the combined number of Open and Conditional actions unchanged.

## Evidence and integration

The accepted seven-module build used the exact source commit above. Its 45 successful fresh invocations produced 270 output files. The complete Audit inventories 286 declarations from seven origins, including 195 private declarations and all generated declarations. It serializes 24 complete required public types, the packet constructor type and the literal section-definition body. Every payload passes literal expression roundtrip and ownership checks. Recursive axioms are exactly `propext`, `Classical.choice` and `Quot.sound`.

The independent referee authenticated the original provider ZIP and inner TAR, read the full compiler receipts and Audit, and checked the complete expression graphs against the original mathematical contract. All twenty earlier public-type payloads and all 188 earlier AXIOMS records agree with the independently accepted six-module output, except for the expression representation schema label. The new packet constructor has the original 29 parameters and seven retained fields; it has no hidden Fredholm hypothesis. The new existential uses one packet, its original weight and its literal section.

The original provider [artifact 16416893901](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48569955019/artifacts/16416893901) is 36,066,730 bytes with SHA-256 `b7212be7739baab788609dd80522a00695ccb1714937a187779b2c53818cacea`. Its exact inner TAR has SHA-256 `9e790d26c150340e4409ae2b63b223e2ce2b3a3e4045e1ad35f735da076a8b3e`. The [original ZIP](original-artifacts/run-48569955019-attempt-1-artifact-16416893901.zip) is retained unchanged. The [independent acceptance report](checkpoint-20261210/evidence/hosted-7afb3245-48569955019/final-outcome/author-independent-seven-acceptance.md) has SHA-256 `5e1b07eed59e955d849ac155ed5a20ae19610bf5dc8675cdba88f0808151fb61`.

Inherited compiled modules were reused through the original receipts, source hashes, locked package revisions and current producer qualification. All 2,437 inherited source files were rehashed against the exact source tree. The archive does not contain the borrowed compiler/library binaries, so the derivative reviews do not claim another local physical rehash of those bytes. No local Lean build was performed.

The final source repair changes only elaboration of the existing theorem application: the existing core implication is elaborated before applying `hGeo`. Statements, packet fields, compiler limits and Audit are unchanged. The prior failed invocation and its complete diagnostic are preserved.

Integration preserves current main's pruned parameter-regularity parent, eleven removed Open actions, composed downstream edges, manuscript updates and peer proof additions. The ordinary blueprint builder and all publication validation rules are unchanged. The publisher's sole source repair changes its receipt filename from `build.log` to `build.txt` to comply with the existing ignore rule. The target-only publication adds the existing Fredholm prerequisite, eight audited source fingerprints and the accepted conditional evidence. It changes one action from Open to Conditional and introduces no new mathematical node. This does not reduce the combined Open-plus-Conditional count.

The exact final publication request, baseline compatibility reviews, source mapping and local geometry capsule bind this evidence to the generated blueprint output. Publication checks preserve every other node, route, panel and viewport, except for the target's eight incident routes and its new Fredholm edge. The original target statement, assumptions and selected witnesses remain unchanged.

The actual blueprint build and twelve-file immutable export succeeded in [run 48583523107](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48583523107), at controller `977dfc7d52da40ca813adfc72fd24c43959bb0d7`. Its original receipt artifact is `16421534026` (44,866 bytes, SHA-256 `88755831c00bd402098ab414689af7165ddf304ecdbd54af3f509afb5d49060b`). The export contains exactly 20,469,568 bytes and creates no tree, commit, ref or status update. Root attaches its reviewed exact bytes in the final integration. The published graph has 722 actions and 1,815 arrows: 614 Formalized, 95 Open and 13 Conditional. The 108 unfinished actions remain 108 under this contribution.
