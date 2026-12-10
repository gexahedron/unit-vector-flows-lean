# Original relative continuation universal surjectivity

Claim [#209](https://github.com/gexahedron/unit-vector-flows-lean/issues/209) owns `continuation-analysis--parameter-universal-onto`. The implementation and evidence are in [PR #212](https://github.com/gexahedron/unit-vector-flows-lean/pull/212).

## Verification status

The six-module mathematical core is freshly compiled and independently accepted at `576933834715f3dc39a792706dbe82c019bd8ff1`. The seventh module, which constructs a retained coefficient packet and applies that core to its literal section, is undergoing the complete compiler and Audit gate at `5cd73f5326817b89e84338192a478bccaa5c6f7b`, [run 48562845119](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48562845119). It is not accepted yet. The action remains Open and the PR remains a draft.

This document is a current handoff draft. It does not promote a failed or incomplete build to acceptance. Original diagnostics, reviews and source bindings remain in `checkpoint-20261210/`; the historical action is preserved in `original-action.json`.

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
| `RetainedCoefficients` | Constructs one reference and its associated coefficient tuple, defines the section literally from them, and returns smoothness, center vanishing, native realization on the retained core and moving neck neighborhood, and the conditional onto implication. This module remains compiler-pending at the source identified above. |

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

An accepted Open-to-Conditional update would record a checked deduction from these two attachments. It would leave the combined number of Open and Conditional actions unchanged.

## Evidence and integration

The accepted six-module run is [48505660148](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48505660148): all 33 fresh modules, including its Audit, passed. Independent review checked 20 complete public types, every declaration from the six implementation origins, and recursive axioms. Only `propext`, `Classical.choice` and `Quot.sound` occur. The original provider archive is durably preserved at [6047cb7](https://github.com/gexahedron/unit-vector-flows-lean/commit/6047cb748b96f090bb222bfc3b3629deee4bc303).

The unchanged expanded Audit must check seven implementation origins, 24 full public types, the packet constructor type and the literal section-definition body. Its exhaustive private/generated declaration and recursive-axiom accounting remains required. The separate lossless representation reader does not itself grant mathematical acceptance.

The current source trial makes the existing `δ`, `planes` and `Z` arguments explicit at the core theorem application. It keeps all statements, instance bodies, witnesses, compiler limits, common checks and Audit unchanged. The completed previous trial passed 43 fresh modules, failed at the consumer's final Fredholm-hypothesis argument and blocked Audit; its complete diagnostic is preserved.

The source includes main `188fe6093c418124f56034e20da6e59f71b024e6`. Independent review of later main `69d9305aca0788b8f61db395d952da19be64a2b2` found only added proof sources and one added contribution manifest, with every pre-existing source/control and all relevant whole mathematical records preserved. The final integration must retain the peer preglue result and retired native-continuity supporting evidence. Source compatibility, pending geometry and actual generic-CI cancellation are saved at [cbe42d7](https://github.com/gexahedron/unit-vector-flows-lean/commit/cbe42d7b2190a5ea0a612404512ef84dc82e31aa).

Complete seven-origin compiler acceptance, independent review of the actual original artifact and full Audit payload, the normal blueprint build, review of its actual rendered output and preservation of current main remain required before final integration.
