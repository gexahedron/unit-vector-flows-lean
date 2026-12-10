# Downstream same-witness scan for the identity-face contribution

**Source-only review. No compiler, audit or theorem acceptance is claimed. No proof/helper ref or active blueprint record was modified.**

Proof pin: [926aef7c6c9e6d21f839f3ea452992e6cf49e163](https://github.com/gexahedron/unit-vector-flows-lean/commit/926aef7c6c9e6d21f839f3ea452992e6cf49e163). Main baseline: [6065574c66934524c0000a56478c4b00d0681364](https://github.com/gexahedron/unit-vector-flows-lean/commit/6065574c66934524c0000a56478c4b00d0681364).

## Finding

No already-formalized downstream action fixes a different section witness from either generic moving relative-section producer. No existing consumer needs a chart-comparison adapter to use our explicit selected packet.

The generic existence API remains available for arbitrary members. Our identity argument concerns the actual named packet `retainedMovingSection_at_regularMember`; it does not assert regularity of every arbitrary witness extracted from the generic existential theorem.

## Search scope and exact symbol uses

The scan began with `rg`, then reconciled the results against **all 10,758 tracked JainFirst Lean files at the proof pin**, with no missing tracked sources. The exact Git delta to main has 36 added, 14 absent and two differing Lean paths. The fourteen absent files are our thirteen new implementation modules plus Audit; the two differing files are our edited attachments versus their unchanged accepted main versions. Reading all 36 new files and substituting the exact delta in the import graph gives **10,780 main Lean files**.

| Symbol | Uses at the proof pin |
| --- | --- |
| `exists_retainedMovingRelative_nativeContinuationSection` | Its declaration and the two audit inventories only. No downstream theorem invokes or chooses its witness. |
| `RetainedMovingNativeSectionAt` | Its existential definition; generic existence conclusion; our named packet's native conclusion; audit inventories/definition expansion lists. |
| `exists_movingRelative_nativeContinuationSection` | Its declaration; `genericChosen`; audit inventories. On main, its application is the retained generic wrapper. |
| `movingRelative_nativeContinuationSection_at_reference` | Its declaration; the generic wrapper; our prescribed-reference zero-neck construction; our audit. |

The companion JSON records every exact symbol occurrence, source line and key Git/SHA256 source binding.

## Reverse import check

The source import graph rules out a hidden alias consumer importing these interfaces indirectly:

| Module | All import consumers on main 606 | All import consumers at proof 926 |
| --- | --- | --- |
| `MovingAttachment` | `MovingSelectedAttachment`, `MovingConstructedAudit` | Those two, plus our `SelectedIdentityAdoption` and `Audit` |
| `MovingSelectedAttachment` | `MovingConstructedAudit` only | That audit and our `Audit` only |

These are the complete direct and transitive consumer sets, using the full module names recorded in JSON. In particular, no later Fredholm, compactification, gluing or count theorem imports the retained-section interface at either pinned tree.

## Choice check and actual packet identity

The only explicit relative-section choice is [`select_retainedStageSection`](https://github.com/gexahedron/unit-vector-flows-lean/blob/926aef7c6c9e6d21f839f3ea452992e6cf49e163/JainFirst/Unconditional/RelativeIdentityRegularity/SelectedIdentityAdoption.lean#L409): `Classical.choose` is at line411 and the exact corresponding `choose_spec` at line424. Other choices in the relative lane select density directions or boundary preimages, not section witnesses.

The thirty-six newly added main files contain no occurrence of the four target interfaces and no choice from either generic relative-section producer. [The four phase-reference choices](https://github.com/gexahedron/unit-vector-flows-lean/blob/6065574c66934524c0000a56478c4b00d0681364/JainFirst/Unconditional/ContinuationPhysicalPhase/PaperReferences.lean#L126) choose compact/moving phase references on the already supplied breaking frames. The finite source-probe choice in `SourceProbes.lean` likewise does not choose a joint section.

Our [named packet and its two consumers](https://github.com/gexahedron/unit-vector-flows-lean/blob/926aef7c6c9e6d21f839f3ea452992e6cf49e163/JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean#L200) remain literal:

- `retainedMovingSection_at_regularMember` defines one P.
- `retainedMovingSection_at_regularMember_native` witnesses the unchanged nine-property predicate with P.reference, P.sectionMap, P.stateDerivative, P.parameterDerivative and P.properties.
- `retainedMovingSection_at_regularMember_identity_regular` proves onto-ness of the actual state derivative of that same P.sectionMap.

The native output and identity conclusion therefore do not depend on separate existential choices.

## Preserved predecessor boundary

`continuation-analysis--parameter-sections` remains Open for its original full native-zero/relative-boundary-chart application. That work can consume the explicit P and its existing native property packet. This scan neither completes that predecessor nor introduces another compatibility, global-atlas or parameter-Fredholm premise. It also does not prove comparison with an arbitrary future independent section choice.

All findings above concern source contracts and source import relationships at the two pinned trees. The actual proof candidate still requires the already specified strict compilation, exhaustive audit and independent evidence/contract acceptance.
