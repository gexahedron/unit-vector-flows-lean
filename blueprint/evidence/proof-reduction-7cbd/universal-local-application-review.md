# Positive-neck universal regularity: direct local adoption

Baseline: 57721fb0fd8483fda57451baae12a994f5db7b20; relevant source and original contracts are unchanged from 844de0b8 and 08cf884.
Decision: PASS as an exact previously accepted conditional deduction with both original Open attachments retained. No new unconditional surjectivity or compiled adapter is claimed.
Recovery: mathematical review reconstructed from retained reviewer context; final reconstructed metadata requires a fresh check.

## Why the original contract permits the local assignment

The still-Open parameter-sections action constructs native local section/zero charts, including relative-boundary charts. It does not specify a single global section function.

The accepted identity application fixes charts centred at zero neck to retainedMovingSection_at_regularMember and proves the derivative conclusion under p0.1 = 0. Nothing in that original conclusion requires selecting its genericChosen branch at positive-neck centres.

The original universal action's own conditionalOn instead fixes its positive-neck section to the literal spatialRelativeSection of one retained reference/coefficient tuple, and requires the native atlas and same-section geometric Fredholm attachments. Adopt this already prescribed tuple directly at each positive-centred chart. At zero-centred charts keep the original identity packet. Restrict a positive-centred neighbourhood to positive necks if necessary.

This assigns local charts; it asserts neither a global section equality nor continuity of the chart-selection function. All overlap, native zero correspondence and relative-boundary realization remain in the existing Open parameter-sections action. Do not select an independent positive-neck genericChosen section and assert equality with the universal packet. The earlier rejection of that independent-choice comparison remains valid.

## Exact retained theorem

In RelativeContinuationUniversal/RetainedCoefficients.lean, RetainedMovingCoefficientPacket stores the original reference for the graph, selected member, comparison families, parameter centre, full chords, native solution and positive weight, along with principal and zeroth coefficient functions, their joint smoothness on the original background/tube region, and their native readbacks on the moving neck neighbourhood.

Its sectionMap is the literal spatialRelativeSection of P.reference.tube, the original centre p0, P.principal, P.zeroth, original background and cutoff |p0.1| + 3.

P.section_onto_of_geometricFredholm assumes p0.1 > 0 and Fredholmness of the actual
fderiv (fun (x,T) => P.sectionMap (x,(T,p0.2))) (0,p0.1).
It concludes surjectivity of the actual full derivative fderiv P.sectionMap (0,p0). The two relative Hilbert coordinates stay fixed in the premise and are included in the conclusion.

The accepted constructor exists_retained_coefficientPacket_native_and_conditionalOnto chooses a reference/coefficient tuple once and retains that literal section in its smoothness, central-zero, native-readback and conditional-onto conclusions. It does not identify a second independently selected section.

## Exact nine-property field map

Set C = P.reference, G = P.principal, F = P.zeroth and Psi = P.sectionMap. Use C.tube.spatialLinearization at the frozen centre for the state operator L and the existing joint derivative theorem's single returned parameter operator B. No coefficient producer is recalled.

| Native property | Accepted same-tuple theorem | Supplied data |
| --- | --- | --- |
| Joint smoothness | moving_section_realizes | C.tube, centre, C.map_zero, original background/domain, coefficient smoothness and native fields of P |
| Central zero | moving_section_jointAtCenter | Same tuple and literal sectionMap |
| Actual state derivative | moving_section_realizes | Same frozen spatial linearization L |
| Actual joint derivative | moving_section_jointAtCenter | Same L and one returned B |
| Native state derivative readout | moving_stateDerivative_native | Original principal/zeroth readbacks of P |
| Native parameter derivative readout | moving_section_jointAtCenter | Original moving gauge and physical residual |
| Core map and full residual readback | moving_section_realizes | Same smooth core, moving neighbourhood, tracks, endpoints and weight |
| Core zero iff physical equation | nativeRelativeContinuation_gauge_core_zero_iff_nativeEquation | Same tuple, C.map_zero, moving gauge and proved freezing |
| Completed zero gives weak equation on full region | nativeRelativeContinuation_gauge_completed_zero_weakEquation | Identical arguments and original full region |

In NativeRelativeContinuationSectionMoving.lean the relevant generic statements are moving_coefficient_freeze (near line 146), moving_section_realizes (161), moving_stateDerivative_native (206) and moving_section_jointAtCenter (235). The complete nine-block packing in NativeRelativeContinuationSectionMovingAttachment.lean, near lines 153–195, uses exactly these statements after coefficient selection. The same proof applies to the already retained fields without reselection.

moving_coefficient_freeze derives the required tail freezing from the actual original family tails and the packet's zeroth native readback, retaining the radius and cutoff. The central gauged map identity follows from relativeMovingTube_map_reference and C.map_zero. Every premise is a field or an accepted same-tuple general theorem. Packing the nine fields is a constructor application, not a new estimate, density argument, native recovery or atlas theorem.

## Both original clauses remain verbatim

The original parameter-sections clause is:

> The joint native section is the literal spatialRelativeSection formed from one retained tube, finite background/domain and coefficient pair, with the original weighted completion, central native solution and principal/zeroth native readbacks on the moving tube. These same selected objects must supply the native zero-chart/atlas attachment; generic smoothness or an independently selected existential section is insufficient. The retained-coefficient consumer constructs and retains one reference/coefficient tuple from the original endpoint spectral-rate certificates, keeping its section fixed in all conclusions.

The original parameter-fredholm clause is:

> For that identical retained joint section Ψ, with both relative Hilbert coordinates fixed at c, the actual state-plus-real-neck derivative fderiv (fun (x,T) => Ψ(x,(T,c))) at the original native center is Fredholm on the same completion and target. No fixed comparison-family operator or independently chosen chart may replace it. The proof recovers the same state block internally and concludes surjectivity of the full state/neck/relative derivative.

Copy the first to active parameter-sections evidence and the second to active parameter-fredholm evidence, and both to structural migration metadata. Keep both producers Open with all original prerequisites and witnesses. Every downstream consumer uses the same local P.sectionMap.

No compact fixed-boundary total-onto statement, zero-neck relative-column surjectivity, regular parameter selection or independent packet equality is supplied. The positive-neck scope exactly matches the original action.

## Accounting

The corrected local assignment removes one duplicate Conditional mathematical application, adds no mathematical action, and does not prove either Open attachment. All three reviewers independently accepted this narrowed route. Count the retirement only when both full clauses and the exact local packet assignment remain active and the full original record is archived.
