# Integration import graph and existing cache records

The exact integration source keeps `Readback.Main` outside its import graph. The same is true of the actual `ContinuationEquationContinuity.Retained` and `ContinuationBreakingTraces.Paper` branches checked separately.

## Exact source binding

Source: `81c91c4f762003d3ead701ddfbddbc6551236c89`.
Recipe: `6a0cb786d572b0852ba105c4de1421c1cd1263eb`.
Published integration: `ca8bbc8ebc21bcb6b019b5c8d1207fbe7bacdcc6`.

All have the identical `JainFirst` tree `3cace9addc0f62be635872ab7cd8179fd00ac37b`. The contribution arrays and common gate/configuration blobs also match. Analysis used the separate source view at `ecde03ad67782ded89a392540893baf809af5058`; the final binding verifies exact tree equality. Main `0909d32d`, the 59 predecessor-namespace files from `ce64be11`, and the 36 primary-namespace files from `c832ba9a` are preserved.

## Project graph

| Classification | Modules in the requested integration graph |
| --- | ---: |
| Original/main | 3,100 |
| Predecessor implementation | 56 |
| Owned implementation | 34 |
| EquationIntegrationAudit | 1 |
| Total | 3,191 |

The predecessor namespace has 57 Lean modules: 56 implementation files and its separate Audit. The specified 34-root integration manifest imports all 56 implementations but not that predecessor audit. A separate predecessor audit lane can include that additional root.

The corresponding primary graph has 3,125 modules when its 33 implementation roots and two primary audits are selected in the same main source view. Integration adds ten original/main modules, 56 predecessor implementations, the adapter, and EquationIntegrationAudit. Its selected manifest omits the two primary audit modules. The ten added main modules are enumerated in the cache-record report.

Separate cones contain 3,190 modules for EquationPredecessor, 3,143 for Retained, and 3,088 for the actual Bstar Traces.Paper module. None contains Readback.Main. Source bytes were checked against the exact Git blobs while constructing the comment-aware import graph. The saved full inventory contains two additional primary audit modules solely for comparison; its actual integration order has 3,191 entries.

## Bounded cache-record comparison

Of the 3,100 original/main modules, 3,017 match previously qualified historical source records and have six output paths present. Another 41 match successful local source/receipt records with six paths present. The report lists the remaining 42 original/main modules with exact source hashes and direct project imports. This includes the ten added integration modules. The use of both surviving local profiles explains why one more original record is available than in the earlier expanded-profile-only estimate.

Twelve of the 34 owned implementation sources have matching local receipt records with six paths present. The canonical strict lane must nevertheless freshly check its declared owned roots and audit.

All 56 reachable predecessor implementations match the preserved successful packet's source hashes, compiler identity, configuration, and six manifest-bound output entries. Those output entries total 87,317,637 bytes. The packet also records the separate predecessor audit. Its borrowed dependency bodies are omitted; the 40,131-path borrowed inventory was not replayed here.

Presence, source equality, and recorded hashes are coverage evidence. Current output bytes and complete recorded import graphs must still be requalified before any artifact is reused. No compiled payload was extracted, copied, installed, or admitted by this analysis. No Lean process was invoked. The primary 5336250 checkout, stopped source snapshots, and prepared compiled namespaces were preserved.
