# Independent forest validator review

## Result and scope

PASS for the JavaScript validation extension only. The reviewed candidate is `ac3fa93cb04e3e3724d444fff2bf26ce7880b50c`, against the previously reviewed baseline `33222b5705c7c4ae71f63e2ae39eec027b4ca86d`. No validator source change is requested.

This is a source comparison plus independently executed synthetic parser tests. It is not a Lean elaboration, fresh proof audit, or acceptance of the forest conservation theorems.

## Exact inputs

- Candidate validator: `ac3fa93cb04e3e3724d444fff2bf26ce7880b50c`; SHA256 `edc45a99b6da500377b2dcea89d2ee74ba8a944b0aca2fd80575deff00fe6104`.
- Baseline validator: `33222b5705c7c4ae71f63e2ae39eec027b4ca86d`; SHA256 `c2fbba701eec7f756751e8eaf9f70b50f4c6c2fc897e4664bbba5032d95a8ecf`.
- Required material selectors: `2dcc2aa0891d211c0267ad0da0c8a17501086948`.
- Actual 45-owner source inventory: `1b3c823c7880fc7a0761a2cf158bfcc2174a356e`.
- Author preflight reviewed as supporting evidence: `18e02c647d8a5b43c2374deb53e6826a6c80f43e`.
- Independent fixture generator: `139e514a649cbc5178e423aa8b2a099005c73d48`.
- Independent complete fixture results: `e8ca2d695723a2da82bca2fc496657d18de098d9`.

## Unchanged acceptance gates

A mechanical whole-block comparison confirmed that the following sections are byte-identical to the reviewed baseline:

1. The lexical JSON-number conversion, preserving UInt64 decimal strings before JSON parsing.
2. Compiler-step success, unique actual fresh-driver boundary, all expected strict compiler commands, root uniqueness, explicit object/interface paths, and their common strict run directory.
3. PUBLIC owner/kind/name coverage, complete type rendering, universe lists and UInt64 fingerprints.
4. Complete actual-origin AXIOMS enumeration, required-public cross-binding, actual visibility flags, full type checks and the recursive three-axiom allowlist.
5. Every per-origin and TOTAL count, kind subtotal, axiom union, and allowed-policy check.

The signature adds one independently bound `expectedMaterial` argument. The only replacements are the old public-definition-only CONTRACT logic; all additional checks strengthen that logic and retain its original public-definition coverage.

## Material coverage and binding

The exact supplied inventory contains 138 explicit public heads across 45 implementation origins: 118 theorems, 19 definitions and one structure. The expected fresh-root list contains those 45 origins and the exhaustive audit root.

All 19 public definition names agree exactly with the definitions in the actual public inventory. All ten named private source identities and owners agree exactly with its material private definitions. The five anonymous-instance selectors correspond to the one private ContractibleSpace instance and the four explicit local ChartedSpace/IsManifold instances in the two recorded owners. The 20 generated-state selectors have exactly the 19 ordered field names and constructor name from the source inventory, the correct common owner, ordered indices 0–18 and the constructor's null index.

The candidate requires exactly 34 CONTRACT records: 19 public values, ten named private values and five anonymous instance values. It rejects duplicate actual names, duplicate logical private identities and duplicate instance owner/class selectors. Every required role must be present; a replacement record from a different role cannot silently satisfy the missing one.

Each material record must contain a nonempty, untruncated body and exact-range UInt64 body/type fingerprints. Public bodies bind to their PUBLIC type fingerprint. All 34 bodies additionally bind by actual declaration name to an AXIOMS record with the same owner, definition kind, visibility flag and type fingerprint. The full elaborated type is retained in that actual-origin record and remains subject to the unchanged completeness and recursive-axiom gates.

All 20 generated state members must occur in actual-origin enumeration with the exact name, owner and declared kind, exported and nonprivate, and outside the explicit-public subtotal. Omitting one is rejected even if all summary counts are recomputed to conceal the omission.

Two boundaries of this JS review are explicit. The exact private-name-to-source-name identification and anonymous-instance class-head computation are performed by the Lean audit; the JS validator checks their output against the pinned selectors and actual-origin records. Projection registration indices and constructor field count are likewise checked by the Lean audit, while the JS side independently requires complete named member coverage and types. Claims is reviewing those Lean-audit mechanisms separately.

For the ContractibleSpace instance, private visibility is mandatory. For the four local instances, `must_be_private: false` imposes no a priori private/public polarity; their reported flag must still exactly match the actual-origin record. This is the implemented contract and is not represented as a fixed source-level visibility assumption.

## Independent executable fixture checks

I constructed the fixture from the current actual 45-owner/138-public inventory, rather than relying on the author's prior 43-owner fixture. The complete candidate fixture passed with:

- 46 strict compiler commands;
- 138 PUBLIC records;
- 34 CONTRACT records;
- 173 synthetic actual-origin declarations;
- 45 ORIGIN records and one TOTAL.

The same nonmaterial records also passed the baseline validator when the 15 newly required nonpublic body records were removed. This checks compatibility of the unchanged gates.

All 26 targeted rejection tests passed. They cover absent material inventory; omitted private and instance bodies; wrong or duplicate private source identities; wrong instance class; the required-private flag; actual-origin owner, kind or visibility mismatch; public/private type-fingerprint mismatch; UInt64 overflow; truncated body/type; omitted generated projection or constructor even after repairing summary counts; wrong generated kind/visibility; forbidden recursive axiom; wrong axiom union; repeated driver; omitted command; wrong strict namespace; different object/interface run paths; and an unsuccessful compiler step.

The independently parsed values `9007199254740993` and `18446744073709551615` were preserved exactly as decimal strings. The out-of-range `18446744073709551616` was rejected.

## Acceptance limitations

The synthetic records deliberately contain synthetic type/body strings. Their acceptance demonstrates parser and gate behavior, not proof validity. Actual acceptance still requires the complete lossless fresh Lean output, all 138 real public types, all 34 real material bodies, all recursive actual-origin rows, successful strict commands, and the separately bound unchanged driver/source/control evidence. No branch, implementation source, dependency pin or protected proof control was changed during this review.
