# Independent primary compact-topology validator review

Status: PASS as the primary record validator in the explicitly paired acceptance process. This is a source and synthetic-fixture review, not an actual compact-topology compiler acceptance.

## Exact reviewed objects

- Full source/public/material inventory: 5559e0f671ba5509280dfcd394787f1f7e916466.
- Primary JavaScript validator: 3ed950c00edd9d3698f3a484bdf132eece2784f2.
- Reviewed baseline JavaScript: ac3fa93cb04e3e3724d444fff2bf26ce7880b50c.
- Primary Lean audit: f1ab8c928d749589a4c34e370a4e4464c7208638.
- Manifest: 2eaa5a2b5f45d2e345f955de52f6409653143719.
- Material selectors: 928eedad88ab8f8985d3cfb911fe93f8def9eb31.
- Primary author's harness/results: 33a4da7bbc7eb9fd26960dd9fb38891d45aa72f3 / 3fe8c6f17694c555975609b07799cf506d8d6ad4.
- Independent checker: c84c520f6631a8335e1537c157402f5d9b63f6ac, reviewed in 688b2c6812b1b7b78ad0fb8571fd0048536c3c4c.
- Independent primary Lean/material/manifest review: 6ce0eec7a377d59391ee21c2f61a550ee108ed7a.
- Machine comparison and complete cross-test outcomes: 1639a3e2bfaa0508a4d947dc73aaa3aa571e92ab.

I read the entire 230-line primary validator, its complete fixture harness, the author's control receipt, and the frozen material metadata. I fetched the baseline independently and mechanically compared the complete files after the three scope-specific marker/function/schema substitutions.

## Baseline preservation and actual additional checks

The normalized difference contains only four regions. The new code requires the fourteen authored private type obligations; binds the private material body's actual name to its exact logical source identity; resolves all fourteen private type rows; and returns that resolution metadata. Every previous strict-phase, compiler output-path, public/type/body, recursive Std3, count-summary and lossless-number check remains unchanged. No former gate was removed or weakened.

The added logical-name check recognizes exactly:

    _private.<actual owner>.<discovered decimal component>.<complete logical source name>

The numeric component is validated as a canonical decimal component and is never converted to a JavaScript Number or fixed to zero. Matching additionally requires the independently expected owner, exactly one matching actual row, the private flag, absence of the required-public flag, and the declared theorem/definition kind. This agrees with the primary Lean auditor's stronger environment-side privateToUserName plus getModuleIdxFor? resolution. The private sameFullPaths body must be in both the mandatory private type inventory and the private material inventory; its source_name, actual name, module, private flag, definition kind and type fingerprint are cross-bound to the actual-origin row.

The exact frozen inventories have fifteen owners, forty-five public heads (thirty-nine theorems and six definitions, including two Prop abbreviations), seven full material bodies and fourteen mandatory authored private type rows. The manifest adds the single audit for sixteen fresh commands. Actual generated declaration counts remain dynamic. Private/exported overlap is permitted and counted separately, as Lean can report it.

All public rows retain complete type and universe text plus exact UInt64 fingerprints. All seven full CONTRACT bodies are required and checked against their actual definitions; six additionally bind to PUBLIC. Every actual-origin row is checked for owned origin, full type, visibility flags, recursive axioms and fingerprints. Per-origin and TOTAL counts and axiom unions are recomputed. No source declaration count is substituted for the discovered environment count.

## Independent execution of the fixtures

The author's harness was independently executed from the exact saved source and frozen metadata. It produced the exact saved result: three valid variants accepted and forty-two corruptions rejected. In particular, a required private row remains mandatory even when the corrupted fixture repairs the aggregate totals, and a discovered private index of 17 is accepted.

I also ran the primary validator against all fixtures from the independent checker using a small observation adapter. All five valid variants pass, including timestamp/BOM handling, info-prefixed records, canonical definition names, and a private material definition that is also exported. Seventy-three corruption cases are rejected by both implementations. Maximum UInt64 18446744073709551615 and the above-safe-integer body fingerprint 9007199254740993 remain exact strings. The independent fixture uses private index 37, so both distinct nonzero private indices are exercised.

The remaining thirty-six negative fixtures intentionally exercise checks supplied by the independent source-bound checker rather than the preserved primary parser interface. Their exact list is recorded in the machine result. They include source/commit/plan/hash binding; audit-command ordering and the exact toolchain/run namespace; an overridden strict flag; explicit warning/error lines; duplicate JSON keys and redundant universe metadata; optional fields absent from the real primary emitter; and mutation of the independently frozen source inventory. The primary parser accepts those synthetic cases in isolation, exactly as its baseline/interface permits. This is not evidence that those cases satisfy the combined acceptance gate: c84c rejects all 109 negative fixtures, including every one of these thirty-six.

## Acceptance boundary

This review therefore approves the primary adaptation together with the mandatory independent c84c source-bound validation and the already reviewed protected build driver. It does not promote the primary record parser into a standalone source or execution verifier. Both validators must be run on the same complete successful fresh log, with exact source/control binding, sixteen actual fresh commands, complete public/material/private/generated records and subsequent semantic review.

No repository branch, production source, workflow, action status or proof control was changed. No actual compact-topology compile, axiom acceptance, conservation closure or publication is claimed by these synthetic tests.
