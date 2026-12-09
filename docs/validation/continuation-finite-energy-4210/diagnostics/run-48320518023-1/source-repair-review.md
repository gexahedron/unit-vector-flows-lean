# Review of the first hosted compiler corrections

The authenticated scoped run 48320518023, attempt 1, checked PR head `1b436c02471b3acb4c5b5292decfac2cf61e72c1` through actual integration `009d894dab56aa905bc06cc41b80f85de2bb25ae`. Its original ZIP is preserved alongside this review as base64, with the provider digest and exact manifest. This is failed progress and establishes no Lean acceptance.

The compiler reported one error in the positive-preglue exterior equality and unused section-instance warnings in two supporting theorems. The corrections are limited to:

- `PreglueLp.lean`: locally omit the unused scalar-space instance from `memLp_two_of_exterior_agreement`; explicitly unfold `Function.comp_def` in the positive exterior equality. The original shift by `-R`, maps, hypotheses and conclusion are preserved.
- `FramedEnergy.lean`: locally omit the unused finite-dimensional ambient instance from `framedSection_physicalLongitudinal_memLp_two`. Its proof body and both later energy theorems are unchanged.
- The scoped evidence helper pins these two newly reviewed source hashes. Its comment now distinguishes the original ancestry anchor from the current source bytes. Its executable validation/packaging logic is unchanged.

The unused assumptions are removed only from the two supporting lemma interfaces. The paper-level contract and its five remaining source files, including all three contract definitions and the exhaustive Audit, are unchanged. No linter is disabled and the original warning-as-error/fresh-root gates are retained.

## Independent cross-review

The gap reviewer authored the PreglueLp correction; the paper reviewer independently checked it against the original compiler diagnostic and source and accepted its scope. The paper reviewer authored the FramedEnergy correction; the gap reviewer independently checked that exact one-line delta and accepted its scope. The root reviewer read both diffs and the authenticated original transcript. All three reviews are source-level; successful fresh compilation and actual type/axiom review remain required.

| File | Reviewed current SHA256 |
| --- | --- |
| `FramedEnergy.lean` | `334778ff209113dd6d306f4b5a15df666db894a7d616b75f2aa04494e978a4e2` |
| `PreglueLp.lean` | `76e8fc9b30d574361fb1e4ed0c919831bc0f296b4493ac48fda8ea07ec7edf6e` |
| Scoped evidence helper | `e4c64d01f28034bb8eebb9af2e0e1f379e8a21fead82603c05283401c27cbdd4` |

The original action remains Open. The original three prerequisites, manuscript, peer sources and frozen blueprint are unchanged.
