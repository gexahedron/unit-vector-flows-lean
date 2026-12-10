# Retry 5: exact conjugacy linter feedback

This is diagnostic evidence from [run 48565324973, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48565324973), job 149218397347. The immutable proof source is `6a061f91a9e912e1b9abd7d40bbcfbdb407b21d3`; the helper is `8ba256c444dd350d484f6e0fff62d96c9372d9df`. Its reviewed control SHA256 is `5af5f955da83b828c0cbcd18f86ad07a8558f0461498aed1b33f9ee70958bdba`.

## Result

The 32 bounded dependency warmups passed. Nine owned roots passed their incremental checks: `Count`, `FrameGauge`, `Index`, `NativeWeight`, `PrescribedNormalizer`, `SameCompactTube`, `Selected`, `Stationary`, and `Weights`.

`ExactConjugacy` was rejected by the unchanged warning gate. Its complete log reports six warning headings: unused or unreachable tactics at line 61; unused finite-dimensional section instances on the private residual lemma at line 92; and the `letI`/`let` style warnings at lines 135 and 138. There are no elaboration or type errors in that log. The source must fix these warnings; the gate and linter settings remain unchanged.

`RetainedComparison` and `NativeCount` were blocked at their import boundaries. The full fresh contribution check and exhaustive `Audit` did **not** run. The nine incremental passes and checkpoint packing do not establish mathematical acceptance.

## Authenticated receipt

The diagnostic artifact is `16415227102`, 9,876,522 bytes, SHA256 `f70c848cb4246f0598a024c7e02e616c52be148ed081fcd346dffd076c6c97df`. All 96 ZIP members passed CRC/path checks. The unmodified guard SHA256 is `0c109eb71ca81f9e439f17e579f1a61fdbd5792819bb72ec5f484077a04dea2d`. Its 45 module source SHA256/Git-blob maps, compiler pin, verification files, exact scope, and every recorded plan/probe/build-log hash were independently checked against the reviewed control and received bytes.

The archive was first received while checkpoint packing was still running. The workflow subsequently completed with failure at 14:26:46 UTC on 2026-12-10. Status artifact `16416426422` repeats the identical guard and records successful checkpoint packing (exit 0). Its digest and the native checkpoint transport metadata are in `transport.json`; the native archive was not downloaded locally.

This directory preserves the original guard, all ten attempted owned-root build logs, and compact transport/summary records. Full plans, probes, state, and logs remain in the authenticated diagnostic artifact. The next check retains the separately reviewed V2 dependency donor and unchanged common controllers, binding only the newly repaired immutable source through a reviewed control.
