# Independent forest ninth RootWindows source review

PASS for the source-only candidate `3b0830d4a0fa221781e4d7af6cc01661650fe80e`, replacing executed `9f8635cc22d9930d177c7b0fade0e5f7d8e8385c`. Fresh compilation and exhaustive audit remain pending.

I read the complete candidate, exact whole-file before/after comparison, and all 16 lines of the source-bound actual owner block at raw lines 2460–2475 in packet `97fd7991408899682d2483a3c4a0989012c5926f`. The failed execution is b0a800abe6e1b2c3c1fd749360422e09edc43395, run 48817534888/job 150097177199, attempt 1. The original error is the function-level composition versus explicit lambda mismatch at source line 133; the second axiom-print failure is its sorryAx cascade.

There is exactly one reversible source substitution: the existing anchor-limit simpa uses Function.comp_def in place of Function.comp_apply. The same original anchor theorem, S.clock_strict.tendsto_atTop, selected clock, original root family, full support estimate and target window are retained.

I independently fetched pinned Lean Core source `8e32158627177a2fa009755be2dd46b2e75f5319`, src/Init/Core.lean at revision 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Line 70 states Function.comp_def with equality f ∘ g = fun x => f (g x), proved by rfl. This exposes exactly the function in the reported goal; it adds no analytic or geometric input.

Both complete public headers remain exact, with SHA256 242290304615c0efd662536b9b4d32be0d915ab35ab359adcde473ee210a2e21 and 399bf5857f5e8a1abecec9e0fe3ca4e498f1720acdd57ee56173b9917e6deaff. Every other source byte, both full axiom-print commands, imports, section variables and options are unchanged. There are no material-definition changes, new hypotheses, changed clocks or heartbeat changes.

- Old UTF8 SHA256: 8f20f8c70e719ad6a53668acdeb52b961d02c09e4dd6207a6e6d6454947c9819; 6583 bytes.
- Candidate UTF8 SHA256: 27efd3a59f6fcb3e7658ae8c602cbf65111c014ce101b7b35ed96e85e414aa3c; 6581 bytes.
- Owner receipt: 62f7401c7c763824cc174e4b7eb8500a9214cb66.
- Independent exact machine binding: 6ec8e8dcd0beaa59b37e65faa7e372e11e73af0e.

This review does not assert compiler acceptance or close the action.
