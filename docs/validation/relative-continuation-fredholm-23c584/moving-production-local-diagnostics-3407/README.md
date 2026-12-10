# MovingProduction local diagnostic attempts at proof 3407bd78

Acceptance: none. These are supplementary single-module diagnostic inputs and negative execution receipts, not a fresh build or a proof of the action. The repository theorem is unchanged in this checkpoint.

The original source is exactly proof commit 3407bd78eb57402ce7494bef59ce6c4c443e9353. The candidate changes only three canonical local NormedSpace aliases before the unchanged public theorem header and proof. No candidate theorem has been accepted or compiled here.

The first invocation mistakenly passed Lake's --no-ansi flag to direct Lean and failed immediately; its receipt is retained as setup failure. The next original and candidate probes reached their 180-second external bounds with empty logs. Those stdout-only probes are inconclusive: pinned Lean BuiltinEvalCommand.lean runs #eval inside IO.FS.withIsolatedStreams and only then stores logInfoAt, so flushing stdout cannot establish a live execution boundary.

The corrected original-header probe writes filesystem sentinels after imports, before the theorem, and upon entering the body. It received SIGKILL after 68.5 seconds, before the external bound, with no sentinel and no compiler output. This supplies no evidence of theorem/header progress. Observed maximum child RSS was 735340 KiB; subsequent MemAvailable was about 1.44 GiB and Shmem about 6.31 GiB. Resource pressure is consistent with an OOM kill, but exposed cgroup event counters were unavailable, so the cause is not asserted. No corrected candidate probe was started.

All probes used the exact pinned compiler SHA256 db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00, -j1, -M2000 and warningAsError=true. The theorem's original 17000000 heartbeat and 240000 synthesis budgets are unchanged. No olean/ilean/IR output was requested or emitted.

The current runner includes filesystem markers and child-RSS measurement; the earlier stdout-only receipts were produced by its immediately preceding versions. Source input hashes and exact commands in each receipt bind the actual invocation.

The complete diagnostic import transfer is durably recorded at e9e1e458573b2ee4a7cc5fe19199f06672ff00da, docs/validation/relative-continuation-fredholm-23c584/diagnostic-cache-transfer-3492e7b0/. It binds all 14268 supplied companions to the authenticated b048 checkpoint, plus retained donor provenance. Local transfer receipt SHA256 is d79b8846c55e59c7d83c2cd210fe2c42fb89bfadd0943f3886edea10f0e8296c. No binary cache body is copied into this documentation checkpoint.
