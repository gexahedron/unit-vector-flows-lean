# Independent review: compact topology clock inventory resolver

Result: PASS for the bounded source-readiness transformation. This is not a Lean compilation or activation certificate.

Reviewed resolver 9bb11e28d365b1fa4a478d84347fb238c94912fc in full, with owner replay 7aa605e2f6890649cf265de95035afba111d9239. Independently replayed exact historical inventory 5559e0f671ba5509280dfcd394787f1f7e916466, bounded delta 40b8f3cd15ea476c83a1593abb68fd5f3bde0922, and reviewed source 15c0cfb9272815f0a7722491dff6b2923cc5ef5b.

The deterministic result, serialized by JSON.stringify with preserved insertion order and no trailing newline, has SHA256 44a9cf51937c4a927bf78ee2cbab1a943e03f65508e7c619cc657401b0db28aa and 333934 UTF-8 bytes. A second complete replay is identical. The expanded inventory is retained only in memory and has not been published.

The resolver has no filesystem, network, ref-update, control-update or acceptance operation. It checks exact Git blob identities for all three text inputs, source SHA256 values, all five unique forward and reverse substitutions, complete declaration/header/body hashes and exact source line positions. Changed or padded base, delta and source texts, plus the obsolete source, were each rejected.

An independent structural comparison confirms that only the selected owner's blob, source text/count, declaration text/line metadata, and its material source bindings change. The other 14 owner records are exact. All unrelated top-level fields are exact, including required heads, private obligations, historical dependencies and controls. All five public source headers and all four private complete declarations are exact. Only matchedLevelContinuationPiece has a changed material body; matchedLevelCoordinate and private sameFullPaths retain their exact bodies. The semantic source review remains 04d97279cbab66d7fabbe1c5906851180741ba22.

The unchanged scope is 15 owners, 45 public declarations (39 theorems, four definitions, two abbreviations), seven material bodies, 14 mandatory private type rows, no generated-state obligations and 16 fresh compiler roots.

Important limit: dependency provenance remains the copied historical binding and is explicitly unactivated. This resolver does not certify the currently executing forest or geometry stages. Production activation still requires the later exact dependency refresh and successful paired audit/semantic acceptance.

Independent mechanical checks: 7ffc9f308c366974ca17199415775a8328b801db.
