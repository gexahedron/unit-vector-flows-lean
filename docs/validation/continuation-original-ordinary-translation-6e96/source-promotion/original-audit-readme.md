# Original ordinary translation: prospective audit

**UNCOMPILED; independent review pending; no activation.**

This package copies the corrected implementation from [90057b6c](https://github.com/gexahedron/unit-vector-flows-lean/commit/90057b6ce0d23d8a429d42749880642cd1bb81d7) byte for byte. It introduces only an audit owner, its read-only record parser and a two-root manifest. PROVENANCE.json records exact pins.

The two public theorem contracts retain StageWeight through the existing `include hw in` commands. The first requires a nonempty stage; the second retains OriginalLocalPacket for the empty-stage case. Both keep the supplied C, original delta, hH and nonstationarity. They derive the complete weighted translation jet, its value slot, nonvanishing and kernel membership. They do not replace C or the original physical phase.

The Lean audit uses the reviewed 019bdd original-directional checker with only inventory, record tags and package labels specialized. It prints both public types and the private ambient-end-jets helper type, and exhaustively checks actual-origin declarations including the anonymous Fact instance. No generated declaration count is assumed. The parser's `def verify` through EOF is byte-identical to ed5aa/534e.

Static inventory and parser checks do not establish compiler acceptance. A later exact-source build must compile the implementation and audit freshly, bind the actual receipts, and independently inspect the full emitted types, especially hw, hs, hPacket, hH and hu. No workflow is included.
