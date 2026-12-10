# Fourth geometry compiler repair

This is an UNCOMPILED source repair tied to original run48599480677/attempt1/job149341383249 at proofc38d73c2da31348b3e3bc2646d3972d9ec6c4ca7. The full original log is174,534 bytes, SHA2562baf9bdb47ce857a073663dbe71258572c1f5a283b8e292230e7a76a28177456; its indexed incremental record is13,299 bytes, SHA256675ac1c30c1f1ed1c334609206b67d7cda041c666ca2382b0e39839140a226c4.

The Geometry owner now has no type or kernel errors in that run, but five unused FiniteDimensional ℝ A warnings. Scope omit to exactly those five theorems. The same scoped omit is also applied to readout_firstJet_bound: its only use of that class was through readout_of_state, one of those five repaired theorems. This sixth omission is a static direct-dependency repair, not a reported diagnostic. Every omitted assumption is recorded as a stronger theorem telescope; warning gates remain enabled.

In RegularityReadoutCompact, replace the failed simp-only unfolding of fiberDerivative with exact hQ.unique hT. The existing derivative theorem already states the needed fibre derivative, so no import or definition exposure is changed.

In ReadoutFrameChange, explicitly name Floer.closedStrip at all six bare domain sites. This is the original tube/geometry domain displayed in every actual mismatch; both boundary points remain on the same original closed strip. No frame, chart, state, weight, radius, brane or estimate changes.

Exact reverse transformations restore all three original owner byte strings. The other eight roots, the eleven-root manifest, audit, package pins, import lists and proof budgets are unchanged. MovingReadout and RelativeStateDerivative had successful incremental builds in the original run; this does not replace their required fresh validation or certify later owners. The full inverse action remains Open.
