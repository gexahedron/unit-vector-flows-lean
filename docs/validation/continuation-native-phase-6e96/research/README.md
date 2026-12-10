# Uncompiled regional-readout research draft

`RegionalReadoutJets.lean` is an **UNCOMPILED research draft**. Its complete
246-line source was recovered byte-for-byte from the native reviewer's message
and checked against the hash verified before the host disconnected:

`074d8471ec21ffc6f1044926825b622c12c26a8d41749be32fae904bfe969e22`.

It is not imported by a contribution root, listed in the contribution manifest,
or covered by Lean/audit acceptance. Saving it does not claim implementation
completion.

The draft develops coordinate-derivative and multiplier-jet estimates from
actual smooth finite readout geometry, the strict norm margin of the original
regional state, the bounded feature first jet, and the derivative bound of the
actual represented physical map. It assumes no bounded frame transition or
bounded coordinate derivative. The reverse finite expression is addressed by
applying the final theorem with the two readouts interchanged; identifying that
expression as the inverse still requires equality of the represented maps and
the existing actual-frame identities.

The selected `NativeRegularAt` witness currently erases its readout geometry.
Preserving that geometry for the **same original selected `C, x`** remains
necessary. The moving-chart work in #173 supplies sufficient readout geometry
for its own witness; it does not prove equality to the old selected `C` and
cannot substitute for it without that equality. No replacement chart,
parameter, weight `δ`, or tube radius is authorized by this draft.

The physical derivative bound must concern `C.tube.map x`, the represented
component at the actual regional state, rather than only `C.centre`.
These estimates concern each fixed original chart and state. No neck-uniform
constant, surjectivity transfer, index-one statement, or sliced inverse is
claimed. The reviewer read source parents on the existing implementation branch
and main at prefix `66fd`; no live contribution file was edited for this draft.
