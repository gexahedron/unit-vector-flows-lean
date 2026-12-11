# Independent review of the OriginalContract notation correction

Reviewed on 2026-12-09 for action
`capped-weights--continuation-moving-track-labels`, claim #181 and PR #182.

**Source-review verdict: passed for the exact narrow correction below. Fresh
compiler and exhaustive runtime-audit acceptance remain pending.**

## Source identity

The reviewed file is
`JainFirst/Unconditional/ContinuationMovingCoefficientLabels/OriginalContract.lean`.

| Version | SHA256 |
| --- | --- |
| Original public proof head `bbbf2576088cfd9465eaf883f1befc0f3d1b017c` | `59e530a363291fa0e7e70e09bc2bfb16606985835fa09c41f3e6eba7d7e58bc8` |
| Corrected source | `a7dc5146f1847f51cdea493d48f32c64d1fc76b3177b43f211971cf635aa5265` |

The corrected Git blob is `8624a7a2b16599568d23b6a5ebb35cb380f8e371`.
It has 16159 bytes and 301 lines.

## Exact change and why it is needed

A genuine common fresh check accepted Geometry and NativeView but reported
parsing/type errors in OriginalContract; Audit was blocked by that failed
import. The failures concerned the local wrapper notations, including a planar
profile being parsed in a proposition position and unexpected closing
parentheses. That run is failed evidence, not acceptance of OriginalContract or
Audit.

The correction adds explicit maximum argument precedence to exactly five local
notation declarations:

| Notation | Arguments with explicit `:max` precedence |
| --- | --- |
| `Track` | `prof` |
| `HTrack` | `T` |
| `HData` | `T`, `c` |
| `KView` | `c`, `u` |
| `HView` | `T`, `c`, `u` |

The independent reviewer read the entire Git diff, checked whitespace, and
reconstructed the corrected file by applying only those five literal
declaration replacements to the public proof-head bytes. The reconstruction
matches the corrected file byte-for-byte. No notation expansion body, theorem
statement text, proof term, definition body, import, parameter, instance,
heartbeat budget or other source line changed.

## Original contract and paper fidelity

The mathematical construction remains the original fixed-label attachment:
the literal edge-first reassembly, the fixed cylinder over the actual retained
Hamiltonian image, and containment for every planar profile. The native view
retains the supplied continuation map, complete ordered chords, original moving
analytic lower boundary, unchanged upper support, continuation equation,
density/energy and installed signed-square coefficient class. The retained K/H
consumers use the same original families, relative datum, directions, neck and
member parameters. The original-filter limit statement is unchanged.

The paper explicitly permits one fixed lower coefficient cylinder throughout
the moving-boundary comparison, including as a labelled subset that is not
itself Lagrangian. This correction adds no hypothesis, construction assumption,
new coefficient label, replacement analytic problem or new axiom. No manuscript
amendment is indicated by this parser correction.

The action statement and all four original prerequisites remain outside this
source edit. In particular, the original open parameter-data input is not
constructed or discharged here. The planned status transition remains subject
to the full acceptance gates already recorded in the original-contract review.

## Required next evidence

Replan at the corrected durable source identity and run the real common fresh
gate for Geometry, NativeView, OriginalContract and Audit. Require all 24 fresh
output facets, exact source/compiler/import/log bindings, stable inputs, all 34
required public types, nine definition bodies, and the exhaustive actual-origin
recursive-axiom audit over the three implementation origins. Independently read
the actual type/body evidence and review the final original-contract and
blueprint diff before any action acceptance.

The earlier failed run and historical incomplete checkpoint remain distinct.
This note contains only the public mathematical source correction and its
review; it does not publish raw build-environment or resource records.
