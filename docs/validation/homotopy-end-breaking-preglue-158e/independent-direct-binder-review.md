# Independent direct-binder and named-argument repair review

## Immutable scope

The independent coordination/contract reviewer reviewed the fourth Main source
against the preceding source and the previously reviewed inactive direct-binder
contingency.

- Previous Main SHA256: `d2dd8cac77722bcacf18410fa61a39e7625db276f67b657073fb5ee8d37ac79e`.
- Repaired Main SHA256: `14d89309deb7571ad58d08f61933fa1280aef6d72a751af369b8a974abbc3195`.
- Repaired Git blob: `c68460843185410c7f74b102b98d633a08b429df`.
- Previously reviewed direct-binder contingency SHA256:
  `c5f488949d3ee7c9c2d7743c830da02d4e1259e379d4bdbd3d78f406d4c32987`.

Only `JainFirst/Unconditional/HomotopyEndBreakingPreglue/Main.lean` changes in this
proof repair. Generic, Audit, the contribution inventory and the common gates
retain their original scope and requirements.

## Independently received diagnostic evidence

Run `48504401788`, attempt `1`, checked source
`1a9e8de3c91e3b4ba00c1e7e5371d9b06006a1b5`. Its diagnostic artifact `16384831558`
has exactly 5,687,896 bytes and provider ZIP SHA256
`3f6546b8d8dd371817643855ba82ab5ab97a5cb77c66a4792024ec18f5dde432`.

The reviewer independently fetched the provider metadata, downloaded the original
ZIP and verified its size/hash, the inner archive hash, and every manifested
member size/hash. The original log reports successful incremental Generic
compilation, a surviving `coordinates` warning that the declaration uses `sorry`,
and two parser errors at the named set argument `(A := ...)`. The terminal
predicate error follows those failures. No exhaustive audit or successful fresh
three-root acceptance was produced.

## Exact source change and API preservation

The `coordinates` declaration now binds `s`, `p`, `b`, `forward` and `Kplus`
directly, in the intended original public argument order. Its three occurrences
of the local datum alias are expanded to the identical `retainedData hQ W p s b`.
The result type and chosen `movingCollarCoordinates` application retain the same
datum, original end certificate, starting support, full chord, coordinate model
and nonmembership proof. No chart is supplied as a new hypothesis, no geometric
object is reselected, and all downstream calls retain their argument order.

The two named set arguments now use the escaped identifier `«A»`, avoiding the
local notation token `A`. This names the same implicit set argument of
`exactOnStripData_mono` and does not change either set or subset proof. The
immediate `#print axioms coordinates` command records diagnostic information; it
does not introduce a declaration, premise, axiom exception or acceptance bypass.

An executed exact comparison removed that print command and reversed precisely
the two escaped identifiers, recovering the previously independently reviewed
direct-binder contingency byte for byte. The earlier contingency comparison
confirmed that only `coordinates` changed and that all preceding and downstream
source was otherwise identical. The mathematical predicates, quantifiers,
physical maps, selected parameters and full original certificates remain intact.

## Compiler-probe boundary and remaining gates

The proof reviewer separately tested the escaped named-argument syntax with a
local notation `A` on Lean 4.36.0, with warnings treated as errors, and reported a
successful zero-extra-axiom result. This reviewer independently read its exact
source and the receipt transcribed from the actual execution: source SHA256
`4b0ac53507665b6008d028e011bda434bf4327fec2441d8961fa3051aa7336fa`, compiler SHA256
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`,
`-DwarningAsError=true`, exit code zero, with combined output `probeEscaped : A`
and `'probeEscaped' does not depend on any axioms`. No rerun or project import
is claimed by this review. A separate core-only test reproduced the
section-variable problem described in upstream Lean issue
<https://github.com/leanprover/lean4/issues/14718>: the direct-binder version avoided
the synthetic `sorry` present in that test's section-variable version. These
small probes establish the syntax and the known workaround mechanism, not the
exact cause of the warning in this project or successful elaboration of Main.

**PASS for this source repair and original-contract preservation.** The actual
repaired Main must still compile without warnings, and the complete fresh audit
must reject `sorryAx` and every axiom outside `propext`, `Classical.choice` and
`Quot.sound`. The original three fresh roots, complete provider-bound artifact
verification, and independent full compiled-type/body review remain mandatory.
No blueprint status, prerequisite or layout is modified by this review.
