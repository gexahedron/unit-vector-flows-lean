# Identity-face regularity: implementation checkpoint

Claim: [#204](https://github.com/gexahedron/unit-vector-flows-lean/issues/204).
Base source: `30dfdad5fc88cc08436c3f1e4a98f24134aad287`.
Branch: `codex/identity-face-regularity-20261210-aa86`.

## Original contract

The sole action is `continuation-analysis--identity-face-regularity`: the state
derivative of the actual joint continuation section at neck zero is onto for
every native solution, every complete ordered chord pair and every required
stage, including the empty stage. The selected cylindrical member, its entire
almost complex structure, original positive weight and starting boundary profile
must be retained. No nonstationarity or index restriction is permitted.

The five original prerequisites remain unchanged. In particular, the original
action does not assume the separately open parameter-Fredholm action.

## Proof strategy and discovered interface constraint

The existing general chart-independence theorem requires Fredholmness of the
target chart. Assuming that conclusion here would be an additional mathematical
obligation. Instead this lane compares the actual completed identity section on
the SAME certified spatial tube used by cylindrical regularity.

1. Identify `ofStripData A` with the original ordinary equation off shell, retaining
   the full Hamiltonian, selected complex structure, complete maps, both chords,
   density and finite-energy condition.
2. Derive a realized ordinary chart and a physical residual readback from the
   original certified cylindrical section, preserving its section function,
   linearization, tube, weight, frame and completion.
3. Use equality of physical residuals on the dense smooth core and continuity to
   identify the identity section near zero with that literal certified section.
   Their derivatives are then equal; onto-ness comes from the original selector.
4. Attach the homotopy section constructor to that exact retained reference tube.
   A theorem with an arbitrary independently chosen tube does not discharge this
   attachment.

PR #173's supplied-reference adapter is a useful proposed interface, but its
research source is not an accepted compiler dependency. PR #168's outgoing-profile
reference and PR #173's relative reference differ in the incoming case and must
not be silently identified. Coordination is recorded on PR #173.

## Third source checkpoint: concrete producer and retained applications

The coefficient adapter and joint-section producer are now constructed in source.
The real neck is an additional finite readout feature with zero physical source
derivative. The accepted main finite-readout and nonlinear-section theorems build
the actual coefficients and one literal spatialRelativeSection on the canonical
radius restriction of the original C.S. Its record retains that same function,
native readback, original zero, all identity-slice derivatives, joint derivative
and the finite-coefficient provenance.

The original cylindrical all-strip certificate supplies the onto operator. The
new retained consumer first converts every native identity solution to its
same-map ordinary strip, obtains the original C, and constructs the joint section
on that C. It covers both profiles, every full ordered chord pair, every proper
stage including empty, and stationary solutions. The existing native product
symplectic theorem discharges the generic coefficient theorem's nondegeneracy
input. No sixth original prerequisite is introduced in the source statement.

The contribution has 19 implementation origins and an exhaustive-origin audit
with 105 required public heads and 23 expanded definitions.
These are source-inventory counts, not compiler results. Earlier independent
reviews remain pinned to their recorded source hashes. The newly integrated
constructed-section and retained consumer statements require a final independent
source/contract review in addition to the compiler evidence.

## Validation status and exact remaining work

The original action names the joint section supplied by parameter-sections.
Its current parallel producer independently chooses a reference chart C'.
The construction here produces a compatible actual section on the original
cylindrical certificate C, but does not identify that section with C'. Explicit
producer adoption of these identity charts, or a genuine chart comparison, is
still required. The original action therefore remains Open even after supporting
compiler acceptance. A Conditional status listing only the original five inputs
would hide this unresolved attachment. Both independent reviewers confirmed
this stricter publication boundary after reviewing the exact witness contract.

The execution environment went offline after the second source checkpoint.
No new Lean implementation module or audit in this contribution has yet passed
compiler validation. The first IdentityNative attempt failed as recorded below. The third checkpoint is uncompiled source and does not close the
blueprint action.

GitHub-only recovery is tracked by helper PR #206, which is not a merge candidate.
A compatible public cache donor was outer-digest verified before the disconnect;
native restore and inner qualification did not complete locally. The helper is
guarded against an accidental cold dependency rebuild. Complete acceptance still
requires cached dependency admission, fresh checks of every owned implementation
root and Audit, the exhaustive actual-origin axiom/type report, an independent
original-contract/evidence review, and a final diff review on current main.

No blueprint records, manuscript text, peer sources or frozen positions are
modified. The original action remains Open until all required validation passes.

## First real compiler feedback and correction

PR205 run 48446874863, job 148812711076, checked merge source
`37c1327a24616df5c39c6ef3bf87a4ae7e9ed2b7` for head `e5d072f`.
Its cached dependencies loaded and Lean reached IdentityNative. Three exported
reflexivity proofs failed because the time-pullback complex-structure equality
requires the explicit almost-complex-family formula. The correction adds that
formula theorem using the same simp recipe as accepted ContinuationCore, then
rewrites the residual and both coefficients through it. The source inventory
now includes that additional public theorem. This correction still requires
compiler confirmation; the action remains Open.

The executor subsequently reconnected. An owned validation worktree and cache
are being restored on a separate volume; no peer mutable output is shared.
See first-ci-feedback.md for the exact run, artifact and error record.

## Local core compiler progress

After the qualified native cache restore, IdentityNative and SameTube both
passed the common incremental build with warnings treated as errors, one Lean
worker and a 6000 MiB process limit. The successful run is
`1796867920502974207`; its exact plan, summary and log are preserved under
`core-feedback/`, alongside the preceding run that first compiled IdentityNative
and exposed a SameTube syntax issue. The one final reflexivity step and field
notation correction leave the mathematical statements unchanged.

This is two-module incremental compiler feedback, not full fresh proof or audit
acceptance. The complete contribution and original section attachment remain
pending. All independent source review records retain their immutable source
pins; the subsequent compiler-driven changes are identified in README.json.
