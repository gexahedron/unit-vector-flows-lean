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

## Validation status

The second source checkpoint contains eleven implementation modules, an
exhaustive-origin audit with 69 required public heads and eleven expanded
definitions, and the one-action contribution manifest. These counts describe
the source inventory; they are not compiler results. Independent source reviews
check the original datum, ordered chords, both profiles, empty stage, unchanged
weight, retained witness and absence of an added target-Fredholm premise.

The certified finite reference and its canonical radius restriction are now
constructed in source. The remaining producer attachment is a finite-feature
coefficient adapter: include the real neck in the finite readout feature while
keeping its source derivative zero. The existing main nonlinear-section theorem
then applies to the single supplied reference tube. No new Floer-theoretic
hypothesis is identified by this construction.

No new Lean source has yet been compiled or accepted. The original blueprint
action remains Open. The next steps are exact
source compilation with compatible cached dependencies, complete originating
declaration axiom/type audit, original-contract review, and independent final diff
review. No blueprint records, manuscript text, peer sources or frozen positions
are modified by this checkpoint.
