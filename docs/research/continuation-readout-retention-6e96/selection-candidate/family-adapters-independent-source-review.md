# Independent source review: eight nonmoving family readout adapters

**SOURCE/API/MATHEMATICS REVIEW: PASS. UNCOMPILED; NO KERNEL ACCEPTANCE.**

## Exact sources

The five implementation files were read independently at author commit
`61add3a3a5d8a4a6017a0d33513f0e074d295316` and integrated unchanged at
`f9691f0cf20b22a9636b25900da09c86de7cd0a0`.
Their original production sources were separately read at
`12c328d9fde7d002071c04dbacc8672493899ad8`.

| Candidate | Candidate SHA-256 | Original SHA-256 |
| --- | --- | --- |
| `NativeSelectedContinuationRegularityReadoutOrdinary.lean` | `88a6e5c22ee857a95a1f19b4e8b9a21a80b56fa258f89f363764f8f6006c43af` | `5209223f576a0940b0b19ec1474cfe2fde3fbc709486822068565e30ffc123f3` |
| `NativeSelectedContinuationRegularityReadoutCompactCases.lean` | `025404f91e94d945de1d3c943d8acc2c4459b1ac35e2c0b569fadf6235b7c323` | `bbfb23e147bce61574e1097846c0e30b23f59bebf11b013991cfe0b3504197a3` |
| `NativeSelectedContinuationRegularityReadoutCompactEnds.lean` | `b678b0fbfabdb6754453647a26ae290fa6036f910025ef5d2fec9af0fca0f698` | `b06bacb1a75dbd992e3cd76a44a1e25df889d60cf1b4a44217554b1b561a5eeb` |
| `NativeSelectedContinuationRegularityReadoutIncoming.lean` | `fa084cce2027b0e02cc06bf9d202128aaa0e6f0a5192fc1eeac16262405816b7` | `b9641824523868841f19a169ce0256d8662bfaba937c1c7e6aaeb815b616ae44` |
| `NativeSelectedContinuationRegularityReadoutCompactSelected.lean` | `5c121bbbe3f6508866db91760b543395b148dc2c4b347c8b2f68328f04204851` | `55900a495ee3192e256fa9bce271d2d5b95503b4885012c0869c90bfec39216a` |

The stronger named-brane adapter and chart-property theorem remain the
previously reviewed exact source inputs. No original declaration is redefined.

## Independent complete-command comparison

The reviewer read all five candidate files and independently re-ran a
complete-command comparison against their immutable originals. After removing
only the geometry property and reversing the explicitly intended stronger API
names, all 26 copied definitions and theorems, including their proof bodies,
are identical modulo comments and whitespace.

The eight new forgetful theorems were inspected directly. Every body is
`intro input output u; exact (h input output u).toNativeRegularAt`.
Both sides use the same original family, full endpoints, native solution and
auxiliary parameter. The underlying property theorem retains the same C and x.

The review also inspected section contexts. Predicates and forgetful theorems
occur before the relevant `include` directives. Fixed-pair residual proofs
retain their original weight/spectral/rate inputs. Both selected-incoming
family wrappers keep the original `omit hOrd hSpec hRate in` and instead
derive those three facts from their displayed original packet weight.
Omitted helper declarations are imported from their original owning modules;
their local omission directives need not be copied.

## Geometry and original analytic inputs

The ordinary branch keeps the original graph vertex brane and stage brane.
Its two endpoint spectral realizations and admissible weights are obtained
from the original ordinary-stage family. The all-native-solution end-jet
argument and full chord finiteness include empty and chordless stages.

The physical compact branch uses its genuine fixed upper brane. The final
branch uses the actual Hamiltonian-flow image of the lower brane and derives
its Lagrangian embedding and support equality using the original final-frame
proof. Its chord-finiteness transfer is the original full-chord equivalence.
It does not treat the final lower brane as the physical lower brane.

Both incoming directions retain the original support equality and same-path
chord casts. The same spectral transport is reused through import-all of the
owning module. The end-jet arguments preserve the two directions and their
positive/negative endpoint assignments.

The selected compact and selected-incoming branches retain literal
`Q.data p i` endpoints and the supplied selected parameters. Their spectra,
rates, end jets and complete chord finiteness come from the same original
packet and EndMembers witness. Seed endpoints are never substituted.
The three private fixed-pair proofs are strengthened versions of the original
proofs; the two private same-chord spectral helpers themselves are reused.

Every fixed-pair result invokes the stronger named-brane/compact producer,
whose readout certificate was constructed before its weaker existential
conclusion could forget it. The property-preserving Sard theorem then keeps
that certificate inside the original regularity chart existential, beside
the actual off-centre state and original derivative-surjectivity proof.
No new bound, spectrum, end-jet, regular member or local-cover premise is added.

## Same parameter and original witnesses

Each family predicate still quantifies over every original input chord,
every original output chord and every native continuation solution, without
an energy or index cutoff. Both residual conjunctions use the original full
finite chord carriers. This is residual regularity for one original family,
not a separate choice of a parameter.

The five modules contain no common-parameter selector. Their residual theorem
argument order matches the original Paper wrapper. Together with the moving
branch they are inputs to one stronger upstream choice of c. The forgetful
maps recover the original family predicates at that same c; they cannot
retroactively enrich an arbitrary older weak choice.

The added finite-dimensional feature-space instances are local derived
instances on existing finite products and continuous-linear-map spaces.
They add no theorem premise. Proper-space instances are the original
constructions under distinct local declaration names.

## Validation boundary

This review found no source-level mathematical or API mismatch. It does not
establish elaboration, warning-free compilation, exact elaborated universe
or instance parameters, private helper availability, recursive axiom closure,
or native artifact provenance. Those require the unchanged compiler and
exhaustive audit gates.

The wrappers remain research source outside production manifests. They
retain the data needed for actual frame and derivative comparisons but do
not construct the full sliced inverse or close the action.
