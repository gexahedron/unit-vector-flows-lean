# Compiled contract review: homotopy end-breaking preglue

## Decision and review role

**The actual compiled mathematical contract is accepted for
`continuation-homotopies--end-breaking-preglue`.** The complete types and definition
bodies in the original successful provider packet establish the original geometric
construction, with the original retained family, representatives, complete chord
paths and both attaching ends.

This is the mathematical contract review of the packet identified below. Final
repository promotion must also pass the separately maintained full receipt receiver.
This note does not substitute a local readback for that receiver or claim a receiver
run which has not occurred.

The reviewer implemented Generic.lean and assisted with Main's compiler-driven
binder/syntax repairs. This note records an additional direct examination of the
compiled contracts and the original action; it is not presented as an independent
review of the reviewer's own Generic implementation. The separate coordination
reviewer independently reviewed both implementation files and the repair deltas.
The parent reviewer and coordination reviewer are also reading the actual outputs.

## Exact evidence identity

| Item | Original provider identity |
| --- | --- |
| Repository | `gexahedron/unit-vector-flows-lean` |
| Producer | [run 48511475276, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48511475276) |
| Producer source commit | `60d24de987276d04274800fdbd1a5b0e8ecc96b7` |
| Immutable proof reference | `03e2ca015909fe867d0acea53cc67f34e4ad63a7` |
| Original artifact ID | `16387877244` |
| Downloaded ZIP bytes | `9273610` |
| Original ZIP SHA256 | `848f0727405cac7cb1309d5f0a298968c45b83060e1dd8033a11bcfa52e054f1` |
| Inner evidence TAR SHA256 | `3d53f6721b60d17eff0e73b1f5c427c96b1774f90f48629a4278b109f69f013a` |
| Original strict run directory | `runs/1796894712391325702` |
| Original Audit.log SHA256 | `f66a81981130f277a3c7e51fecd19e57053cd62a93f4e9fb01f664c4a5998519` |

The accepted source hashes are:

| Module | SHA256 |
| --- | --- |
| `JainFirst.Unconditional.HomotopyEndBreakingPreglue.Generic` | `3b6f2cd423bb551f543dcefa8145dcb538c8ae8c79f7838fe08af3d11dc3e488` |
| `JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main` | `61f49983c0d77abe830d67731d0c430496b3be3db20f0cfefc737c1e2ec0238e` |
| `JainFirst.Unconditional.HomotopyEndBreakingPreglue.Audit` | `08aa196b4773ca8446a79ef8f7597dfd25e0c5d4470835e62192039425d44909` |

The packet contains successful fresh checks of all three owned roots. Its original
strict Main output reports only `propext`, `Classical.choice` and `Quot.sound`
for `coordinates`; the earlier synthetic placeholders are absent from the accepted
actual public signatures.

I independently hashed the downloaded ZIP and original Audit.log, and checked that
the complete derived JSON views equal the exact corresponding raw audit records.
These are 76 origin declarations, including 34 private declarations, 42 exported
types, 42 definition bodies, 21 mandatory public heads, nine inherited contract
heads and five inherited definition bodies. Every origin row has only the allowed
three axioms. The audit's complete expression serialization records 18,044 DAG
nodes and 98 roots. The complete selected contract view is 24,388 bytes, SHA256
`358ee9b466883d9fe6049f8090f5ba8197c28817164de8ed1fc9c704e6fa7ccc`.

## What was read from the compiled environment

The following actual outputs were read in full, rather than inferred from a green
process exit or a theorem name:

- the two `exists_*BreakingPreglueAt_of_tail` types;
- `paperHomotopyEndBreakingPreglues` and the complete type and body of
  `PaperHomotopyEndBreakingPreglues`;
- `coordinates`, including its complete type and definition body;
- both actual paper `negativeExactTail` / `positiveExactTail` types and both
  exact-tail constructor types;
- the complete inherited `BreakingPreglues` type and definition body;
- the complete original `NegativeBreakingPreglueAtLength.mk`,
  `NegativeBreakingPreglueAt.mk`, `PositiveBreakingPreglueAtLength.mk` and
  `PositiveBreakingPreglueAt.mk` types;
- the complete original negative/positive raw-map and continuous-map definition
  types and bodies.

The raw backing records are in the artifact member
`runs/1796894712391325702/logs/JainFirst.Unconditional.HomotopyEndBreakingPreglue.Audit.log`.
The derived files `all-exported-types.json`, `all-definition-bodies.json` and
`all-inherited-contracts.json` reproduce those records exactly.

## Original witness and family attachment

The terminal theorem explicitly retains the finite graph, incidence enumeration,
fixed edge, trace radius and its strict bounds, end family certificate `hQ`,
window `W`, stage `s`, endpoint/member parameters `p,b`, direction
`forward`, and the two supplied comparison families over exactly
`retainedData hQ W p s b`. Their directions are `forward` and
`!forward`; both use the same original upper structures and buffered window.

Its only stage restriction is `edge ∉ s`. Thus the empty stage is included.
The original comparison parameters `bplus,bminus` are explicit, as are the
nonnegative fixed homotopy neck `T` and every relative parameter `c`.
There is no preglue certificate, auxiliary replacement family, selected chart,
strip-regularity assertion, index assumption, or desired preglue
smoothness/boundary conclusion among the terminal theorem's extra hypotheses.

The actual predicate body applies the **original** `BreakingPreglues` to

`translatedData Kplus.family Kminus.family bplus bminus T c`,

the literal `NativeRelativeContinuationMoving.lowerTrack`, the fixed original
upper-brane support, and the same retained autonomous datum at both ends.
Both lower end sets are the original `movingLowerTrack ... chordStart`.
They are not the two opposite endpoint branes of a single comparison. This is the
correct return to the starting brane for a round trip.

The coordinate's actual body calls the existing `movingCollarCoordinates` with
`paperEnd hQ`, the same retained datum and its zero-Hamiltonian proof, the
proper-stage certificate, `chordStart`, and the original negative collar of
`Kplus`. Its signature has no component maps, gluing length, homotopy neck, or
relative parameter. The same chosen coordinate function is supplied at both ends.
It is constructed from the original endpoint geometry rather than assumed.

The actual tail types identify the negative coefficient ray as `Iic (-T)`
and the positive ray as `Ici (T + 1)`, and include the compactified endpoint
in each corresponding boundary-track identity. These are precisely the actual
autonomous tails of the retained homotopy.

## Literal maps and complete certificates

The compiled `BreakingPreglues` body is the conjunction of two statements over
all original matched native pairs. The negative side quantifies over
`ContinuationStrip K lower upper input x.val` and `Strip Pm x y`.
The positive side quantifies over
`ContinuationStrip K lower upper x.val output` and `Strip Pp y x`.
The common chord and both outer paths remain full continuous chord paths.

The original raw definitions, read from the compiled environment, compactify the
negative formula using `compactStripShift R u.map` and `w.map`, and compactify
the positive formula using `w.map` and `compactStripShift (-R) u.map`.
Thus only the autonomous component is translated; the central continuation map,
its fixed homotopy parameter and all coefficients stay fixed.

The at-length constructor types include all of the following original clauses:

- continuity of the raw compactified formula and literal equality with that formula;
- smoothness on the entire closed strip and membership in the same common-chord chart
  on the buffered splice window;
- both complete outer chord paths and both boundary conditions on the entire
  compactified square;
- equality with the unchanged central map away from the splice and with the literal
  shifted autonomous map on the far tail, on both physical and compactified domains;
- exact coefficients and original tracks on the splice window;
- the original continuation equation off that window.

The globally defined continuous-map wrappers have a continuity guard. The complete
certificates prove raw continuity on the admitted ray, so their fallback
`w.map` branch is not being used to evade the literal splice construction.
The proof does not claim the preglue solves the equation on its splice window.

## Threshold quantifiers and finite-family restriction

The **compiled terminal contract is pointwise in the configuration**:

`∀ supplied matched native pair, ∃ R₀, complete original At certificate at R₀`.

The inherited At constructor then requires `4 ≤ R₀` and supplies the full
AtLength certificate for **every** `R ≥ R₀`. Separately, each new generic
existence theorem proves the stronger geometric bound `2*T + 4 ≤ R₀`.
The terminal predicate intentionally retains the original At contract.

The manuscript's Section 3.1 invokes finite zero-dimensional configurations and
breaking/gluing but states no separate universal preglue threshold before the
configuration. The original action begins with every configuration and includes
finiteness in its assumptions. If one uses a single threshold for that supplied
finite family, it follows by the following exact existing route:

1. Choose one threshold `R_e` from the proved pointwise constructor for each
   member of the supplied finite carrier.
2. Apply `JainFirst.Unconditional.ContinuationBreakingNonlinear.exists_le_of_finite`
   (`Core.lean`, lines 95–98), which proves a common upper bound for any real
   function on a finite type using `(Set.finite_range f).bddAbove`.
   Set the final threshold to `max 4 N`.
3. Apply the original
   `ContinuationBreakingPreglue.NegativeBreakingPreglueAt.mono` or
   `ContinuationBreakingPreglue.PositiveBreakingPreglueAt.mono`
   (`Main.lean`, lines 135 and 404) to the same configuration.

Those mono lemmas only restrict the original ray using transitivity of `≤`.
They retain the exact coordinate, component representatives, literal map and every
at-length clause. Mixed attaching ends use the corresponding lemma for each tag;
an empty finite carrier is harmless. The finite-bound helper has a Std3 guard in
`ContinuationBreakingNonlinear/Audit.lean`, lines 107–109; the two mono heads have
their original Std3 guards in `ContinuationBreakingPreglue/Audit.lean`, lines
412–414 and 524–526. The equivalent standard route is
`Filter.eventually_all` followed by `Filter.eventually_atTop`.

No new named homotopy-specific finite-family theorem is claimed in this contribution.
This is a direct consequence of existing finite-bound and mono theorems under the
original supplied finiteness hypothesis, with no new analytic premise or witness
selection. In particular, **no common threshold over the infinite carrier of every
arbitrary native pair is claimed**. Configuration finiteness itself remains the
separate original obligation.

## Dependency and manuscript conclusions

The actual compiled theorem works for every `c` and every matched native pair.
It specializes to the eventual common regular `c*`, positive-neck index-minus-one
continuation solution, and chosen index-one autonomous representative without
selecting or replacing any of them. Therefore parameter regularity is unnecessary
as an immediate prerequisite of this geometric constructor. Its existence and its
uses in corrections and counts remain separate.

Continuation end jets are likewise unnecessary as an immediate prerequisite here.
The original native `ContinuationStrip` and `Strip` carriers already contain
continuous compactified maps, full end identities and closed-strip smoothness.
The threshold construction uses those fields, straightened end convergence and
`eventually_spliceGood`; the coordinate comes from retained endpoint
transversality. No conversion of a weak solution into a different carrier, and no
weighted estimate for that solution, is assumed or asserted here. End-jet and
regularity actions remain required by their other consumers, including the next
residual-error and analytic gluing actions.

The parameter-data and retained cylindrical-witness attachment remain literal.
The accepted identity lemmas `translatedData_zero` and `lowerTrack_zero`
already supply the original zero-neck identity family; no further identity adapter
is missing. The entire manuscript source at main
`57900090806fc390bb84298dbe5ea437a659ea89` is byte-identical to the integrated
`58abe02` manuscript (SHA256
`63c5fdce4fa3d0c79533dab36b26072ad22fa229257c98acdb7dcdda53d7ab66`).
No manuscript amendment is indicated by this construction.

This closes the stated geometric preglue action after full receipt verification.
It does not close regular relative-parameter selection, finite configuration
selection, uniform residual estimates, the state-plus-homotopy-parameter correction,
native gluing coverage, the chain-homotopy count, or the overall Jain conjecture.

## Subsequent hosted receipt acceptance

The formerly pending receipt gate completed in
[receiver run 48514895467, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48514895467),
at receiver commit `cda7a7237376afe0c9ca91a9e97f84cacd612b05`.
The independently retrieved receiver artifact is `16390016158`. I read its
preserved `report.json` in full and verified its SHA256
`aaf6e04e0790c7a924046fb3421efe931f1a2ce7cf050c3138e9c31cac1a548e`.

That report binds the exact producer run, original artifact, immutable proof
reference, and all three source hashes reviewed above. It records successful
provider/source/import-receipt checks, the 18 fresh facets of the three owned roots,
and the exhaustive 76-declaration, 98-root audit. The complete exported-type,
definition-body and inherited-contract JSON hashes equal the original views I
already read:

- exported types:
  `e7c3b920a133bf23db5a96f0949ad5670c0088d19ee37172d1a53fadcd5731aa`;
- definition bodies:
  `1bb920df5beec429e1d21dd23644341691a3cf4c1254e96bb94509cba4941eda`;
- inherited contracts:
  `130dedb6a16f8646fe8569c8ac3d08de733524047ca5ddd29ae487d1f7bce954`.

The receipt verifies the current provider metadata, pinned donor, stable original
import-byte receipts and original fresh checks. Its stated boundary is preserved:
dependency binaries are not independently replayed by the receiver. The
coordination reviewer separately verified provider artifact identity and the
receiver execution. This completed hosted verification satisfies the pending gate
identified at the beginning of this historical review. The mathematical contract
acceptance stands, with the pointwise/finite-family distinction and remaining
analytic obligations stated above.
