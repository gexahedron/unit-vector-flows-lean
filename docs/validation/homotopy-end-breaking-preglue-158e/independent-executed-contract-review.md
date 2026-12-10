# Independent review of the executed original preglue contract

## Decision and scope

The actual elaborated mathematical contract passes independent semantic review for
`continuation-homotopies--end-breaking-preglue`. This review is by the coordination
reviewer, who did not author either mathematical proof root. It follows complete
readback from the successful producer's original fresh audit log, rather than a
source-only reconstruction or an earlier failed packet.

The separate hosted receipt verifier `48514895467/1` subsequently completed
successfully, and its complete authenticated output was independently read.
The mathematical and executed-evidence acceptance gates now pass. I approve
promoting this one original action to Proved while preserving the original
statement and assumptions, the proved source and dependency closure, and the two
precisely reviewed prerequisite-arrow removals. Repository integration and
blueprint generation remain separate operations; this review changes neither.

## Immutable evidence reviewed

- Repository: `gexahedron/unit-vector-flows-lean`; claim #234; PR #235.
- Successful producer: [run 48511475276, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48511475276).
- Producer source: `60d24de987276d04274800fdbd1a5b0e8ecc96b7`.
- Mathematical proof reference: `03e2ca015909fe867d0acea53cc67f34e4ad63a7`.
- Comparison base: `58abe02da7f225570adffc57046f083269e20a33`.
- Artifact: `16387877244`, named
  `homotopy-end-preglue-158e49-48511475276-1`, exactly 9,273,610 bytes.
- Provider ZIP SHA256:
  `848f0727405cac7cb1309d5f0a298968c45b83060e1dd8033a11bcfa52e054f1`.
- Inner archive SHA256:
  `3d53f6721b60d17eff0e73b1f5c427c96b1774f90f48629a4278b109f69f013a`.
- Original full fresh run directory: `runs/1796894712391325702`.
- Original fresh Audit log SHA256:
  `f66a81981130f277a3c7e51fecd19e57053cd62a93f4e9fb01f664c4a5998519`.

The ZIP digest was independently compared with provider metadata before readback.
All 55 inner manifest members were compared with their exact sizes and SHA256
digests. The preserved provider run metadata reports terminal success. The fresh
summary records all three original roots, the single original action, exit zero,
and `strict-roots-passed-review-required`; it expressly claims no mathematical
acceptance on its own.

| Proof root | SHA256 |
| --- | --- |
| `Generic.lean` | `3b6f2cd423bb551f543dcefa8145dcb538c8ae8c79f7838fe08af3d11dc3e488` |
| `Main.lean` | `61f49983c0d77abe830d67731d0c430496b3be3db20f0cfefc737c1e2ec0238e` |
| `Audit.lean` | `08aa196b4773ca8446a79ef8f7597dfd25e0c5d4470835e62192039425d44909` |

## Complete readback and original meaning

I read all 42 exported elaborated types, all 42 actual-origin definition bodies,
and all nine inherited contract types with all five inherited definition bodies.
The private definition bodies are generated notation/parser support; the
additional exported declarations are the exact-tail constructors/recursors,
generated proof auxiliaries, and a generated congruence theorem. Their full
readbacks do not introduce a new target assumption or redefine the original
physical maps.

The two Generic existential theorems retain the full original
`NegativeBreakingPreglueAt` and `PositiveBreakingPreglueAt` certificates. For a
fixed native matched pair and a tail parameter `T >= 0`, they produce
`R0 >= 2*T + 4`. The original `At` constructors require `4 <= R0` and the complete
corresponding `AtLength` proposition for every later `R >= R0`. The terminal
existential theorems require exact tails and a common-chord coordinate system;
they do not require the splice to be good or smooth as an unproved premise.
Those intermediate premises occur only in the supporting fixed-length lemmas
and are discharged by the existential proofs.

For both signs, the inherited `AtLength` constructor readback includes raw
compactified continuity, equality with the literal physical formula, smoothness
on the full closed strip, the buffered chart-neck conditions, both original
outer chord faces, both moving boundary conditions, exact agreement with the
two original pieces away from the neck, coefficient and boundary-track
equalities on the splice interval, and vanishing residual off the splice.

The original negative raw map compactifies
`C.negativeFormula w.map u.map R` using `compactStripShift R u.map` and the
unchanged `w.map`. The positive raw map compactifies
`C.positiveFormula w.map u.map R` using the unchanged `w.map` and
`compactStripShift (-R) u.map`. Thus only the autonomous strip is translated.
The inherited continuous-map definitions contain a fallback outside their
continuity locus. The actual `AtLength` certificates prove continuity of the raw
map for every admitted neck and identify the physical formula, so that fallback
does not replace the required preglue in the proved range.

The actual Main terminal theorem quantifies over the finite graph and incidence
data, the original trace-radius assumptions, the retained end witnesses, every
stage `s` with `edge` absent, both Boolean directions, the two opposite selected
comparison families at the same `retainedData hQ W p s b`, their parameters,
every `T >= 0`, and every relative parameter `c`. The empty stage is included by
the same statement. It concludes the original paper predicate directly. There
is no preglue, chart-existence, Fredholm-regularity, invertibility, or index
conclusion included as a new premise.

The complete body of `PaperHomotopyEndBreakingPreglues` is the original
`ContinuationBreakingPreglue.BreakingPreglues`, applied to the literal
`NativeRelativeContinuationMoving.translatedData`, its literal `lowerTrack`,
the fixed upper brane, the same retained autonomous member at both ends, and
the original starting track at both ends. The same constructed coordinate
family is used in the two conjuncts. The original `BreakingPreglues` body
quantifies over every native matched continuation/autonomous pair at each end
and concludes existence of the corresponding full original `At` certificate.

The actual coordinate definition applies the existing `movingCollarCoordinates`
to `paperEnd hQ`, the same retained data, its proved zero Hamiltonian, the same
stage and direction, and the proved initial-track equality. In particular,
`coordinates._proof_4` has exactly the product-form compatibility type;
`coordinates._proof_7` asserts zero Hamiltonian for the actual retained member;
and `coordinates._proof_11` is the actual initial lower-support equality.
Their full exported types contain neither synthetic `sorry` placeholders nor
a new geometric assumption.

## Original assumptions and dependency correction

The original archived action already takes a native continuation solution and
a native autonomous solution as its input configuration. Their compactified
continuous maps, end equalities, and smooth closed-strip representatives provide
the continuity used for chart entry. The stronger theorem works for every such
native matched pair and every parameter, so it specializes to the paper's fixed
selected relative parameter, its index-minus-one continuation member, and its
index-one autonomous translation representative without reselecting any datum.
The retained weight and the one physical phase are untouched; this constructor
does not establish their existence or analytic properties.

The neck threshold is pointwise in the matched configuration. For the finite
configuration carrier appearing in the original assumptions, one may take a
finite maximum of these thresholds; the theorem does not establish that
carrier's finiteness or a bound uniform over arbitrary infinite families.
The preglue is not claimed to solve the equation. Error estimates, inverse
bounds, correction, and gluing parametrization remain their own actions.

This executed contract supports the previously reviewed removal of precisely
the two immediate arrows from `continuation-analysis--parameter-regularity`
and `continuation-analysis--end-jets` to this construction node. Choosing a
regular parameter is unnecessary for a construction quantified over every
parameter, and quantitative end jets are unnecessary for chart entry from the
native compactified continuity already present. The parameter-data and retained
all-strip witness inputs remain. The regularity and end-jet actions and their
other consumers must be preserved. The mathematical statement and original
assumption text must remain unchanged.

## Exhaustive audit cross-check

The fresh actual-origin inventory contains 76 declarations: 29 in Generic and
47 in Main, including 34 private declarations and all 21 required public heads.
The complete audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
The 18,044 serialized expression nodes are reached from exactly 98 roots:
42 exported types, 42 owned definition bodies, nine inherited types, and five
inherited bodies.

As a separate local diagnostic, I executed only the unchanged receiver's pure
`verify_audit` function on the provider-hashed original fresh log. It passed
all name/origin/kind/count reconciliation, recursive axiom restrictions,
lossless expression-schema validation, full DAG reachability, and structural
terminal/predicate/original-certificate checks. No hosted identity variables
were set, and neither the hosted guard nor provider/source/strict-receipt
verification was bypassed or claimed. The subsequent complete hosted receiver
then passed those independent provider/source/strict-receipt checks as well.

The selected complete contract readback is 24,388 UTF8 bytes, SHA256
`358ee9b466883d9fe6049f8090f5ba8197c28817164de8ed1fc9c704e6fa7ccc`.
The complete exported-type JSON has SHA256
`e7c3b920a133bf23db5a96f0949ad5670c0088d19ee37172d1a53fadcd5731aa`;
the owned definition-body JSON has SHA256
`1bb920df5beec429e1d21dd23644341691a3cf4c1254e96bb94509cba4941eda`;
and the inherited-contract JSON has SHA256
`130dedb6a16f8646fe8569c8ac3d08de733524047ca5ddd29ae487d1f7bce954`.

No mathematical mismatch requiring a paper amendment was found. The original
action's claim that the parameter family was still an Open candidate is stale
progress text: the accepted parameter-data construction identifies the literal
family used by this theorem. Updating that progress text does not change the
paper's family or its configuration contract.

## Completed hosted receipt acceptance

The independent receiver ran at source
`cda7a7237376afe0c9ca91a9e97f84cacd612b05`:
[run 48514895467, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48514895467),
job `149042315048`. The provider reports terminal success for the original
push-triggered run and every step, including full receipt verification and
preservation of the complete original artifact.

The resulting artifact `16390016158`, named
`homotopy-end-preglue-review-158e49-48514895467-1`, has exactly 9,602,996 bytes
and provider ZIP SHA256
`8b86b5fcfc6b1574c5362f44e20b41289dba8c5e89d97dd67c581b34e543b9f9`.
I independently downloaded it, compared that digest, checked its ZIP members,
and read its complete receipt and required mathematical views. Its embedded
`original-artifact.zip` is byte-identical to the producer ZIP identified above.

The 30,385-byte `report.json` has SHA256
`aaf6e04e0790c7a924046fb3421efe931f1a2ce7cf050c3138e9c31cac1a548e`,
matching the original receiver job's printed receipt digest. Its exact status is
`evidence-verified-contract-review-required`. The independent mathematical
review in this note and `compiled-contract-review.md` supplies the additional
human interpretation of the original contract; the receiver itself does not
promote the action.

The report binds the literal producer run, attempt, source, artifact and original
proof reference listed above. It records receiver-source SHA256
`80de0acba347e380429e4a6b8dde10916f1e3bf7522c1022c6601e31049cc089`
and receiver-workflow SHA256
`e931cfda945ad42c9844f90bcc4baa6fcaccd0669ec65c4526f89fec548e4efd`,
the unchanged independently reviewed controls. It binds 10,818 project Lean
sources, with inventory SHA256
`75f3ec9b486cf5da277cfdad8eb94057e74fd1f740e0045b7aab913b1484a1b9`.
The original 55-member manifest has SHA256
`e0568d34bcd5b62dcf6d59b7e4230563cdfbd42c09685f139cd55048d3bbed52`.

All three fresh records have exit zero, status `passed`, stable inputs, exact
source hashes, the same pinned compiler, `-DwarningAsError=true`, `-j1`, and
`-M10000`. The compiler SHA256 is
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`;
the ABI key is `46bc52e7df9951794fac271d46a5013a`.

| Fresh root | Fresh compiler seconds | Recorded import hashes | Verified output facets |
| --- | ---: | ---: | ---: |
| Generic | 7.3394 | 71 | 6 |
| Main | 10.1756 | 51 | 6 |
| Audit | 5.5307 | 24 | 6 |

The six facets are `.ilean`, `.ir`, `.ir.sig`, `.olean`,
`.olean.private`, and `.olean.server`. Every output digest is bound to the
packet. Main imports all six freshly produced Generic facets; Audit imports all
six freshly produced facets of both Generic and Main. The receiver reconciles
109 project import hash bindings and 37 external import hash bindings with the
original stable-input records and a 39,429-entry inherited inventory that excludes
the owned roots.

The receiver rechecked current provider metadata for the pinned full donor
`48169698680/1`, artifact `16223281123`, source
`8dff0128950400292d98f16e584be93e058ac31e`. Its provenance reports 101,476
restored files. The reviewed current Lake recipe and stable original import-byte
receipts admit those dependencies. The scoped packet omits inherited dependency
binaries, so neither the receiver nor this review claims an independent replay
of their compiler bodies.

All complete exported-type, definition-body, inherited-contract and origin
JSONs are byte-identical to the previously reviewed files, with the hashes
listed above. The hosted selected view is 24,391 UTF8 bytes, SHA256
`90cd74f3d686b6a68c48008ccd61acff20dc433aa720e8333d862880485c72d6`.
All eleven Lean blocks in that view exactly equal the corresponding strings in
those authenticated JSON files. Its three-byte size difference from the earlier
local selected view concerns presentation only, not a type or definition body.

The exhaustive actual-origin counts, Std3 axiom union, complete body/type
coverage, all 18,044 expression nodes and all 98 expression roots match the
independently reviewed original audit. There is no outstanding compilation,
receipt-integrity, or original-contract acceptance gap for this construction.
The earlier four failed producer attempts remain diagnostic and are not used
as successful evidence.
