# Independent review of the compiled geometric phase-normalization contract

Reviewer: `paper_audit`, 10 December 2026.

**Verdict: PASS for the exact 17 exported types and three expanded definition
bodies in the four geometric modules.** The reviewer did not author `Domain`,
`ReferenceDerivative`, `ReferenceIntegral` or `Native`. The generic three modules
were authored by this reviewer and are excluded from this independent verdict;
their separate review belongs to `claims_audit`.

This review uses the actual fresh strict compiler transcript and matching source
snapshots. It supersedes the pending compiled-contract qualification in the earlier
[source review](paper-contract-review.md) for these four modules. Aggregate
publication acceptance and the status of the two original geometric prerequisites
remain separate.

## Exact executable evidence

The successful producer is [run 48483137875](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48483137875),
attempt 1, job `148935403610`. Its branch head is
`e94b1060a25f02977f00693383b10668372a151a`; the executed GitHub merge commit is
`26fe60ff368a9e74aee99d9a1f792a3911d12bb2`. These are recorded separately.

The raw strict `AuditScan.log` is 84,922 bytes with SHA256
`16c5f34ffcff157e0737b4f3f223be6e7a3bf09e65d4dc08716801af38186b7b`.
The strict-results JSON has SHA256
`31650390619ea0ff2c26bbf375a7c8f48aaf460b014ef66a3aab5390beabbe21`.
The original provider artifact is `16372695988`, 9,619,207 bytes, SHA256
`6949f9de9ce3b0faf5d0bbc706ab98c575d96e1ce52861ddaf514bdf4a734680`.

The reviewer rehashed that transcript and artifact, compared each geometric source
snapshot with its strict source receipt, the exact producer head and the current
source, and checked that the audit loaded all six strict output facets of each
geometric module. All nine strict records report success, exit zero, stable inputs
and warnings treated as errors. The separately executed packet verifier checks the
complete 98-file packet, source/configuration/controller identity and all 54 owned
outputs. Its source SHA256 is
`6dd621cebd32600c5cebf47f03cfc56d91af66acc2d14ae9f28d5c4bde2e31cb`.

The [machine-readable review](compiled-geometric-review.json) retains every full
reviewed type and body, their decimal Lean fingerprints as strings, SHA256 hashes
of the rendered text, exact source hashes, raw evidence paths and the source-to-audit
output bindings. Lean fingerprints are supplemental identifiers; the raw transcript
and source/receipt bindings supply the cryptographic identities.

## What the actual compiled types say

### Original phase domain, scalar and physical map

The three expanded bodies in `Domain` have the intended literal meanings.
`referenceDomain` requires the supplied inverse chart to be defined at
`(z-(a0,0),m z)` for each point of the original cutoff support.
`referencePhase` integrates the original cutoff times the original fixed covector
of the inverse chart's fibre coordinate. The measure is volume restricted to the
open strip, with the integral then restricted to the original cutoff support.
Both restrictions are present in the compiled body. `physicalReadback` has
`stripMap m` as its actual function; no substitute physical map is introduced.

`referenceDomain_isOpen` assumes compact support. `referencePhase_continuousOn`
assumes the cutoff is continuous and compactly supported and uses the supplied
smooth chart. `physicalProfile_tendsto_of_compact_windows` assumes precisely uniform
convergence on compact subsets of the closed strip at the supplied centres. Its
conclusion is compact-open convergence of the physical readbacks shifted by `-a_n`.
There is no extra whole-square uniform-convergence premise.

### Derivative in the same original chart

The four `ReferenceDerivative` types retain the actual `SpatialStripTube`, its
frame and a `PartialDiffeomorph` with exactly the original source and tube graph.
The zero-frame equality uses the supplied tube. The inverse fibre derivative is
that tube's original frame. The positive-translation derivative keeps the chart
source coordinate `z-(a0,0)` fixed and evaluates the original strip at `z+(t,0)`.
Its derivative is the original frame applied to the original longitudinal tangent.
The integrand theorem applies the same scalar cutoff and covector to that derivative.
No replacement chart, freely specified derivative or alternate frame appears in
these types.

### The normalized phase derivative is proved

`reference_phase_centre` derives original-domain membership and phase zero from
the exact source/graph and centre equality. `reference_phase_hasDerivAt` assumes the
original smooth compact interior test and its normalized integral. It concludes
that the original physical phase has derivative one at zero under positive physical
translation. The derivative-one assertion is a conclusion, not an additional
assumption passed to the native theorem.

### Native normalization on the same sequence

All five `Native` types explicitly bind the same argument sequence:
`S, beta, hBeta, hCompact, hInterior, ell, C, hSource, hGraph, u, a0, hCentre, hNorm`.
The dependent chart source and graph equalities refer to that same chart `C`.
The normalized integral is unchanged. The earlier binder repair has not introduced
an independent chart, hidden phase hypothesis or reordered geometric data.

`exists_reference_small_returns` adds only convergence of the supplied sequence
to the original physical representative. It constructs shifts tending to zero and
eventual original-domain membership and exact phase zero. The native types contain
no assumed roots, normalized sequence, continuous return selector or phase derivative.

The negative and positive neck theorems consume the original `CompactReading` and
centres tending to negative or positive infinity. Their conclusions contain necks
tending to positive infinity, error `R_n-|a_n|` tending to zero, eventual positivity,
eventual membership in the same phase domain, exact phase zero on the same signed
readback, and convergence to the same autonomous map.

The two final native consumers use actual `ContinuationStrip` sequences with the
original continuation datum, boundary tracks and complete endpoints. The original
`SmoothReading` supplies the end values; the central `SmoothReading` at centre zero
is returned literally on the same sequence. No subsequence, representative change
or translation of the central continuation map occurs in these outputs.

## Application to the original supplied phase

The reviewer re-read the actual main `OriginalReferencePhase` record and phase
bodies, and checked their source identities against latest main
`7dc2df90075fd297673899d85bc28714c3cb6067`. `ReferencePhase.lean` and
`PaperPhaseContract.lean` remain identical to the already reviewed primary phase
candidate `22ae26adfe77c13985f3ca9af270aec517201d19`.

For the original `D : OriginalReferencePhase u S a0`, the compiled hypotheses are
supplied as follows:

| Compiled input | Same original field |
| --- | --- |
| `beta`, `ell` | `D.test.cutoff`, `D.test.covector` |
| Smoothness, compact support, interior support | `D.test.smooth`, `D.test.compact`, `D.test.interior` |
| Chart `C` | `D.chart` |
| Exact chart source and graph | `D.chart_source`, `D.chart_graph` after expanding `augmentedTube` |
| Centre equality on the support | `fun z hz => D.centre_tube (D.test_support hz)` |
| Integral normalization | `D.normalized` verbatim |
| Original strip, tube, offset and weight | The same `u`, `S`, `a0` and tube parameter `delta` |

The raw compiled domain is the original `D.domain`. The raw compiled scalar is
`D.phase` after evaluating its identity fibre alignment. In particular, no fresh
cutoff or covector is selected when applying normalization.

Each of the nine original paper constructors supplies this same reference-record
interface. The compiled result here is the universal theorem on its literal fields.
This review accepts that field correspondence; it does not claim an additional
compiled adapter importing `OriginalReferencePhase` or a separately compiled
nine-constructor eliminator. The source theorem is stronger than the index-one
special case because the local normalization argument does not need the index.

## Signs, tail quantifier and scope

With `physicalTranslate q m(z)=m(z-(q,0))`, original convergence at centres `a_n`
uses the shift `-a_n`. The constructed small return shifts are `q_n -> 0`.

| End | Neck | Literal normalized readback | Eventual error |
| --- | --- | --- | --- |
| Negative | `R_n=q_n-a_n` | `v_n(s-R_n,t)` | `R_n-|a_n|=q_n` |
| Positive | `R_n=a_n-q_n` | `v_n(s+R_n,t)` | `R_n-|a_n|=-q_n` |

The actual types correctly use an eventual quantifier for positivity, phase-domain
membership and phase zero. An arbitrary finite prefix is not controlled by local
convergence. The action statement should make this tail quantifier explicit; the
manuscript's local-neighbourhood argument needs no modification.

The result discharges phase normalization from the two original inputs:
`breaking-phase-slice` and `index-one-broken-convergence`. Their production remains
separate. This verdict does not prove a continuous or unique selector for every
nearby map, all adjusted-centre smooth jets, weighted-coordinate or preglue
closeness, a gluing collar, compactification or the full Jain conjecture.

## Exhaustive audit scope

The actual compiler audit covers seven implementation owners, 82 declarations,
43 private declarations, 39 exported declarations, 32 required public heads and
five required definition bodies. Its recursive axiom set is exactly `propext`,
`Classical.choice` and `Quot.sound`. Every actual-origin row was checked for the
absence of unsafe/partial declarations and new axioms. The four geometric owners
contain 58 audited declarations, including 35 private declarations. The 17 reviewed
public types match their origin/visibility/fingerprint rows, and all three required
geometric bodies are complete.

The following fingerprint inventory is copied from the actual strict records.
Full expressions are retained in the JSON review and original transcript.

| Exported declaration | Lean type fingerprint |
| --- | --- |
| `referenceDomain` | `1971914625` |
| `referencePhase` | `3957511633` |
| `referenceDomain_isOpen` | `1566980689` |
| `referencePhase_continuousOn` | `3760423480` |
| `physicalReadback` | `3882809178` |
| `physicalProfile_tendsto_of_compact_windows` | `3416173075` |
| `reference_frame_zero` | `384160242` |
| `reference_inverse_fibre_hasMFDerivAt` | `1493159023` |
| `reference_inverse_shift_hasDerivAt` | `3386110010` |
| `reference_phase_integrand_hasDerivAt` | `783281835` |
| `reference_phase_centre` | `2230378087` |
| `reference_phase_hasDerivAt` | `4181644876` |
| `exists_reference_small_returns` | `928464780` |
| `exists_reference_negative_necks` | `1422354663` |
| `exists_reference_positive_necks` | `3564246262` |
| `native_negative_phase_normalization` | `4078648928` |
| `native_positive_phase_normalization` | `919172159` |

| Expanded definition | Lean body fingerprint |
| --- | --- |
| `referenceDomain` | `3881079622` |
| `referencePhase` | `1872685349` |
| `physicalReadback` | `2606527452` |
