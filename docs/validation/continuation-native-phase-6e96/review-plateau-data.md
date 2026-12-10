# Independent source review: retained native plateau data

Reviewer: `native_review`, independently of the author of `PlateauData.lean`.
Date: 10 December 2026.
Verdict: **PASS for the four stated mathematical implications.** This is a
source and original-data review; it does not certify Lean elaboration, a
fresh kernel check, or the completed action.

## Exact reviewed source

Implementation:
`JainFirst/Unconditional/ContinuationBreakingSlicedInverse/PlateauData.lean`.
SHA-256:
`bc60a7824a8a13d16acca6243d7a333a585ae985a1e2f1c00c059ba73890e9b9`.
The file was committed in `876c3970` and is unchanged at reviewed local HEAD
`663d9fe4fb59b9fece9033ef264710a639aed758`.

The exact dependency statements checked were:

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationBreakingPreglue/Main.lean` | `a46506114bff6039acdacbc66171f666ef42318f1476d8f2ff4fd77467a327a2` |
| `JainFirst/Unconditional/ContinuationBreakingPreglue/Coordinates.lean` | `9debf48f424b06a9e4fa6f86aacf8ba475105ab839ceda8325ddc856fce33b93` |
| `JainFirst/Pairwise/HamiltonianImageContinuationEndWindows.lean` | `5bd37799159e2fd1c25d5e50315116614699da3f10fa329e5d4d588984b967b9` |

The first supplies the literal `NegativeBreakingPreglueAt` and
`PositiveBreakingPreglueAt` certificates and their `at_length` fields. The
second supplies `exactOnStripData_mono`. The third defines
`ContinuationData.ExactOnStripData`: equality of the actual Hamiltonian and
complex-structure endomorphism at **every** transverse time and target
point, at each source position in the asserted interval.

## The native deduction

`negative_retained_collar_data` has one substantive premise, the already
retained certificate `h : NegativeBreakingPreglueAt C w u start`. It proves

\[
 K.\operatorname{ExactOnStripData}(P,(-\infty,-start/2+1])
\]

and the original lower and upper track identities throughout that same
half-line. In particular, its conclusion is equality of the datum, not
merely equality of residuals along a selected map.

For a given `s ≤ -start/2+1`, the private coverage lemma uses
`R = max start (-2*s)`. The hypothesis gives `start ≤ -2*s+2`, so

\[
 start\le R,\qquad -2s\le R\le -2s+2.
\]

Consequently `-R/2-1 ≤ s ≤ -R/2+1`; both endpoints are included. The
certificate `(h.at_length R hR).splice_exact` therefore provides both
coefficient equalities at this `s`, with their full `∀ t x` quantifiers.
Its `splice_tracks` provides `s ≤ 0` and the two original track identities.
Every use is a projection of a certificate for this same fixed `K`, `P`,
`C`, `w`, and `u`.

`positive_retained_collar_data` is the corresponding implication on
`[start/2-1,∞)`. Its private coverage lemma chooses
`R = max start (2*s)` and obtains `2*s ≤ R ≤ 2*s+2`, placing `s` in
`[R/2-1,R/2+1]`. The same retained positive `splice_exact` and
`splice_tracks` return the original datum, both tracks, and `1 ≤ s`.

These arithmetic choices select an index in an already retained all-neck
certificate. They do not replace the preglue at the target neck, select a
new family, or change a frame, phase, datum, trace plane, or weight. The
proof does not introduce an additional exact-collar premise.

## Exterior and centre readbacks

For every original `R ≥ start`, the final two theorems restrict the proved
half-collar and append the literal `beyond` and `central` projections of
`h.at_length R hR`:

| Head | Exterior exact-data region | Original endpoint map | Unchanged continuation map |
| --- | --- | --- | --- |
| `negative_retained_preglue_plateau` | `s ≤ -R/2-1` | `u(s+R,t)` on the exterior | `w(s,t)` for `-R/2+1 ≤ s` |
| `positive_retained_preglue_plateau` | `R/2+1 ≤ s` | `u(s-R,t)` on the exterior | `w(s,t)` for `s ≤ R/2-1` |

The interval inclusions follow directly from `start ≤ R`. The original
stored threshold is sufficient; no enlarged threshold is hidden. Both
map assertions hold on the original closed strip. The signs agree with
the actual `negativeBreakingPreglue` and `positiveBreakingPreglue`
certificates, including the absence of any shift of `w`.

An existing retained frame family supplies `T.preglue_at`; its
`FramedSectionAt.centre_map` identifies its zero-state map with this same
literal preglue. Thus the theorem can be applied to that family without
selecting replacement frames. The file itself remains independent of the
frame construction and imports only `ContinuationBreakingPreglue.Main`.

## Audit coverage and acceptance boundary

The implementation contains four public theorems and two private
arithmetic lemmas. It introduces no public definition, structure, axiom,
or admitted proof. The updated manifest lists `PlateauData` among six
implementation roots. `PhaseAuditScan.lean` lists all four exact public
heads with their implementation origin; its actual-origin enumeration is
also responsible for auditing the two private helpers. The audited source
file had SHA-256
`ae708f60850049a7f5b58ea4528aff3d20f31c803800058afcceb3a23f99e771`
at this review. This confirms the intended source coverage, not a completed
audit execution.

The result removes a genuine native coefficient-data obligation from the
subsequent plateau comparison. It does not construct the completed
operator conjugacy, identify component kernels or Fredholm indices, build
cut/patch maps, prove either commutator estimate, or produce the original
sliced inverse. The raw first-jet comparison still needs the original
vertical frames and their derivatives, the Hamiltonian derivative, and
the correct source and target transports. Boundary points of a closed
plateau should not be treated as giving an open tube germ without a
separate neighbourhood or almost-everywhere argument.

No mathematical mismatch with the original retained preglue contract was
found. Nothing in this deduction requires a manuscript change. The full
action `continuation-maps--breaking-sliced-inverse` remains Open pending
its remaining native constructions and the repository's validation gates.
