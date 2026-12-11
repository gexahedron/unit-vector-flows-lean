# Independent review of the disc coverage reduction

Review base: `94a881902930039e96e6d5ed204459e23ccf530f`.
Target: `collar-coverage--disc-coverage`.
Reviewed against the complete original node and
`disc-coverage-review.md`, independently reading the source interfaces
listed below. No Lean compilation or new compiled application is claimed.

## Verdict

I accept retirement of this one application obligation, with the exact
proper-ray argument below. Its original normalized inverse, physical
jets, normalization and proper-ray constructions remain unfinished
suppliers. The full signed labelled-class premise must be inherited
verbatim by every surviving consumer. No new geometric estimate,
replacement datum, smaller weight, source norm, chosen face or correction
family is introduced.

The original review's initial sentence `theta(t) >= t` was too strong.
The accepted mathematical argument uses the proper-ray contract's
`reader_tends_to_infinity` and `reader_sequence_iff`; the implementation's
lower estimate is only `r < theta(r) + 1`. Also, the original old time
representing a raw point need not equal its chosen reader time. The
strict-tail argument below handles this without raw-curve injectivity.

## Original state and zero equation

For the same supplied normalized reading, the theorem
`trineWholeSquareClose_of_suppliedReading` in
`DiscCollarPreglueCloseness/PaperApplication.lean` gives whole-square
closeness to the literal retained preglue at the same fixed attaching
node and scales tending to zero. This is stronger than convergence on
the individual components and supplies the required control on the
insertion region and both tails.

`exists_joint_original_coordinates` in `DiscSliceCoordinates/Main.lean`
returns a state in the original measured region, with the literal map
equal to the normalized native strip and bounded-value norm at most a
fixed constant times that same whole-square distance. Its completed
source membership is a conclusion; source norm smallness is not a
premise. `exists_trine_smooth_inverse_fields` in
`DiscSliceCoordinates/Inverse.lean` gives a smooth field in
`U.radius / 2` with the same tube image. Both fields lie in the original
tube's full radius, since `U.radius < W.radius`.

`SpatialStripTube.tube_injective` is injectivity on that full original
ball. Applying it pointwise on the closed strip therefore identifies
the regional state's actual bounded value with the smooth inverse
field, not merely with another hypothetical representative. By
`SpatialStripTube.mem_core_of_fullBoundedValue_contDiffOn`, the same
state belongs to the same tube core. The original `core_eq`, `map_eq`
and `realized` fields then identify its native section, almost
everywhere, with the positive weight times the frame applied to the
original physical residual. The native strip equation makes this zero.
The `equation` definition in `RetainedNativeDiscMeasuredData.lean` is
the exact linear target equivalence applied to this section; hence the
original measured equation is zero as well.

This step does not use a theorem assuming that the preglue centre is a
solution. Its generally nonzero centre residual is preserved.

The unchanged `face-pregluing--disc-slice-inverse` contract identifies
the physical normalization's pullback with the original linear kernel
`K`. The supplied normalization is zero, so this same state belongs
to `K`. The measured-value absorption argument already reviewed in
`proof-reduction-abd9/additional-disc-uniqueness-review.md` applies with
the original restricted inverse and remainder. It bounds the source
norm by twice that inverse bound times the actual centre residual.
For the fixed finite assignment of attaching nodes this tends to zero
with the original scale. The state therefore enters the original
coherent correction's uniqueness ball and equals that same correction.
No assertion uniform over all unbounded nodes is used.

## Exact strict tails and both scale conventions

Write the raw curve as `c(t)` at physical scale
`epsilon0 / (t + 1)`, and retain the one proper ray `gamma`, its integer
cut times `times(n)`, and its reader `theta`. The required identity is

```
gamma '' (n, infinity) = c '' (times(n), infinity).
```

The direction needed for coverage is right to left. If the normalized
scale satisfies

```
epsilon < epsilon0 / (times(n) + 1),
```

then its old time `t = epsilon0 / epsilon - 1` is strictly greater than
`times(n)`. Its raw point thus belongs to the strict new tail. A
one-sided inclusion from new to old points would not suffice.

For a prescribed positive physical bound `eta` and any prescribed new
tail, first choose one integer `n` past that new tail and large enough
that

```
r > n  ->  epsilon0 / (theta(r) + 1) < eta.
```

Such an integer exists by `reader_tends_to_infinity`. Apply the preceding
raw coverage argument with physical bound
`min(eta, epsilon0 / (times(n) + 1))`. Every sufficiently late native
point is then represented by the same `gamma(r)` with `r > n`.
Consequently both its normalized physical representation and the
physical scale attached by the chosen collar reader are below `eta`.
This accounts for possible repetitions of the raw curve: equality of
raw values does not imply equality of their old times.

For a sequence of points already on this ray, injectivity of `gamma`
identifies every newly obtained tail parameter with its original
parameter. Coverage in every strict integer tail forces those original
parameters to tend to infinity. Conversely the retained reader sends
parameters tending to infinity to old times tending to infinity, so
the original physical scales tend to zero. These arguments preserve
the one chosen ray and use neither continuity of `theta` nor
injectivity of the raw physical scale.

## Full convergence and dependency accounting

The raw-to-face convergence application requires two separate original
inputs: all physical jets of the same corrected maps, and their full
signed boundary-labelled class equality with the stationary full-chord
strip plus the original face disc on its original side, node and mark.
Jets and finite energy do not establish that class equality. I checked
that this full premise is present in the baseline evidence of both
`collar-coverage--disc-physical-jets` and the target coverage node.
The reduction must retain the complete original text at surviving
consumers on the same common range; it must not replace it by
unlabelled homology, energy equality or a Maslov-number equality.

With these two inputs, the already accepted same-regional-zero raw
convergence theorem gives convergence of the chosen ray to the
designated face. The original interior charts, designated-limit
uniqueness and escape argument are retained for constructing that
ray in the same native class and full-index-two stratum.

The accounting authorized by this review is exactly one Open action
retired, no new action and no status promotion. All nine original
direct prerequisites must remain in the final consumer's ancestor
closure; the inverse, original remainder and centre-residual suppliers
remain through them. If a peer change retires the former immediate
consumer, inherit this deduction and its full class premise at the
resulting actual consumer. This review accepts the mathematical
dependency reduction, not a new end-to-end Lean compilation.
