# Composition pregluing: prose and notation review

Reviewer: `mathematical_review`, 11 December 2026.

The proposed insertion is in `composition-preglue-paragraph.tex`. It replaces
only the opening paragraph headed “The corrected composition strips,” through
the first conclusion that the preglued map has a square-integrable longitudinal
derivative. The existing correction, finite-energy and class/index arguments
then continue unchanged. This is a draft separate from the active manuscript.

The notation agrees with `StripGluingPreglue.chartPreglue`: the first component
is read at `s + tau`, the second at `s - tau`, and the decreasing cutoff weighs
the first on the left. The two coefficients are beta(s) and beta(-s), exactly
as in the existing definition. The proof does not assert an unused identity
that their sum is one; smallness of both coordinate values is enough to keep
the combination in a chart ball.

The constant matching chord is written `z(t) = z_*`, distinguishing its full
path from its intersection point. The chart is a smooth chart simultaneously
flattening the two transverse boundary conditions; no stronger symplectic or
Darboux-chart assertion is needed. The draft uses “pregluing,” “preglued map,”
“cutoff,” “boundary conditions,” “chart image,” and “seams,” all conventional
terms for this construction. It introduces no implementation vocabulary into
the mathematical narrative.

A threshold of tau at least three, rather than the minimum two needed on the
actual interpolation band, places the entire buffered band [-2,2] in the
original fixed-middle interval [1-tau,tau]. This makes both the seam smoothness
and the boundary argument use one neighborhood. It is only an increase of the
already permitted threshold. Uniformity over the finite composition carrier is
obtained by taking a maximum of its individual thresholds.

The construction leaves the original component representatives, outer full
chords, selected relative parameter and weight unchanged. It introduces no
translation quotient or phase normalization. It gives the actual smooth
preglued maps and their boundary/end conditions; it does not assert a residual
estimate, a uniform inverse, small-value uniqueness, correction class addition
or actual index attachment. Those subsequent analytic arguments remain.

The existing manuscript already cites Salamon's gluing discussion at the start
of “Correction by contraction.” The explicit construction here is sufficiently
specified and needs no broad additional citation merely for the words
“pregluing” or “cutoff.” The parent's primary-source terminology search is
consistent with this convention.

One notation issue elsewhere in the surrounding manuscript is inherited: both
T and tau denote the neck in adjacent paragraphs. Their local definitions are
unambiguous, so this insertion consistently uses tau, matching the corrected
maps and the active composition contracts. Renaming every earlier neck symbol
would create unrelated churn without mathematical benefit.
