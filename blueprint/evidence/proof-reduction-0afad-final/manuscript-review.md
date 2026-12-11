# Independent manuscript and terminology review

Reviewer: `external_reuse`. Baseline:
`3457495a14692575cef443df1410c23c4cba1e09`.
Scope: the current changes to
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, their surrounding
mathematical arguments, and a manuscript-wide scan for unexplained library
terminology. This is a mathematical/source review, not a new Lean build or
a claim that the remaining analytic constructions are formalized.

## Mathematical findings

### The complete local boundary count

The local square calculation must distinguish a compactification in one
relative class from its complete finite boundary carrier. The revised text
now explicitly collects the complete finite set of boundary configurations
at fixed full chords and retains the class of each configuration. Classwise
evenness can therefore be evaluated on this finite carrier without an
uncontrolled sum over all relative classes.

The broken-strip sum has the correct matrix convention: rows are outputs,
columns are inputs, and the factor from `z` to `y` multiplies the factor
from `x` to `z`. Each inner sum is over the entire rigid translation quotient.
The stationary-strip term is absent off the diagonal. On the diagonal the
two boundary choices retain the entire marked Maslov-two evaluation fibres,
with the original multiplicities and character restrictions. This gives
the curved identity

`D^2 = (m_0(L_triangle) + m_0(T_lambda)) id`.

Characteristic two and the already established local potential calculation
give square zero for the stated local pair. No all-arity compactification,
new representative selection, or square-zero identity for the comparison
operators is inferred. The remaining collar, gluing and class-attachment
suppliers remain necessary.

### Fixed-continuation index alternatives and isolation

The new finite-index argument applies to a fixed selected continuation
equation. Its central state derivative is regular and has nonnegative
index. Every nonstationary autonomous end contributes positive integer
index because its original translation vector is a nonzero kernel vector.
The original bubble-exclusion and full geometric-class/index identities
remain prerequisites. After omitting redundant stationary levels, the
integer sum gives exactly the stated index-zero and index-one alternatives.

For the index-one autonomous component, the regular translation slice has
index zero and its local zero set is isolated. The passage does not change
the positive weight or infer regularity of an unselected seed datum. It
also does not claim that a finite integer argument proves vanishing energy
on a separating neck. The final sentence leaves that work with compactness.

### Continuity of the selected physical maps

The common smooth tube formula is chosen before the corrections, with one
radius for the compact set of actual geometric features. This is the
canonical uniform-frame choice reviewed in `native-continuity-review.md`;
it is not a continuity assertion for arbitrary per-neck tube choices.

The original source identifications act on the original weighted space.
The source-coordinate argument gives continuity of the same selected zero;
the actual value reader and compactification give continuity in the uniform
norm of its continuous coordinate representative. Continuous centre/frame
features and the smooth fixed readout then give continuity of the physical
maps on the whole compactified square. The common exact end regions of the
shear clock justify inclusion of the complete chord faces.

The statement is continuity into the uniform topology on map space, not
uniform continuity over the entire unbounded neck ray. End-breaking source
identifications act trivially on the real displacement coordinate, so the
argument yields the pair `(tau_R, g_R)` with its actual parameter. The
nonzero centre residual remains part of the coordinate equation.

The source isomorphisms have now been renamed `G_R`; the physical maps retain
the name `g_R`. This removes the incompatible reuse of `g_R` for a Banach
space isomorphism and a strip map in adjacent paragraphs.

### Phase normalization on the original sequence

The compactly supported phase and uniform convergence on compact end windows
give uniform convergence of the shift-dependent phase functions on each
small closed shift interval. A derivative equal to one at the reference
strip gives opposite signs at sufficiently small negative and positive
shifts. Applying the intermediate value theorem on successively smaller
intervals with their eventual sign bounds gives shifts `b_k -> 0` on the
original sequence, after a finite prefix. It does not require a subsequence
or a new autonomous representative.

The signed escaping centres give
`R_k = abs(a_k + b_k) -> infinity` and
`R_k - abs(a_k) -> 0`. Their signs are eventually those of the prescribed
attaching end. The text correctly limits exact phase zero and all subsequent
closeness/coordinate conclusions to a sufficiently late tail. It asserts no
phase normalization for arbitrary early elements. The continuation component
is unshifted, and `sigma_k = tau_k - tau0` is unchanged.

### Quantitative converse gluing and every collar tail

The proof uses the coordinate theorem's continuous-value bound, not an
inference of small weighted Sobolev norm from small uniform distance of
maps. The uniqueness estimate is the original separate estimate for
regional zeros with small continuous coordinate values. For end breaking
the actual displacement is small as well, and joint uniqueness identifies
both variables with the same correction.

The inverse shear makes the represented map smooth in the original
sigma-zero tube. Its coordinate representative is therefore smooth; the
relative shear leaves the source coordinates unchanged. The full coordinate
residual at the actual `sigma_k`, including its generally nonzero centre
offset, is the weighted framed residual of the native solution, hence zero.
There is no assumption that the preglued centre is a solution or that the
inverse-sheared map solves the sigma-zero equation.

For each fixed old physical tail bound, failure of neighbourhood coverage
would put the face in the closure of the unbroken points outside that tail.
The already required metrizable topology gives a sequence of such points,
contradicting exact reconstruction at diverging original necks. The proof
therefore gives coverage for every old tail. The original full forward
convergence supplies the converse neighbourhood implication. Exact cofinality
of the chosen ray transfers both directions to each new collar tail.
No arbitrary raw preimage is assumed to diverge, no regularity of the
old-time selector is required, and no new topology is introduced.

## A genuine sign correction identified in the existing end shear

The earlier conventions in the manuscript are

`d(x) = sigma1(x) - sigma0(x)` and
`sigma_r(x) = sigma0(x) + r*d(x)`.

Accordingly a point on the lower graph at `tau0` must be carried to the
lower graph at `tau0 + sigma` by

`y -> y + (1-t)*(rho_(tau0+sigma)(s)-rho_tau0(s))*(sigma1(x)-sigma0(x))`.

The previous end-breaking display had the last difference reversed. At
`t = 0`, that old display gives coefficient
`2*rho_tau0 - rho_(tau0+sigma)` instead of `rho_(tau0+sigma)`, so it does
not have the stated lower-boundary transport in the paper's conventions.
The coordinator has corrected the display to `sigma1 - sigma0`. Direct
boundary substitution now gives

`sigma0 + rho_tau0*d + (rho_(tau0+sigma)-rho_tau0)*d`
`= sigma0 + rho_(tau0+sigma)*d`.

Thus the lower graph is exactly the required new lower graph. At `t = 1`
the added term vanishes. The two clocks agree on the prescribed common
end regions, so both full chord paths are fixed. Subtracting the same
term gives the inverse. The source variables and the sphere factors are
unchanged.

This correction concerns the explicit displayed relative shear, not the
Hamiltonian convention. The latter is consistently
`iota_(X_H) omega = -dH`: the earlier shear `(x,y) -> (x,y+r*d(x))` is indeed
generated by the primitive with derivative `d(x)`. In the Lean source the
incoming-minus-outgoing profile convention is accompanied by its direction-
dependent clock. The manuscript's already defined `rho` must be used with
its own displayed profile convention. Fixing this sign is not counted as an
additional retired obligation.

## Terminology audit of the whole manuscript

The scan covered `native`, `retained`, `readout`, `raw`, `packet`,
`source gauge`, `readback`, `carrier`, `adapter`, `interface`, `certificate`,
`producer`, `consumer`, `witness`, `realization`, `smooth core` and nearby
compound terminology. The current text has no unexplained use of those
library-specific nouns. Ordinary verbal uses of “retained” (a chosen
complex structure or normalization is retained) are unproblematic.

The review requested the following concrete replacements or definitions:

| Wording | Revision or reason |
| --- | --- |
| “positive boundary configurations” | “broken-strip boundary configurations”; positivity here is a constructor tag, not an orientation convention. |
| “two boundary tags” | “two choices of boundary component”; their distinction and complete multiplicities remain. |
| `value(y_k)` | Name the continuous coordinate representative `zeta_k` and use its uniform norm. |
| “smooth core” | State that the coordinate representative is smooth on the closed strip and is unchanged by the relative shear. |
| “retained metrizable topology” | “chosen metrizable topology”; the same topology is still required. |
| “chain-index identity” | “additivity of the Fredholm index”. |
| “Boundary injectivity in the source square” | Refer explicitly to the vanishing of relative second homology in that square, already proved in the preceding paragraph. |
| “restored residual” | The weighted residual in the given coordinates, including its centre value; this preserves the essential offset distinction without making a library term necessary. |
| “small-value uniqueness” | Explicitly state that the estimate concerns regional zeros with sufficiently small continuous coordinate values, distinct from the earlier Newton-ball estimate. |

These changes are present in the reviewed source. At the coordinator's
request, this reviewer also replaced the three uses of “gauge” for the
explicitly specified domain translations and rescalings in the root/disc
compactness paragraph. They now read “compatible domain
reparametrizations”, “root coordinates” and “rescaled disc coordinates”.
Only those three terminology changes, with line wrapping, were made by
this reviewer; the mathematical formulas and convergence claims are
unchanged.

The intentionally introduced terms “weighted Lagrangian”, “closed labelled
class”, “phase slice”, “cofinal”, and “kernel-image condition” are defined
before use and correspond to precise formulas or constructions. They should
not be replaced by terms with different mathematical content. The manuscript
also explains that the Hamiltonian chords are parametrized paths, its row/
column convention, the mod-two counts and the distinction between state
index and parameterized dimension. These conventions remain consistent.

The primary-source convention and bibliography audit is recorded separately
in `external-review.md`. The Hamiltonian sign and input/output choice are
explicit, so no change of convention is needed. Retain `FHS95` and 1995;
the differing year on one author page and its unrelated Lemma 6.5 erratum
do not justify changing the present Sections 4--5 citations.

## Abstract

The abstract remains concise (about 150 words, depending on how formulas
are counted) and faithful to the argument. It states the graph theorem,
the sphere-product Lagrangian encoding, circulation weights, the local
four-generator calculation, the edge replacement and the kernel-image
transport, followed by the algebraic-coordinate consequence.

It correctly confines the square-zero calculation to the local vertex
factor. The later continuation/homotopy identities transport the failure
of the kernel-image inclusion without requiring every comparison operator
to square to zero. The potential calculation and classwise boundary count
are applied at the same circulation weights. The abstract makes no claim
of a complete Lean formalization. No further expansion is needed.

## Review status

The mathematical reductions and the revised source are accepted. The
explicit shear sign correction and all terminology/scope corrections in
the table above were verified before the final three terminology edits.
The final reviewed source, including those edits, has SHA-256
`34ceba2d263a20e4005ca35cb354025e25a782ad561f73e370dd0f691c5fbcae`.
The sign correction fixes an existing error and is not an eleventh
retirement. PDF inspection will be recorded separately in `pdf-review.md`
after the coordinating reviewer completes the build.
