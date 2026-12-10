# Continuation one-phase inverse: proved operator construction

## Scope

This contribution supplies the quantitative operator argument for
`continuation-maps--breaking-sliced-inverse`, tracked by issue 210 and PR 211.
It does not close that original native action. The statements preserve every
displayed source space, target, operator, physical phase and norm. They add no
axioms and change no existing proof or blueprint record.

The ordinary-stage construction has two autonomous translation directions.
A continuation breaking has one autonomous direction and a regular index-zero
continuation component. The new argument permits any finite number of local
patches, with one local kernel of dimension at most one and all remaining
local kernels of dimension zero. An invertible middle patch can therefore be
included without changing the construction.

## Main result

`exists_onePhaseInverse_of_component_cuts` constructs the inverse of the full
operator `D` on the kernel of the supplied physical phase. Its inputs are
component operators and component right inverses, two exact cut/patch
partitions, quantitative forward and reverse commutator bounds, and an
approximate physical translation column.

In detail, if `J_i` is a right inverse of the local operator `D_i`, the actual
approximate inverse is

\[
S=\sum_i p_iJ_ic_i.
\]

The target partition gives its exact defect. Small forward commutators allow
the existing Neumann-series theorem to correct `S` to a true right inverse.
Independently, correcting each source cut by its local right inverse embeds
`ker D` into the product of the local kernels. The source partition and the
small reverse commutators prove that this map is injective. This derives the
full kernel's finite dimensionality and its dimension bound one.

The approximate column is then projected into `ker D` and its phase response
is corrected. The resulting inverse `Q` satisfies

\[
DQ=I,\qquad \operatorname{range}Q=\ker\ell,
\qquad \dim\ker D=1.
\]

The restriction of `D` to the original slice is injective, and the augmented
operator `(D, ell)` is invertible. If `A` bounds the approximate splice, `B`
bounds the normalized phase, and `C` bounds its approximate column, the
constructed sliced inverse obeys

\[
\|Q\|\leq \bigl(1+2(C+2A)B\bigr)(2A).
\]

The full operator's right inverse, Fredholm index, kernel bound and slice
injectivity are not assumptions of this component-cut theorem. Its geometric
commutator and column estimates are explicit hypotheses.

## Normalization and uniformity

The original source weight is centred at the original longitudinal origin.
Consequently, a compact physical phase transported down a long neck may need
normalization. `ker_smul_phase` proves exact equality of the original and
normalized kernels for any nonzero scalar. The inverse bound is on that
unchanged slice; no uniform bound is claimed for the inverse of the unscaled
augmented operator.

`exists_uniform_onePhaseInverse` converts uniform error functions tending to
zero into one inverse bound and one later neck. Both source and target can
depend on the member and neck, so no artificial common completion is selected.
`exists_common_onePhaseInverse_of_finite` takes finite maxima over the original
carrier, preserving each member's operators and phase. Finiteness of the actual
geometric carrier remains an input, rather than a replacement by a finite sample.

## Source map

| Module | Proved content |
| --- | --- |
| `Algebra.lean` | Finite-phase inversion and the one-phase specialization |
| `TwoPatch.lean` | Corrected-cut kernel injection; finite and one-direction kernel bounds for any finite patch set |
| `Uniform.lean` | Nonzero phase normalization, quantitative approximate-splice correction, uniform bounds on neck-dependent completions |
| `Splice.lean` | Actual finite splice, its norm and exact defect, and the component-cut inverse construction |
| `Finite.lean` | One bound and later neck over a finite heterogeneous carrier |
| `Audit.lean` | Named standard-three axiom guards for all source-declared heads |
| `AuditScan.lean` | Exhaustive compiler-origin scan, including private and generated declarations |

All seven files are under
`JainFirst/Unconditional/ContinuationBreakingSlicedInverse/`. The build manifest
is `ci/lean/contributions/continuation-sliced-inverse-9068.json`.

## Exact remaining native attachment

The original blueprint action stays Open. Its continuation application still
needs the actual local operator identifications, plane-preserving cuts and
patches, both commutator estimates, and the same physical translation column
for the retained continuation frame family. The actual component indices and
the complete finite breaking carriers must be used at their original weight.

The independent `consumer-proof-map.md` identifies existing native APIs for
the exact derivative, completed partitions, the physical phase, slice
equivalence and the downstream coherent-correction record. In particular,
substituting an independently selected frame or phase is not justified by the
operator theorem.

The reviewed arguments are consistent with the paper's continuation gluing
step. This contribution does not warrant a manuscript change, and does not
establish the full continuation or Jain theorem.

## Validation

All five implementation modules passed incremental compilation with warnings
treated as errors under the pinned Lean 4.36 compiler. All seven implementation
and audit roots were then freshly re-elaborated at published source commit
`23de6fc9dfe111497c9338837d4ce601d9c1f0fa`, in run
`1796868208750635151`, with `-DwarningAsError=true -j1 -M10000`.
The run exited successfully. Its exhaustive audit checked 20 originating
implementation declarations, including two private and 18 exported constants,
and all 15 named heads (14 theorem declarations and the splice definition).
Recursive axioms are limited to `propext`, `Classical.choice`, and `Quot.sound`.
The archived raw receipts retain their compiler-only acceptance status;
independent mathematical and evidence review is recorded separately.

Independent review of the core modules appears in `independent-preflight.md`
and `consumer-proof-map.md`. Independent review of the root-authored uniform
and finite-family modules appears in `root-implementation-review.md`.
`environment-review.md` records cache provenance and the compatible remote
native-frame checkpoint for continuing the geometric attachment.
