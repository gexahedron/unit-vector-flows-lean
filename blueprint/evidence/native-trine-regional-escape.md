# Compact escape for the original regional local-trine zeros

## Mathematical contribution

The earlier compact-escape theorem accepts `TrineHeightGluingCorrectionData`.
That type binds its estimates to the original inverse family's numerical
bound. The coherent two-phase inverse can have a larger bound, so its zeros
cannot simply be passed to the earlier theorem.

The new proof accepts every `TrineRegionalZeroData` on the same original
tube, offset, splice, chart, moving planes, complete chords and weight, with
`‖correction‖ ≤ bound ℓ` and `bound ℓ → 0`. It makes no comparison between
the new inverse and the earlier inverse bound. The original inverse family
still names the unchanged geometric data; its numerical bound is not a
hypothesis on the new zero.

The proof has three geometric steps. Each original nonstationary component
has two longitudinal values a positive distance apart. Shifted convergence
retains both gaps on the same corrected physical map, at the original
opposite shifts. The existing compactified-map argument then gives an open
neighborhood of every unbroken native quotient point that excludes every
sufficiently long corrected strip. A finite subcover excludes an arbitrary
compact subset of that same quotient. This does not assume the quotient is
Hausdorff and does not replace it by a completed-zero quotient.

For `A : TrineRegionalFamilyData D δ`, finiteness of the complete original
broken-pair carrier gives one common later neck for arbitrary prescribed
compact sets in all full-chord quotients. The explicit-threshold theorem
retains a supplied nonstationarity threshold and its quotient representatives.
It only restricts the same family to a later ray; no zero or recovery is
selected again.

The selected-datum application derives complete-carrier finiteness from the
same `OriginalLocalPacket` and the actual four-full-chord equivalence of
`F.data a`. It does not call the datum selector or introduce a new weight cap.

## Connection to the active proof

The active graph uses this result as an input of
`collar-coverage--broken-collar`. Its direct route to the main theorem is
broken-strip collars, `strip-gluing`, `pair-square--curved-identity`,
`pair-square`, then `target`. Thus the contribution supplies geometry used
by the chosen differential-boundary calculation; it is not an isolated
auxiliary formalization or an alternative proof route.

## Source and public interface

The immutable corrected proof checkpoint is
`606d2ee896863f8fd3dd06431d2fc5ab3e766b1f` in
[PR #24](https://github.com/gexahedron/unit-vector-flows-lean/pull/24).

| Source | Contribution |
| --- | --- |
| `JainFirst/Pairwise/NativeTrineRegionalSeparation.lean` | Right-component separation and simultaneous two-component separation for every admissible regional zero. |
| `JainFirst/Pairwise/NativeTrineRegionalEscape.lean` | Translated-map separation, actual open quotient neighborhoods, compact escape, literal native recovery, cocompact convergence and exclusion of unbroken limits. |
| `JainFirst/Pairwise/NativeTrineRegionalEscapeFinite.lean` | One threshold over the complete original broken carrier, preserving a supplied nonstationarity threshold. |
| `JainFirst/Pairwise/NativeTrineRegionalEscapeSelected.lean` | The same selected original packet discharges the finite-carrier premise. |
| `JainFirst/Pairwise/NativeTrineRegionalEscapeAudit.lean` | Exhaustive actual-origin and exported-theorem audit for all four implementations. |

The exact consumer for an existing selected packet, regional family and
nonstationarity threshold is:

```lean
originalLocalPacket_regionalFamily_exists_neck_quotient_outside_compacts
  hε hπ F a hPacket A hδ N hN hNonstationary K hK
```

It returns a common `T ≥ N` and proves that, for every original broken pair
`b` and every `ℓ ≥ T`, the original quotient point

```lean
A.quotient hδ b ℓ (hN.trans (hT.trans hℓ))
  (hNonstationary b ℓ (hT.trans hℓ))
```

lies outside `K b.1 b.2.1`. The companion
`originalLocalPacket_regionalFamily_exists_neck_recoveredStrip_outside_compacts`
derives nonstationarity from the same supplied zeros and permits any requested
lower neck bound.

## Handoff to the coherent-family producer

The published coherent family supplies the **same** original branch data,
neck, regional zeros and bound through `C.toRegionalFamily`. Its prescribed
bound `2 * M * K * exp (-(rate * ℓ))` tends to zero by the already proved
`trineRegional_exponential_bound_tendsto_zero (2 * M * K) hRate`.
The native recoveries are the existing literal `recoveredStrip` maps, and the
previously established coherent nonstationarity threshold is passed to the
explicit-threshold theorem above. No comparison with `I.inverse_bound`, old
pointwise correction family, or separately selected native recovery is needed.

This publication accepts the general regional-family implication. The literal
attachment to the published coherent family is developed separately in
[PR #26](https://github.com/gexahedron/unit-vector-flows-lean/pull/26) and still
requires its own strict compiler and artifact acceptance. Consequently
`collar-coverage--trine-coherent-compact-escape` remains **Open** in this first
publication. The result supplies its inverse-independent compact-escape
implication. It
does not prove a collar, injectivity, fullness, compactification, class/index/
energy identities, or the unconditional main theorem.

## Manuscript correspondence

The manuscript gives original strip maps the compact-open topology on the
compactified strip square and uses the actual translation quotient. The new
proof uses precisely these objects. Both independent source reviews found
no manuscript change necessary for this scoped contribution.

## Independent source review

[Escape and original-packet consumer review](native-trine-regional-escape/reviews/escape-consumers.md)
and [separation and exhaustive-audit review](native-trine-regional-escape/reviews/separation-audit.md)
cover the implementation files without asking an author to certify their own
mathematical proof. The
[verification-helper review](native-trine-regional-escape/reviews/verification-helpers-final.md),
[metadata integration review](native-trine-regional-escape/reviews/escape-integration-helper.md)
and [durable evidence packager review](native-trine-regional-escape/reviews/escape-durable-packager.md)
record the separate checks of the validation machinery. None of these source
reviews substitutes for execution of the compiler and final archive review.

## Corrected source and failed first run

The initial source `7660e3b31cee04c668e2c07e58f6f3dd16ac57f6` was checked in
[run 47662202030](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47662202030),
which **failed** because the selected-packet module used the unqualified type
name `HilbertParameters` twice. No compiler or artifact acceptance is claimed
for that run. The corrected source qualifies both occurrences as
`JainFirst.Analysis.HilbertParameters`; the statements and proof bodies are
otherwise unchanged. The
[namespace correction review](native-trine-regional-escape/reviews/hilbert-parameter-qualification-fix.md)
and [corrected rerun preflight](native-trine-regional-escape/reviews/escape-v2-rerun-preflight.md)
bind the corrected sources and verification recipe.

The failed run saved exact per-module progress. The rerun checks that exact
checkpoint marker, preserves all source/import/output and recursive-replay
guards, and recompiles all five owned roots freshly with warnings as errors.
The failed checkpoint supplies no acceptance and permits no weaker retry of
an owned proof.

## Validation boundary

Immutable proof `606d2ee896863f8fd3dd06431d2fc5ab3e766b1f` passed fresh strict validation of all five owned roots in [run 47674423862](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47674423862). The provider-authenticated archive and all thirty owned output parts passed the frozen independent verifier `bd949fd7d3c2160a64932dc0a3543e0b73dc960fdc9d9aa85a92d0ddb6a895fe` and a separate independent final review.

The actual four-origin audit checked 55 declarations, including 38 private declarations, and all thirteen required exported theorem heads. Its recursive axioms are confined to `propext`, `Classical.choice` and `Quot.sound`.

The accepted closure contains 2092 project receipts and 8274 pinned external cache modules. Inherited exact-source dependencies are not described as freshly replayed proof kernels. The current integration tree was rechecked against every imported project source and the three build configuration files in the accepted archive. Additive continuity work is outside this proof and this evidence.

[Compiler receipt](native-trine-regional-escape.json), [exact artifact review](native-trine-regional-escape/accepted-artifact-review.json), and [independent acceptance](native-trine-regional-escape/reviews/final-artifact-acceptance.md) record the evidence. The full coherent-family action remains Open. Validation-only PR #25 must be closed without merging.
