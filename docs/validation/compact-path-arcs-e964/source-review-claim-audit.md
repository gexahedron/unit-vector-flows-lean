# Compact path arcs: source and contract review

Reviewer: session e964, `claim_audit` subagent. Date: 2026-12-10.
Action: `generic-topology--compact-path-arcs`; ownership claim #248.

## Review provenance

This reviewer independently read `CompactPathArcsBasic.lean` and
`CompactPathArcs.lean`, authored by the `paper_audit` subagent. This reviewer
authored `CompactPathArcsLocal.lean`; its discussion below is an implementation
handoff, not an independent review of that file. The root independently reviewed
Local and owns the final whole-contribution mathematical acceptance. Compiler and
exhaustive-audit evidence is separate from this source review.

## Reviewed source bindings

| Source | SHA256 |
| --- | --- |
| `JainFirst/Topology/CompactPathArcsBasic.lean` | `d6abd08cc350bcde05ca40e6005d976c1989b0ecb05baf29448c0eaba46b9741` |
| `JainFirst/Topology/CompactPathArcsLocal.lean` | `e37d9b394622892614387c57e1784740a1c73fcd6f29cd1760c0d1ac1e2b6499` |
| `JainFirst/Topology/CompactPathArcs.lean` | `77e9184b0056cb517e7d6577ff19fa0f12b166140379d86a4950a39b5ede09ff` |

The Local source was first published at commit
`bb6dcd851730ca2b06c785d31cc255926331fed5`, blob
`e6ef81780e43a24f7a48b1166316e82251348adf`. All conclusions of this review apply
only to the source bytes identified above; a later source change needs review.

At `9b3c1b46519717e004d8aead38b3084d03406f8c`, this reviewer independently
compared the exact remote Basic source to the preceding checkpoint. Its sole
change replaces the broad `Mathlib.Tactic` import with the four explicit tactic
imports `Linarith`, `SplitIfs`, `FunProp`, and `Choose`. Every mathematical
statement and proof body is unchanged. The table now binds that exact remote
Basic file (Git blob `48ac024141b7db0c15f7584f621b279b6110ccd0`); the earlier local
compiler input differed from the preceding remote file only by one trailing
blank line. Final source compilation after the import change is still required.

## Original contract

For a Hausdorff space locally homeomorphic to open real subsets, a continuous
path on a nondegenerate compact real interval with distinct endpoint values must
contain a continuous injective path joining those same values. Only containment
of the new image in the original image is required. Classification of
one-manifolds is not an allowed premise.

The Main theorem `exists_continuous_injective_arc_Icc` has exactly these
quantifiers and conclusions. It keeps the original topology of the target and
the original endpoint values. Its chart hypothesis is needed only along the
original image, so it is weaker than a global locally-real hypothesis.
`exists_injective_path_Icc` packages the same result as a `Path`, and
`exists_injective_path_of_continuousOn` covers an ambient real map continuous
only on the original closed interval.

The additional theorem
`exists_continuous_injective_arc_Icc_of_locallyReal` accepts exactly the existing
native hypothesis
`∀ v : X, ∃ W : Set X, IsOpen W ∧ v ∈ W ∧ ∃ φ : W → ℝ, Topology.IsOpenEmbedding φ`.
This reviewer compared that hypothesis with `isOpen_image_of_locallyReal` and
`ofGluing` in `JainFirst/Unconditional/Gluing/CollarGluing.lean`; its mathematical
content is identical. It concludes the same continuous injective endpoint arc
inside the original path image. No native local-real producer is changed.

## Independent check of Basic

`affineSubpath` traverses a chosen parameter segment with an affine
parametrization. It introduces no stationary part and its image stays inside the
original path. Distinct cutting times preserve injectivity.

For two injective paths, the set of times when the second visits the image of
the first is closed and compact: the first image is compact, and Hausdorffness
makes it closed. The final visit therefore exists. Cutting the first path at
that meeting point and the second at its final visit leaves only the shared
endpoint as a possible intersection. The proof separately handles either cut
being an outer endpoint, including the case that the two final endpoints are
equal. The remaining concatenation is injective and stays in the union of the
two original images. Thus `ArcJoinedIn.trans` does not assume either the desired
arc or a classification theorem.

## Local implementation handoff

Inside one real chart, both possible coordinate orders of the endpoints are
handled by the intermediate value theorem. Every point of the affine coordinate
segment is attained by the original path. This simultaneously proves that the
inverse chart is defined on the entire segment and that the resulting arc image
is contained in the old path image. Nonzero coordinate endpoint difference and
injectivity of the inverse chart prove injectivity.

The global step uses Mathlib's
`exists_monotone_Icc_subset_open_cover_unitInterval` on the preimages of real
charts. Each consecutive parameter interval has a chart-contained subpath.
Repeated subdivision times are allowed by the equal-endpoint case of
`ArcJoinedIn`; finite induction using `ArcJoinedIn.trans` reaches the final
endpoint without changing the original image containment.

## Independent check of Main and limits of acceptance

The original interval is transported by its ordinary homeomorphism with the
unit interval. Both endpoint identities are established explicitly. The
resulting new arc is contained first in the reparametrized path and then in the
original supplied image. No stronger property of that reparametrization is
used.

The native locally-real adapter was independently reviewed at commit
`e726fc385c0c24426f346e257aae10098350458e`, Main Git blob
`d0ae0445c5a432c900097eb8b49d3e01348dd08a`. For each original image point `z`,
the given open neighbourhood `W` contains `z`, hence its subtype is nonempty.
The proof constructs an open partial homeomorphism `eW : W → X` from the open
subtype inclusion and an open partial homeomorphism `eφ : W → ℝ` from the given
open embedding. Their composition `eW.symm.trans eφ` is a chart of `X` at `z`.
The first source condition follows from `z ∈ W`; the second follows because
`eφ` has the whole subtype as its source. Consequently `Nonempty W` is proved
locally from the given witness and is not a new input premise. The additional
`OpenPartialHomeomorph.Composition` import supplies this construction; the three
previous Main theorem statements and proofs are unchanged. The final proof step uses the explicit
`Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source` lemma, followed by
`Set.preimage_univ` and `Set.mem_univ`, to discharge that source condition.
The sole final compiler repair replaces `letI : Nonempty W` with
`let : Nonempty W` to satisfy the `linter.style.haveILetI` warning. This reviewer
compared the exact source bytes and verified that this is the only change after
the preceding explicit-source-lemma checkpoint. It changes neither the witness
nor any statement, hypothesis, or mathematical step. The reported strict direct
compilation of all three implementations and the 16-head exhaustive audit is
separate diagnostic evidence; acceptance of the standard fresh owned-root gate
and its exact receipts remains the coordinator's responsibility.

No second countability, global coordinate, smoothness, manifold classification,
properness, or eventual injectivity of an old curve is assumed. The proof does
not assert equality with the full old image, a continuous selection of old
parameter times, a proper ray, or any native collar conclusion. Those remain
separate original actions.

Source-level mathematical result: accepted for the original compact-path action,
with independent coverage here of Basic and Main and root review required for
Local. Fresh owned-root compilation, exhaustive actual-origin recursive-axiom
audit, and exact-source evidence verification remain separate publication gates.
