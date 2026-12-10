# Independent RetainedAdapter source review

Repository: gexahedron/unit-vector-flows-lean
Review scope: static source comparison only; no Lean build or branch mutation.
Reviewer: /root/ci_monitor
Date: 2026-12-10 UTC

## Inputs

- Path: JainFirst/Unconditional/ContinuationNativeContinuity/RetainedAdapter.lean
- Baseline commit: 4c01f80a336faaa1e3c1e8a994e189539d2487dd
- Baseline Git blob: e0c1e26eb122f9029092c930eb6227796fcf04bb
- Baseline UTF-8 bytes: 6053
- Candidate Git blob: 3617e3c39e585b35e7f2e9d61e30ca2b45a852a4
- Candidate UTF-8 bytes: 6293
- Independently recomputed candidate SHA-256: 770ed82d982bdfcc12be7cbb9e3327f570ce1269a30a163d9485a6c1308020e4
- Comparison Families.lean Git blob at baseline commit: 57ea20c8338e727b9d57b4c57fb416580ed5fa40

## Exact delta

The candidate deletes the two local notation declarations Target and IM in section Moving. It substitutes their literal type expressions into the moving variable block:
- IM occurs twice after deleting its declaration: in the SmoothTwoForm and BraneData type annotations.
- Target occurs four times after deleting its declaration: in the form, lower/upper sets, brane data, and L0m/L1m/L0p/L1p sets.
- IM expands to the same ModelWithCorners.prod expression ending in sphereProductModel D.
- Target expands to CobordismFixedBoundaryAmbient (D -> UnitSphere), with the Lean source retaining its original Unicode arrow.

An executable string comparison independently removed exactly one copy of the original alias block, substituted these two literal expressions, stripped whitespace, and compared the entire result to the candidate. Equality held. Therefore the full candidate has no additional non-whitespace token change.

The prefix through section Moving is byte-identical. The moving theorem's documentation, declaration, proof, and entire trailing file suffix are byte-identical. The candidate's complete 19-line moving variable block is byte-identical to the corresponding block in the existing Families.lean at the pinned baseline commit.

The old aliases were referenced in these six annotations; this review does not describe them as unused in the baseline. After the substitutions the candidate has zero Target/IM tokens.

## Semantic assessment

The patch preserves the intended type expressions by literal notation expansion. In each expanded annotation D is written directly in the existing section-variable context rather than introduced through the local notation macro. This is consistent with repairing the reported captured-D hygiene failure. The unchanged Families.lean variable block provides a repository-local precedent with exactly the same syntax.

All imports, namespace and open declarations, options, local instances, theorems, hypotheses, conclusions, compact proof, and moving proof are preserved apart from replacing the aliases in the variable type annotations by their identical intended expansions. No hypothesis is added, removed, or strengthened; no theorem body is weakened or replaced.

## Conclusion and limits

APPROVE this narrowly scoped source repair for the next validation run. This is a static equivalence review, not a Lean compilation result. The baseline's reported Unknown constant D errors and the candidate's successful elaboration must be distinguished: this reviewer did not fetch the complete failed job log and did not run Lean. No fresh-check pass or action closure is asserted. The required CI/fresh gate remains outstanding.
