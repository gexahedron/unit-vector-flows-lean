# Independent review: remove unused source-manifold instances

Date: 2026-12-10.
Reviewer: claims/original-contract audit subagent.
Previous checkpoint: `230ac9871b6745b10e50ed6e1e0ad32603bb2089`.

All paths are under `JainFirst/Unconditional/ContinuationLevelClass/`.

| File | Previous blob | Reviewed replacement blob |
| --- | --- | --- |
| BoundaryDiscContinuousExcision.lean | e444f582be42412921cfe3b1c6f64762a0d5f2e2 | c2d4afec38870928706cfe49fb3a46e19f85661e |
| BoundaryDiscUpperExcision.lean | 182541951c0823265d20a1cc5e775349c410c969 | 97ff81f54ee456d67cdbdf4ef37e9d7f3f587cc9 |
| NativeBoundaryDiscLeaf.lean | 4b7f1ec2c1421a27db923e80e64575c463f8225c | bb93f7c184f66e918950c8afcdff76634b25db9b |

## Exact independently checked delta

The reviewer fetched all six exact source blobs. Whole-text comparison
verified that each replacement is precisely its previous source with:

- ` [FiniteDimensional ℝ F]` removed throughout;
- ` [IsManifold IN ∞ N]` removed throughout the lower and upper modules;
- ` [IsManifold I' ∞ B]` removed throughout the native-leaf module.

For the lower source this also removes those two entries from the
first theorem's already-installed scoped omission, leaving exactly:

```lean
omit [FiniteDimensional ℝ E] in
```

No theorem argument, geometric datum, convergence premise, conclusion,
proof-body step, import, option, or axiom guard changes accompany this
delta. The prior identical-witness `letI` to `let` repair is retained.

## Mathematical and downstream review

The actual support contraction is supplied by
`exists_embeddedBoundary_node_contraction`, whose verified source
requires a smooth embedding but neither finite dimension of its source
model F nor an additional global smooth-manifold instance on its source
N/B. The first seam proof needs no compact-neighborhood argument.

The second lower proof uses only target local compactness at this point,
derived from the retained target finite-dimensional model and target
smooth-manifold instance. It calls the first seam theorem with the same
embedding, disc, original continuous squares, affine convergence, scales,
minimum radius and tolerance. No other step uses either removed source
instance.

The upper theorem transfers to that lower theorem through the same
holomorphic half-turn. The native lower and upper consumers identify the
same original affine maps and exact frozen payload classes, then call
the corresponding generic theorem. Neither native proof uses the removed
source instances independently.

Thus this delta removes unnecessary hypotheses and strengthens the
applicability of these statements. The target assumptions
`[FiniteDimensional ℝ E]` and `[IsManifold IM ∞ M]`
(or `[IsManifold I ∞ M]` in the native module) remain available for the
class-excision and analytic source contracts. The first seam theorem
alone continues to omit the unused target finite-dimensional instance.

Existing callers with the previous stronger context still satisfy the
generalized statements. The exact integral class terms, complete outer
chord paths, signed upper/lower orientation, original source clocks,
stored disc payloads, unpunctured readback restriction, and controlled
remainder conclusions are unchanged.

## Acceptance scope

Independent source review approves these exact three replacement blobs.
Fresh strict compilation and the exhaustive actual-origin/type/recursive
axiom audit remain required. This review does not convert an earlier
warning-producing or partial build into accepted executable evidence.

No implementation file or branch reference was changed by this reviewer.
