# Independent non-author review: three observed-error repairs

## Verdict and scope

**Bounded source-level GO for `885cf03c6183a023dc98319464acd1c5c72115b5`.** The three actual source changes address the observed namespace, notation-precheck, chart-parameter, strip-membership, and inverse-expression errors. I found no visible weakening of the original full-region/full-radius physical-phase contract.

This review does **not** certify fresh elaboration, complete printed types, or the full primary/integration audits. In particular, PhysicalPullback's `include hsource hgraph` restores two parameters to four helper APIs. It must not be described as preserving the failed helpers' elaborated signatures literally. Those chart certificates are already supplied by the existing callers and proved/stored by the reference construction; no new paper-level assumption is introduced.

I authored none of these repairs. I inspected the actual immutable source, the preserved error log, live run metadata, the relevant dependency definitions, and the existing call sites. I ran no compiler/build, edited no source/gate, mutated no runtime/cache, and moved no active source ref. This report is an additive independent review artifact.

## Exact candidate and preservation

[Reviewed combined candidate](https://github.com/gexahedron/unit-vector-flows-lean/commit/885cf03c6183a023dc98319464acd1c5c72115b5):

- Commit: `885cf03c6183a023dc98319464acd1c5c72115b5`.
- Tree: `ca1596ecf676eaded4ae81f46bb37ddf7f0012d4`.
- Ordered parents:
  1. `96aaf5a34fc5227a0bfd581fa66effdc76bcd018`;
  2. `eb42e22b47c57111535d6ec1a21964b43abd5a1a`;
  3. `bab926271228d7a401cb77c5b571dab7fba8360b`;
  4. `90fd9574770258f25be77113795dba4301c57187`.
- First-parent tree: `79ca9c27022a59b00369a986a06ad19516431b63`.

I independently traversed the differing trees. There are exactly three regular-file modifications, no additions/deletions/mode changes, and no other content changes relative to the first parent. The first parent's root trees match `f37bc09e` except for blueprint; its proof source therefore retains the prior reviewed repair checkpoint.

| File | Resulting blob | SHA256 |
| --- | --- | --- |
| CompactReference.lean | `81982dc1ea1d690cc1dfcaa596a3ec81f9f304bd` | `80eb8bb9f831c149c533eb355c07f8d15fb60fc345d042c463d1390db5005692` |
| MovingReference.lean | `500fcf8f549c0546c43d63679bef52af2504cb17` | `dd2e334838f468b734fb2badb461805f95648147eabb952ddaf35efa7e6cf4e3` |
| PhysicalPullback.lean | `04b8e6ba086fb9112604ba0b83ab7d78e3268612` | `d907b97730310a8b00def7f4919370c1ba9296fdf5633b8c676ed950ea4f5831` |

Every other 30 implementation owners and all existing audits, workflows, gates, manifests, package/configuration files, and paper remain unchanged. The source imports are unchanged, so this round does not alter the import graph.

The separately proposed six preventative namespace edits were reported rejected by automatic approval review. They are absent from this candidate and outside this GO.

## Actual observed diagnostics

I fetched the live metadata for run `48364640458`: attempt 1, push on the equation-integration branch, exact source `55298c78c94b60b89939cfc04d63422f65ec45b4`, conclusion failure, and the intended integration workflow.

I read and independently rehashed the preserved [job log](https://github.com/gexahedron/unit-vector-flows-lean/blob/90fd9574770258f25be77113795dba4301c57187/blueprint/evidence/continuation-physical-phase-20261209-0b33/hosted-integration-48364640458/job.log), blob `0751676c747bfcaaf975c9af1d214e7e3d699453`. Its SHA256 is `fe99fb95a374f48f7a2a7afecf2db2d8a1c05b6e24729017aac09908c170984a` (158,296 characters; 1,325 lines).

The log records the relevant first errors:

- CompactReference: unknown ChordFlowCoordinates and projection-notation precheck failures in I₀/I₁.
- MovingReference: the corresponding I₀/I₁ precheck failures and unknown ChordFlowCoordinates.
- PhysicalPullback: unresolved hsource/hgraph in the four helpers; open-strip membership not simplified to the second-coordinate interval statement; and a rewrite failing to find C.symm in the displayed beta-redex/partial-equivalence form of the integrand.

The subsequent unresolved T/u names in the reference files follow these earlier declaration failures. This review does not treat the failed incremental run as a fresh-root or audit pass.

## CompactReference and MovingReference

Each new file is exactly its prior reviewed source with:

1. an open of `JainFirst.Unconditional.ContinuationBreakingPreglue`;
2. fully named `ModelWithCorners.prod IP ...` expressions in the two local model notations.

I reconstructed these edits against the old complete files and checked exact equality, including trailing bytes. All theorem headers and proof bodies remain byte-identical.

The existing [Coordinates source](https://github.com/gexahedron/unit-vector-flows-lean/blob/55298c78c94b60b89939cfc04d63422f65ec45b4/JainFirst/Unconditional/ContinuationBreakingPreglue/Coordinates.lean), blob `770c135374c368da3e083e253de6cb78110927c3`, defines ChordFlowCoordinates in that precise namespace. Its arguments are the same endpoint datum, boundary sets, complete matched chord, and coordinate space already written in these files. Existing CompactTube and MovingTube use the same namespace open.

The local-notation replacement names the original product operation directly and resolves the recorded projection-syntax precheck issue. The source and target factors, original compact/moving fibres, chart types, radius equality, retained families, physical component, and both signed constructions are preserved.

## PhysicalPullback: restored helper dependencies

The old source already declared:

```lean
(hsource : C.source = Floer.openStrip ×ˢ ball (0 : E) S.radius)
(hgraph : (C : Point × E → Point × M) = augmentedTube S)
```

Its proofs attempted to use those values, but the log shows they were not available in the generated theorem contexts. The new `include hsource hgraph` retains them for exactly the four subsequent helper declarations:

- reference_centre_in_phaseDomain;
- reference_physicalPhase_at_centre;
- reference_physicalPhase_continuous_near_centre;
- physicalPhase_pullback_of_reference_tube.

This is a real correction to inferred helper parameters. The theorem header text and imports are unchanged, but claiming unchanged elaborated helper signatures would be inaccurate.

The certificates have the intended geometric content: C has the full original S-radius source and its forward map is the augmented map of that same supplied tube. They are not phase conclusions or assumed feature continuity. The reference construction already obtains the augmented chart and these certificates; OriginalReferencePhase stores them.

I checked the existing ReferencePhase uses directly:

| Existing use | Certificates already passed |
| --- | --- |
| OriginalReferencePhase.centre_mem | D.chart_source, D.chart_graph |
| OriginalReferencePhase.phase_zero | D.chart_source, D.chart_graph |
| OriginalReferencePhase.pullback | D.chart_source, D.chart_graph |
| Internal continuous-near-centre helper call | hsource, hgraph |

Those caller sources remain unchanged by the candidate. The repair therefore restores the intended helper interface without adding an external paper-contract premise.

## Strip conversion, exact inverse, and whole-region proof

The three membership conversions now explicitly unfold Floer.openStrip and set membership. The actual [StripDomain definition](https://github.com/gexahedron/unit-vector-flows-lean/blob/885cf03c6183a023dc98319464acd1c5c72115b5/JainFirst/Floer/StripDomain.lean), blob `62cb92abf9466078052440dff701bfe872ce5452`, is the predicate that the second coordinate lies in Ioo 0 1. These edits expose the original definition; they do not shrink a strip or strengthen the support condition.

The additional `change` in the zero-at-centre proof displays the same original C.symm integrand before rewriting with C.left_inv. I compared this expression with the existing physicalPhase definition in [NativeTrinePhysicalPhaseSlicesPhysical](https://github.com/gexahedron/unit-vector-flows-lean/blob/55298c78c94b60b89939cfc04d63422f65ec45b4/JainFirst/Pairwise/NativeTrinePhysicalPhaseSlicesPhysical.lean), blob `b6d8e93ccbb2e983a3d3f9f8ffb663de57d804cb`. It changes the expression presented to the rewrite, not the inverse, covector, map, measure, or phase.

The whole-region pullback retains all of its original ingredients:

- an arbitrary x in the literal T.region of StripW1p δ planes 4;
- the full bounded value supplied by that x;
- the original T.radius, exactly equal to S.radius;
- the given isometry e, preserving that full ball;
- plateau equality for every displacement in the original ball;
- the same fixed C and C.symm at every later neck;
- the original source functional and restricted-strip integral.

The proof still obtains the inverse value through C.left_inv on this full source, then uses the original tube evaluation and measure-preserving strip shift. It adds no smaller radius, local-zero-state restriction, new chart family, Sobolev finite-dimensionality assumption, or uniform inverse assertion.

I checked that the complete new PhysicalPullback source is exactly the old source plus the include/comment, three explicit strip simplifications, and the one explicit integrand conversion. No other source change is hidden in the repair.

## Remaining validation boundary

The public head inventories remain primary 33 owners / 258 heads / 55 expanded definitions and integration 34 owners / 265 heads / 57 expanded definitions. Counts and checker bodies are unchanged; the fresh transcript must now expose and verify the restored helper chart parameters.

This GO covers the exact three observed-error repairs. The intended warm full integration rerun must still compile the repair descendants and every selected owner/audit, bind the actual event source and outputs, and undergo independent elaborated-type, expanded-body, actual-origin, recursive-axiom, and original-contract review. Later diagnostics in other owners remain possible; the unimplemented preventative findings are not acceptance evidence.
