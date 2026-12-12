# Owner compiler-repair receipt: actual matched-level section binders

Status: source candidates only, requiring independent review and the unchanged strict compiler/fresh audit.

## Exact source bindings

| Source under JainFirst/Unconditional/ContinuationLevelClass | Before | After |
| --- | --- | --- |
| OriginalMatchedFilledLevelSquares.lean | 7b316b9a17636d31b00d654c97fece191081c2e7 | 995107f2211aff9bf78d335bd4d09f6bf8128603 |
| OriginalMatchedLevelExistence.lean | 15b818dded0db819afd259b89f4427c747a525b8 | 400ec2aaa5b456180dfc31c80411d4a4e21277e3 |

Complete source-bound diagnostic packet: 74151975da966800e7d3f83f18c79c8054e48cbb.
Run 48683158709; job 149638994659; attempt 1.
Source ba0e19ffb539dfad4abb4307d83c0ef9e495b6d6; tree 63924934614df2da97adaf8d09bee63a664ba58f.
Raw metadata: {"utf16_code_units":352717,"utf8_bytes":353851,"split_lines":2903,"has_bom":true,"sha256":"fff02ea6c0b80efaa9f119ea0a83b916357d269b946ee8e7d88e89ae8066e58d"}.

## Observed failure and exact repair

OriginalMatchedFilledLevelSquares reaches its section C binder at original line132 and reports unknown hygienic constants for hQ, W, p, s, b, G, edge, hRef, upper, hUpper, a, forward and hR. These occur in the four local aliases Ends, SignedLower, Upper and Carrier. The repaired C section type expands only those four aliases, including their nested Aret/Lret/Uret/Bret/WB aliases, into the exact literal expressions already defined above it.

The C object still has precisely the original retained end datum, signed lower tracks, upper support, confinement carrier, original u, A.ordered, thresholds and central witnesses. No binder, assumption, level, map, clock or sign is added or removed.

OriginalMatchedLevelExistence reports unknown E/hR/edge at its Q and hQ section binders, original lines58–59, under the concrete manuscript aliases hRef, upper and hUpper. The repaired two section blocks spell those three aliases literally as:

- Native.Slice.Block.productStructure_compatible (Dart E);
- manuscriptUpper hR edge;
- manuscriptUpper_compatible hR edge.

The first changed block is the observed Q/hQ declaration. The second is the same dependent K/chord/u section declaration using those exact aliases; it receives the same hygienic expansion to keep the complete original family and sequence context consistent. The diagnostic stopped after its configured maximum of100 errors, so the second block is explicitly a propagation of the same known binder defect, not a separately observed later failure.

## Mechanical and mathematical preservation

The complete old files are exactly recovered by reversing the one changed C block and the two concrete-manuscript variable blocks. All imports, options, axiom-print commands, public names and kinds are unchanged.

In OriginalMatchedFilledLevelSquares, the complete suffix from central_filled_eq_same_matched_strip through the end of the file is byte-identical. This includes both private filled-map helper statements/proofs after the generic density lemma, both public definition declarations and full bodies, all four public theorem statements/proofs and their axiom prints. The earlier generic density helper is also unchanged. The material matchedLevelSquare and matchedLevelChords bodies therefore require no body edit; their exact source binding must be updated to the repaired module blob.

In OriginalMatchedLevelExistence, the entire public theorem statement, proof and axiom print are byte-identical. Its supplied A and constructed C retain the same original all-site extraction, completed removal witnesses, energy budget, actual manuscript chord-end/escaping producers and original ordered clock.

The expansions were checked against the literal alias definitions in the two exact old source blobs and the MatchedLevelChain type in ContinuationChordMatching/Chain.lean, blob219709916ec6560de80fd71bf4612f0d4ff88a4e. The existing same-object source contract reviews continue to apply, subject to fresh elaboration of these corrected binders.

The old failed modules have no accepted elaborated theorem types to equate with a successful result. This receipt asserts literal intended-type expansion and preservation of source bodies, not a compiler pass. No linter suppression, new mathematical hypothesis, new definition kind, selection or replacement level was introduced.
