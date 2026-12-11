# Isolated original-root batch: source, import, audit and manifest comparison

## Canonical artifacts

- Combined source/dependency/public-statement inventory: 8b599f6b3a3808942d62b2fc83bdacf83d7fa028.
- ConservationRootJunctionB88dAudit.lean: ae3adbec293f775aa6d77711c57a4cb06228fb5d.
- Contribution manifest (26 implementation roots plus one audit): 5658c6352f50d8660f1b472619b540983d364da1.
- Source inventories combined: dbc1693da959b5395efb59bc713ce7d5836307ce and 9d71aea2eaecbcac23848cbf217aa85a1416b7f1.

The candidate remains isolated and uncompiled. Only Git blobs were created; no branch, production source, manifest selection, protected control or workflow was modified, and no run was started.

## Exact production boundary

The source boundary is commit c14b5cb88e66a8e716a5aa59026f47dcf411003c, tree 7fdedeeccb2d5945eeb2a200e8d7b542621460a7. I independently fetched every final candidate blob (26), all 55 direct repository imports outside those owners at that exact commit, and the one direct mathlib import at pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

The mathlib dependency is Mathlib.Topology.UniformSpace.UniformApproximation, blob af17bed778c243da295f5cc858fa3bc75362423c. The pin is read directly from lake-manifest.json at c14b, blob 91cb985e775b02a98ea5f72c4c696893702c6e03.

Every direct dependency of a new source is either another explicitly inventoried owner or one of these existing boundary modules. The new-owner graph is acyclic; its complete dependency order is in the inventory and ends at OriginalAllRootExteriorJunction. None of the existing boundary sources directly imports a new owner. All 26 new owners are disjoint from the currently executing parent24 manifest. This check treats the existing production dependency graph as the boundary; it is not a claim to have freshly compiled that graph.

## Complete static public inventory

The complete source scan reconstructs namespace-qualified theorem names and confirms:
- 26 implementation origins;
- 44 public theorem declarations;
- no additional public definitions, inductives or other public declaration heads;
- exact guard membership for all 44 public heads;
- every inventoried import agrees with the actual source header;
- no remaining ordinary local lambda identifier or adjacent absolute-value/multiplication token from the demonstrated parser failures in the 26 final sources.

The inventory includes every complete explicit source theorem statement, each source Git blob and UTF-8 SHA-256, direct internal and production dependencies, all 56 boundary source bindings, and all 44 public head/owner pairs. Source declarations remain distinct from the future fully elaborated compiled propositions.

## Audit implementation equality

The template is the active parent audit 7f363b3e112cbd10fdbca8a73a3a36c6dded9294. The proposed audit changes only:
1. direct public and import-all lists for the 26 owners;
2. the explicit owners and required-public arrays;
3. the descriptive contribution header;
4. output marker PARENT_B88D to ROOT_B88D.

The executable prefix (options, run_cmd, full and exporting environments) is identical. From let contractDefinitions through end-of-file, the implementation is byte-identical after reversing only the output-marker substitution. The normalized implementation SHA-256 is ebabc20d6af454b9782e63304f0087d341151215686b339ee6ac6669c015e30b.

Thus the existing checks remain intact: direct public/import-all coverage, duplicate detection, actual-origin ownership, export/private classification, exact declaration kind, closed elaborated types, full non-truncated type/body rendering, every private/generated actual-origin declaration, recursive axiom traversal, per-owner summaries and final total. contractDefinitions remains empty because this scope contains no public definition contract.

The only permitted recursive axioms remain propext, Classical.choice and Quot.sound. No actual declaration count or axiom result is asserted before execution.

Audit source SHA-256: e9750c9ca93ec578c1da97dd67f29fc9d5223f73415e8292b38ecaa0748017c9.
Manifest source SHA-256: 3ccf2a10879333365059f2d71047d738f6150283cb9695b8f074d817e0a92d5a.

## Manifest and scope

The isolated manifest has the same action and schema as the current manifest11efbd49a3ae2507c49f3ee009746599b3f5d385: roots contains precisely the 26 owners in the verified topological order, and audits contains only JainFirst.Unconditional.ContinuationLevelClass.ConservationRootJunctionB88dAudit. This requests 27 roots; any additional roots chosen by the protected planner must also be verified from the actual future plan.

The mathematical contribution reaches every actual selected level/site outside all its full original-root cuts, retains any supplied initial strict clock, preserves the original filled level and exact labelled root family, and removes internal nearest-root and further-selector choices. It does not claim finite forest surgery or exact class conservation.

All three saved artifacts were independently fetched back and matched their complete intended contents exactly. Strict compilation, exhaustive fresh evidence, final compiled-proposition review and independent acceptance are still pending. The original continuation-maps--level-class-conservation action remains Open.
