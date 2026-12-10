# Native continuity applicability after peer #205

Result: PASS for the two source changes at main 188fe6093c418124f56034e20da6e59f71b024e6. Neither changed module is in the closed project import graph of the nine native-continuity roots. Existing accepted native compiler and semantic-audit evidence remains applicable through exact dependency-source equality. These two changes do not require another native validation run.

## Immutable inputs

- Repository: https://github.com/gexahedron/unit-vector-flows-lean
- Accepted checkout: c41f1b3bddb5087bc5145c50afadb8eab9560af4, the actual checkout of successful run https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48491437790
- Compared main: https://github.com/gexahedron/unit-vector-flows-lean/commit/188fe6093c418124f56034e20da6e59f71b024e6
- Pinned controller: tools/lean/ci.py, Git blob e54aab6a61d786c96d0ea94301f92240e4296ae5.
- Accepted original strict-results.json: 1,233,581 UTF-8 bytes, SHA256 df87f774e906fa29fdeac53ca5834a58962081c2046adc84927d95ac23d7fbef.
- That exact file was recovered from the already retained original native receiver log: 2,372,553 bytes, SHA256 9cb0ddaf1508eda6ba5a924143cf2649d9f6a9d39484f0f9022e156a1f9de144. Both complete byte lengths and digests were checked. Its ordered 2,410 text segments were joined without changing their decoded bytes. No provider log was downloaded again.
- Existing complete native semantic review: b8f820be239414a9a91db54fac871b9a0d25e773.
- Existing hosted-receipt completion review: af15d86e4b037edbc377374f9b2832bc25b2ec5a.

## Exact changed source objects

1. JainFirst/Pairwise/NativeRelativeContinuationSectionMovingAttachment.lean
   - accepted: ef80048bcd57012e9fc7eff55fb47b3eced98017
   - compared main: ae95ac4149ed370a9b7e77589761ff67eb75a1ee
   - reachable from any of the nine roots: false
2. JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean
   - accepted: 8cd59791d9e0cbe9bf058570efe23cba828a235b
   - compared main: 8cacd7bfdd2845d6564cc0552735e85ae3fd0f54
   - reachable from any of the nine roots: false

An independent complete Git-tree comparison confirms these are the only changed common Lean source bodies under JainFirst between the two commits. The accepted tree contains 10,854 Lean files under JainFirst; the separate JainFirst.lean umbrella is additional.

## Root set

All names below have the prefix JainFirst.Unconditional.ContinuationNativeContinuity:

- Audit
- Core
- Interfaces
- Families
- Paper
- EquationAdapter
- RetainedAdapter
- PaperAdapter
- CoherentAdapter

## Closure construction and checks

The pinned controller does not contain a Python import parser. It invokes the exact Lean compiler with --src-deps for owned ordering and --deps for each strict-check input set, then hashes the reported dependency artifacts and their companions. The imports_sha256 entries are direct import evidence; their absence alone was not treated as transitive exclusion.

The original strict-results file contains 110 successful compiler records. Starting from the nine roots, 109 of these records are reached; the separate Equation audit is not an imported dependency of the native roots. Their .olean project paths supplied the initial compiler-observed edges. Neither changed module occurs in any of the 110 direct input sets.

The remaining project graph was completed by reading immutable source blobs from the compared main tree. A bounded source-header reader removes nested Lean comments and string bodies, recognizes the explicit public/private/meta import qualifiers and import-all form, and requires each recognized import line to have one complete ordinary module identifier. An unrecognized import line or an absent project source aborts the calculation. Every fetched source body was checked against its Git blob identifier. No source was elaborated or built.

All 109 compiler-record source bodies were then read independently. Their SHA256 values equal the original strict records, and their parsed JainFirst import sets equal the compiler-observed project import sets exactly. Thus the source-header method is cross-checked against the actual compiler records throughout the reached producer scope.

The resulting fixed point has:

- 3,231 distinct JainFirst modules, including the nine roots;
- 10,950 distinct directed project-import edges;
- 109 compiler-record nodes and 3,122 additional source-derived nodes;
- zero unresolved project imports;
- zero reachable occurrences of either changed module.

Every target of every project edge belongs to that same finite set. Every reached path exists at both immutable commits. Every one of those 3,231 paths has exactly the same Git blob and 100644 file mode at the accepted checkout and compared main. No newly added main module is needed to close this graph.

The complete local canonical source-binding graph records each module's exact Git blob, UTF-8 byte count, SHA256, and sorted direct project-import list. It is 1,179,316 bytes, SHA256 c37cefdecf26635756ba24d1406d9a9346579993b52c0a5920887e0809a822b3. Its serialization uses sorted JSON keys, compact separators, UTF-8, and one final LF. This review binds that finite-graph calculation; the authoritative source bodies remain the immutable repository Git objects.

## Unchanged dependency controls

These files also have identical blobs and 100644 modes at both commits:

- JainFirst.lean: d9698a334082fdb1a8f05445b4f116aae9bb6c95
- tools/lean/ci.py: e54aab6a61d786c96d0ea94301f92240e4296ae5
- lean-toolchain: 00f848359b1cdaf7c12cd6b7acc5b4364752e154
- lakefile.toml: 8ca984471b85e5b56644f7aa12d55f988beb7f58
- lake-manifest.json: 91cb985e775b02a98ea5f72c4c696893702c6e03

## Applicability conclusion

The accepted roots, all reached project dependencies, and the toolchain/package/controller configuration are unchanged. The two peer modifications are outside the native import closure. Therefore they do not change the elaborated native inputs to which the accepted compiler, receipt, and complete semantic-audit reviews apply.

This is an independent source-applicability review, not a claim of a new compiler run or a new acceptance rule. Its comparison is pinned to the two commits above. No branch, ref, peer source, or existing evidence was modified.
