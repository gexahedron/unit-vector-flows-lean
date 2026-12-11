# Independent review: compact topology candidate dependency rebind

PASS for the exact bounded provenance update. No own-source adaptation, compiler acceptance, or activation is asserted.

I read the complete delta973ed5fb7965739644334360560af7a8d91191ce and pure resolverace5e959545d5362bb8e9a83161695a473ee2143. The input is the already-reviewed clock-resolved inventory: JSON.stringify of the inventory returned by9bb11e28d365b1fa4a478d84347fb238c94912fc on5559e0f671ba5509280dfcd394787f1f7e916466,40b8f3cd15ea476c83a1593abb68fd5f3bde0922 and15c0cfb9272815f0a7722491dff6b2923cc5ef5b.

One actual replay returned SHA2565261023e71da6ec7c1345742ba9eda4915ac5061b21a25c6b4ca3f52c6798283 and344940 UTF8 bytes, exactly matching author replayfb5e140aa9d9fed3db991316c65b9312c38607e4. I separately assembled the permitted field updates without calling the resolver's internal apply routine and obtained the identical full in-memory object.

## Source and mutation checks

- All13 unique changed prerequisites were checked against their historical inventory rows and directly fetched candidate files:10 geometry sources at035be677e113bfc8c5a4f16e5f58c9438787feaa and3 forest sources ata3492f0be0d14dac68662aea4504881d12eef43b. Every old/new Git blob and supplied source SHA256 matched.
- All31 direct dependencies were fetched at their newly recorded exact refs and matched their blob and character-count metadata. The partition is precisely5 geometry,8 forest and18 main. Only4 direct blob/count pairs change: NearestExtraction, ParentJunctionCertificate, CutStateGeometry and FrozenCoefficientLabels.
- The excluded parent-certificate partition entry receives the same reviewed5a2370e616d37422f05a5ddbec9be929d261cd4e blob as its direct dependency row.
- All15 own source rows,45 public obligations,7 material obligations,14 private obligations and16-root scope are exactly unchanged. External imports, runtime acceptance requirements, semantic scope and all other unrelated fields are preserved.
- The only additional metadata is the explicit source-baseline/provenance overlay, candidate dependency record, and descriptive pending status. The resolver performs only pure JSON copying, exact hash/size checks and the declared bounded assignments.

I read root carry-forward receipt efef3b59bb7f73a5dcdef560fb4db870cac8da10, binding main955a0083379ff33fa7b0405ab27ae731784b13f3 to0c258c123bd967353161a9765d81e59d5897c792 with exact unchanged Lean/control/pin roots. The18 main direct files were additionally checked at0c258 here. The candidate graph summary is carried as author provenance; this review does not repeat its full graph traversal. The separate call-site semantic findingc2dac4e5bc1ccb47a6d6197b07693739a6f89d69 remains applicable.

## Acceptance boundary

The delta explicitly marks every changed prerequisite unaccepted. Compiler acceptance and activation flags remain false, and the output requires actual accepted forest/geometry evidence, exact publication-tree rebindings, and the separate topology strict audit before activation.

No old fixtures, full-scope audit suite, source edits, branch updates, launchers, or publication were performed. The resolved inventory and graph were not uploaded. Detailed bounded independent record: 076552561eae38808439133049366cccd3c73436.
