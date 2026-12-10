# Independent eighth-candidate tree, source-map and control review

Decision: PASS for the complete bounded source/control delta. This is not a compilation, fresh-gate, exhaustive-audit or mathematical-acceptance decision.

This extends seventh review db8b0cd55629978f580cc32a897711c427354404. The 107 unchanged source bodies are covered by that review chain and exact tree/map equality; they were not redundantly downloaded and rehashed here.

## Git identities and parents

| Object | Commit | Tree |
| --- | --- | --- |
| Seventh validation parent | 0bcc229298b1eec89873ece5bc36d3c7486a9c3f | 31f7b3ab9e5270e9c48b7fa7005179603765a70b |
| Eighth validation head | 80324213d30a46a4715e3713d9fb47192de17345 | c1533ec106ec41cc01df1b657f52fce35c7db792 |
| Actual prospective PR integration | 0bc673be8fd55db2a785378c2b56da6a071ad8cb | c1533ec106ec41cc01df1b657f52fce35c7db792 |
| New isolated coherent repair | 534daa4cb0c2d53408b2973c7d3ee602b949f187 | 4ac3158e1b4291d3d300525f0089ae53029f706e |
| New owned source checkpoint | 0400500d6c9b0731db78712380c1364359d945ad | c31430cebf06ef0083dd2294fdfa6f66ed66c025 |

I fetched all new commit objects. The eighth head has the seventh head as its sole parent. PR #197 reported that exact head and frozen base d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231. Its prospective integration's complete tree equals the eighth head's tree, and its two ordered parents are exactly that frozen base and the eighth head.

The coherent repair's sole parent is 289851a9c6cb014343b0222270956080baf2e03f, tree 5dbbc6627b198bc0d47a4472bc8cce3d7eb66e99. The owned checkpoint's sole parent is 24ba5b431db0004f4b524c159164838df0ce61ac, tree 498ad00606d46745bde5b459e9cfd7add7e9f30e. This review confirms those immutable commit objects, not publication of any primary branch ref.

## Complete bounded leaf comparison

Every changed subtree was descended with nonrecursive Git tree objects; truncated responses were rejected. The validation comparison visited eight changed tree pairs and found exactly these four leaves:

| Path suffix | New Git blob | UTF-8 bytes | SHA-256 |
| --- | --- | ---: | --- |
| ContinuationCoherentCorrections/PhaseContinuity.lean | 2829cc2baac66180437a098d335ecf924cc51072 | 15004 | 473a48448fa86e0c13f2ea2a4fc710bfa30a7930e3d882012b02351943d9a5ca |
| ContinuationCoherentCorrections/PhaseFinite.lean | 244e98cb0505b1b80783ddaedac56b09b4e25f72 | 6631 | 7f1fb2728796e6cb1e8207dada83f6b0ac671bfdd5e87ba47d92c8922c0ad341 |
| ContinuationNativeContinuity/CoherentAdapter.lean | 05a7946d4aedbc51f29261d2ef880f93a78e83e0 | 11321 | 60dff0aaf6fbee2b40bf5bd952d7ecb1f544d6105793b4a85cb0ae3ae034517f |
| frozen-validation-static-inputs-v7.json | 5668f52823fc26503b1f4c01aa962dfcf86aa4fd | 62204 | 00c1ada0aac09c8c3c1badb1f3b8583709bd58a421a59e4486448f2ecc629115 |

Lean paths are under JainFirst/Unconditional/. The static document is an addition under docs/validation/continuation-native-continuity-440d/. There are no deletions, mode changes, skipped changed subtrees or capped-comparison assumptions.

The isolated coherent commit comparison visited four changed tree pairs and found exactly the two PhaseContinuity/PhaseFinite replacements. The owned checkpoint comparison visited four changed tree pairs and found only the one CoherentAdapter replacement. All byte/hash bindings above were checked from the exact fetched bodies.

## Mathematical-source delta and independent review

PhaseContinuity changes exactly three unique locations: the already exercised unfolding is followed by direct dite_eq_left R.property; the deprecated ContinuousLinearMap.zero_apply is replaced by zero_apply; and the unused index inside the shift Pi type is renamed i to _i. The original physicalPhaseExtension definition and selected functional are unchanged.

I prepared that candidate, so its mathematical source approval is supplied by the separate independent reviewer ci_monitor, not by this tree review. Its review is blob 9e9e5f680af7afcc1b3e2ac2b883cafeb541c917, 2821 bytes, SHA-256 ee1c94de2627f0b209f0f529cd501bfeaa18c81d62b0dd8ed1afbb68a0ee947a. The authored scope note is 576a219fe09ef810c25052c96dec1b5aa1c2f291.

For PhaseFinite and owned CoherentAdapter I independently compared both whole files. Each candidate has exactly one extra ASCII underscore: shift : ∀ i, ℝ → ℝ becomes shift : ∀ _i, ℝ → ℝ. Their proof bodies and all other bytes are identical. The outer shift argument and every use shift i are unchanged. The Pi types are alpha-equivalent; the written binder text does change, and no unchanged expression fingerprint is assumed.

The two-index independent review is blob 49d2081fdae0548e83ce5c6cefaa5d969fe83235, 2452 bytes, SHA-256 8bbc9b7334051aa98b7cf0d027b9761bc85085ede95ff13b1d7fd57ed4326151. Both independent review bodies were fetched and rehashed. The PhaseFinite/CoherentAdapter edits are explicitly prospective linter repairs grounded in the observed PhaseContinuity warning; no captured compiler diagnostic for those two modules is asserted.

No premise, state selection, phase, gauge, region, common threshold, constant, conclusion, proof option, import or resource limit changes.

## Complete static-map reconciliation

The v7 document was independently parsed and compared with the complete v6 map. Both contain the same exact 110 source keys. Exactly the three Lean paths above change Git blob and SHA-256; the other 107 body identities remain equal. Every source_bindings source_sha256 equals its separate source_sha256 entry.

All eleven coherent source_commit labels now name 534daa4cb0c2d53408b2973c7d3ee602b949f187. All nine owned bindings now explicitly name 0400500d6c9b0731db78712380c1364359d945ad. I checked every one of those 20 Git blob IDs against the corresponding new commit's complete namespace directory tree, in addition to the bounded parent comparisons.

The document adds the explicit owned CoherentAdapter override and retains original_owned_source_commit 1045d46ca0e69beb9ca1e0b72592a1c32690acad. It appends the two coherent overrides while retaining the previous five override entries and the original coherent source fad1dfdc9ab55bcd47ef39905b62b969df99fc2f.

The expected 110 roots, nine owned modules, singleton ContinuationNativeContinuity.Audit, original action, frozen baseline, compiler/platform/configuration identity, workflow and donor are unchanged. The workflow remains blob 376b099d444a2f1beb703ad346ab1785713a246c, SHA-256 0dd21ccd4aefeb0e75e15a04864e67eecfffe830e1b4f0c282b75013f579467b. Common ci.py e54aab6a61d786c96d0ea94301f92240e4296ae5 and lean_gate.py 6ca3bf0ddf9629f721a4c1c494534d33da641d4b are unchanged by the complete tree comparison.

## Remaining actual evidence

The prospective integration/source identity is now bound. The workflow's actual checkout, printed plan and producer identity, complete fresh receipts, owned full-type/body and recursive-axiom audit, import provenance and original-contract evidence still require their real successful execution and review. This static map is not a runnable completed-producer pin set.

No branch ref, peer branch, workflow, mathematical record or artifact was modified by this reviewer. Only this immutable review blob is prepared for the parent's documentation checkpoint.
