# Independent review of the finite auxiliary-export verifier correction

Reviewer: frontier. Candidate author: root.

Result: source review passes for the exact candidate below. The correction reconciles the checker with the already compiled exhaustive declaration inventory. It does not change Lean sources, the compiler run, the raw packet, the original mathematical contract, or any blueprint status. No candidate verifier was imported or executed during this review. Complete evidence acceptance remains pending actual re-verification of the unchanged packet.

## Exact candidate and retained versions

| Artifact | Git blob | SHA256 | Bytes |
| --- | --- | --- | ---: |
| New separately named verifier | f1155f193c4e709049da9c6c15518aaedda88627 | f1a76e8a9cc40f90b70a582a96ace878628167fe0bca715e81c5d98ae63a371e | 48328 |
| Exact finite inventory | db9afbe1104d15d33fb5a6650c15199906136941 | 5784dc87801ebb9e3d6aff4f7801f7a082501e725e5efdc57e8214188c5ca93c | 17684 |
| Retained previous parallel verifier | dab939993b4bb4db8bf29bcc54d321a3e6a2c18d | 92609d1333f8004b507b5be61d0f1373ca34633db8f95a03d809da84bf08aaa6 | 28066 |
| Retained original standard verifier | 54208b7eb80aee99f8d814911dfced2930f915af | fe3d6564e82d3daa8e5659a811cf19d1728cb1ced75df8170dedfd657356f3d2 | 27966 |

The new file is named continuation_preglue_verify_parallel_exports_69a1.py. The old verifier files remain unchanged. I fetched the new verifier and inventory as immutable Git blobs and recomputed both Git blob SHA-1 and SHA256 from their exact UTF-8 contents.

## Independently recovered input

The original completed producer is run 48515247291, attempt 1, job 149043525707, genuine push head/compiled source b10eb80dce8dbda315c1ee2ddd474a6db25a0314. Its original complete job log is Git blob 975c93d4068715489294de665b736f9e2df376ae, 620,605 UTF-8 bytes, SHA256 625b13681ac83e4c6a12089f831a0b8baf273cf79b4263cf75355a69c34a96d6.

I independently read and hashed that complete local log. I selected only lines whose timestamp is followed immediately by a CONTINUATION_PREGLUE_CLOSENESS marker, excluding the earlier info-prefixed incremental replay. This reconstructs the 206,520-byte bare-marker derivative exactly, SHA256 971fd394fae910bfd03a04f1fbe7b77341c0aff0705565933226599dca5d77e3.

The derivative has 42 PUBLIC rows, 8 CONTRACT rows, 221 AXIOMS rows, 16 ORIGIN rows and one TOTAL row. The actual total reports 77 exported declarations and 144 private declarations. The complete checkpoint and fresh-Audit receipt must still bind these same rows before final acceptance; this source review does not replace that binding.

From those original rows I independently selected precisely the 35 exported, non-required declarations. I compared all fields with the embedded new-verifier map and the separate root inventory. They are identical, including name, module, kind, type_fingerprint, private/exported/required_public flags, unsafe/partial flags, and the recursive axioms array.

I also fetched paper_review's independently reconciled inventory, blob 92004eaf24440b55e9a63ce07366f876483c15b8, SHA256 5cd8d6eaca17ba5a4fb68bc1a42cf216f05a50d96cd1d0605f455d02864c1432. Its 35 exact rows match my extraction as well. Sorting those rows by module/name and serializing as compact sorted-key JSON with no trailing newline independently reproduces SHA256 b322e746c9e269bdf31a68eddafb69a3e2640affebfee92f86551fe198720e8b.

## Why the original check failed

The Lean Audit intentionally scans every actual-origin declaration, including compiler-generated auxiliaries and local instance declarations. It separately marks the 42 selected mathematical public heads. The previous Python verifier required every exported nonprivate declaration to be one of those 42 selected heads, and therefore rejected the additional 35 declarations even though the exhaustive Audit had included and checked them.

This is an incomplete reviewed-export inventory in the external checker. No unproved Lean theorem or changed mathematical premise is implicated by this failure. All 35 exact observed rows are safe, nonpartial, nonprivate, not axioms, and have recursive axioms contained in propext, Classical.choice and Quot.sound.

## Source reconciliation

The extra declarations comprise 31 theorems and four definitions: four equation theorems, 25 proof auxiliaries, two match auxiliaries, and four explicit local instance declarations.

| Actual emitting origin | Count | Source reconciliation |
| --- | ---: | --- |
| NativeControl | 1 | simpa [slice] at source lines 177/226 requests the equation of imported ContinuationChordMatching.slice, defined in ContinuationChordMatching/Neck.lean at line 72. |
| PreglueValues | 3 | Formula/splice simplification at source lines 97/119 requests positiveFormula, positiveSplice and negativeSplice equations. Their definitions occur in ContinuationBreakingPreglue/Splice.lean at lines 94, 89 and 78. |
| NativeConfinement | 1 | Proof auxiliary of the expanded NativeBreakingConfinement definition at line 38. |
| CompactControl | 3 | Proof auxiliaries of CompactBreakingConfinement at line 37. |
| MovingControl | 6 | Proof auxiliaries of MovingBreakingConfinement at line 59, retaining its exact moving tracks and endpoint data. |
| PaperControl | 8 | The explicit local ChartedSpace and IsManifold declarations at lines 60/63, their proof auxiliaries, and the PaperBreakingConfinement definition/match beginning at lines 71/72. |
| NativeProperty | 1 | Proof auxiliary of the expanded NativeBreakingPreglueCloseness definition at line 36. |
| Paper | 12 | Compact, moving and paper property auxiliaries at lines 49, 82 and 121, the explicit local instances at lines 110/113, and the full match beginning at line 122. |

I independently inspected these source anchors. The four equation lemmas retain their actual emitting origins NativeControl/PreglueValues even though their names lie in imported-definition namespaces. Namespace prefixes are not used as a substitute for the compiler's actual-origin information.

The two ChartedSpace declarations are definitions and the two IsManifold declarations are theorems. The other two extra definitions are match auxiliaries. All 25 proof auxiliaries are theorems. This accounts for all 35 entries without an unexplained export.

The Audit prints full types for the 42 required heads and expanded bodies for the eight contract definitions; I independently read all eight bodies and the final native/paper/convergence producer types. It does not print full auxiliary types or bodies. The auxiliary review therefore uses their exact compiler-reported fingerprints and recursive axioms together with their authenticated source and actual compiled-origin binding. Fingerprints alone are not proof evidence.

## Exact code-delta check

I removed only the inserted finite constant, restored the former export guard, and removed the new exact-completeness check. The result equals the old 92609d13 verifier byte-for-byte. There are no other code, source-pin, provider, workflow, compiler, receipt, or freshness changes.

I independently parsed the old and new files with Python ast.parse without importing or executing either file. Their function sets are identical. Only check_audit changes; the other nine function ASTs are identical.

The embedded JSON also round-trips byte-for-byte through canonical indentation, preventing an overlooked duplicate-key or noncanonical extra entry in the reviewed literal. Its exact 35-entry map equals the independently extracted original rows.

## Behavior of the corrected guard

The corrected export guard permits a declaration only if it is one of the unchanged 42 required heads or its complete row equals the one exact reviewed auxiliary row for that name. A subsequent check requires exactly 35 auxiliary entries, disjointness from the 42 required heads, and presence of every exact auxiliary row in the actual scan.

Consequently, an unlisted extra export still fails. A missing auxiliary or any changed name, origin, kind, fingerprint, flag, axiom array, or extra row field fails. The correction is not a generated-name, namespace, prefix, suffix, or arbitrary-export exemption.

All original exhaustive checks remain: duplicate detection; actual-origin membership; rejection of new axioms, unsafe and partial declarations; private-name/flag consistency; recursive standard-three-axiom closure; mandatory public heads and expanded contracts; complete origin and global totals; original source/controller/compiler/provider identity; exact contribution; all 17 fresh roots and 102 fresh output companions; source-stable inherited inputs; and author-separated source review.

The same raw packet must be rechecked. The original failed hosted report and original verifier are to be retained as part of the review history. A new successful mechanical report will still require independent original-contract and evidence review before acceptance.

## Mathematical boundary retained

The action's acceptance basis remains the universal supplied-pair native/paper result: the original w, centre, u, a, C and R are retained, both signs and all nine paper constructors are covered, original smooth readings and total-energy convergence remain inputs, and the conclusion is the original whole-map distance tending to zero. The final paper producer adds no residual-mass or confinement premise.

The quotient convenience adapters retain their existential-witness scope. They do not equate the extracted representative with an independently preselected different strip. The blueprint action remains Conditional on the same two unfinished original producer inputs while retaining all four original prerequisites.

Recommendation: use this exact separately reviewed candidate for root's intended re-verification of the unchanged recovered packet. No further source or gate change is needed for the reported auxiliary-export rejection.
