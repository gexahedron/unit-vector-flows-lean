# Independent source and mathematical contract review

Decision: **PASS — source/math only**. No remaining source-level mathematical or contract gap, or definite Lean API mismatch, was found for the exact final bytes below. Owner-run native diagnostics were inspected read-only; they do not grant qualified compiler/artifact, Linux, compactification or blueprint acceptance.

The reviewer is independent agent `/root/frontier_review/anchored_identification_review`; implementation author: `frontier_review`. This reviewer authored none of the implementation, made zero compiler/Lean/audit calls and zero COW operations, and changed only this report and its JSON companion.

## Exact final binding

Contract: `contract.md`, SHA-256 `0ed3588972ff210f759ee9f7dd27e5614dbf4ef949ded095bd450bd013d410b5` (unchanged).

| Source | SHA-256 |
| --- | --- |
| `SourceIndex.lean` | `7f45010ff49a0d19b3f77940d96a1594a84cf041cd25c9fb5141a08eac4b5f02` |
| `Main.lean` | `cfeb1d1b3c740eef2cd3b704b46c91af2a224d22e3654a9d212dfc6dec17effc` |
| `Check.lean` | `9312fc3f3692ce68bbfb28d92b832c7cf50387614882dceb7f672777dde5812a` |
| `Audit.lean` | `520dcf23b9f5ff19428fa058aa510708fe8c2b45941d49e7fcef9f666cb279f4` |

The dependency is PR172 commit `51716c2e149f024459603d91325bdc99246f64f1`. All four source hashes and the contract hash were independently recalculated; `source-hashes.json`, the native summary and archived source copies agree.

## Mechanical repairs preserve the reviewed mathematics

Deleting exactly the added `import all JainFirst.Unconditional.Extraction.Interface` line recovers prior SourceIndex SHA-256 `f8e193490b79d687351b8c728609d0e4c17b8ce9e790d41efdd1dd9b7800ca1e`. Deleting exactly `import all JainFirst.Unconditional.Extraction.FaceAssembly` recovers prior Main SHA-256 `c48ff0dba417ae03a474dbf9b45e7b0be0cca76f688e1f573b7af40b42c46cab`. These expose the existing non-exposed `admissible` and `faceMap` bodies required for their original reductions; no definition, theorem statement or proof body changed.

Reversing exactly `hRate → _hRate`, `hδ → _hδ`, `hPacket → _hPacket` and `hRelative → _hRelative` in the Check theorem head recovers prior SHA-256 `635dbcfa90ca8e98fc03293e9ca2a2601ee62f884781648a846a4584a967fff5`. The entire proof body and every existential field/type are preserved. This is alpha-renaming for unused-name lint, with no mathematical weakening. Audit is unchanged.

## Actual source, class model and same given limit

`SourceIndex.lean:46–60` transfers the actual class-subtype interval model through the original restricted quotient homeomorphism. Its subtype construction agrees with existing `StratumTransport`; `.2` of `localOpenModel_homeomorph` has the required direction, and `Subtype.ext hy` compares the correct underlying points. The resulting proofs are definitionally in the original stage/trine native class subspaces.

At `SourceIndex.lean:89–110` and `:131–142`, v is exactly `toStrip … u`. The source equality follows from actual `Extraction.admissible` membership and `quotientHomeomorph_apply` on the same u. No alternative physical strip representative is selected. Existing representative-wise chart lemmas give the exact supplied base derivative at Q.center, proper retained selected-section index, and trine certified transport/tails/spatial index two. No separate source-index-two axiom is assumed.

`Main.lean:122–142` and `:177–187` apply PR172 `full_forget` and `full_root_output` to the same sequence and quotient. Native-bubble and empty/proper stage splits are exhaustive. Existing classifiers supply equality to the **given lim**, with `hf.symm` giving `faceMap f = lim`. All ordinary stages, including the protected empty stage, and original local trine geometry are covered. This is geometric quotient identification, without raw gauge transport.

The earlier bare `CodimensionOneFaces` namespace issue remains resolved by explicit `NativeInterface.CodimensionOneFaces` qualification.

## One packet and retained witnesses

`Check.lean:102–110` invokes the old common selector once and returns its entire original outer conclusion: cap/rate/positive δ/F/aL, whole packet, local index system, relative law, base cap, all-member weight, base nondegeneracy/admissibility/regular charts, original hAcc/hOff and exact base-index calibration.

For each seed P₀, `Check.lean:114` chooses P once through `mixedRegularityAll` at the same F/aL/δ, preserving non-height-stage data. The same P is used at every stage. Its Q at `:119–122` is literally `retainedBaseProductChoice … hAcc hOff` and is registered using the same packet/relative evidence. The all-strips-to-retained-regularity projection is correct.

## Exhaustive audit design and supplied diagnostic rows

The Audit source design inventories three actual implementation origins and requires six public heads: five theorems and one definition. It checks distinct names/owners, actual origin, export visibility, kind and closed elaborated required-head types; enumerates every actual-origin constant, including private helpers, local instances and generated declarations; and applies recursive `collectAxioms` to every owned constant, rejecting anything outside `propext`, `Classical.choice`, `Quot.sound`. Lean 4.36 collection uses a private environment internally.

This reviewer did not execute Audit. The supplied owner-run archive was read in place: all 42 archive-member hashes, four archived log hashes and final archived sources were verified; parsing archived Audit.log exactly reproduces audit.json. Its rows reconcile to three origins, eleven declarations, one private declaration, ten exports and six required public heads (five theorems, one definition), with only Std3 axioms. Pretty-printed types and fingerprints remain inspection aids, not lossless kernel-type artifacts.

## Owner-run native diagnostics and pending qualification

The supplied producer receipt has exit code 0 and inherited inputs_stable=true. All four fresh native roots report pass: SourceIndex 35.51 s, Main 20.61 s, Check 21.86 s and Audit 21.63 s; twenty-one existing dependency checks also passed. These are owner-run observations on an **unqualified inherited private COW basis**, not this reviewer's compiler work or qualified acceptance.

The receipt archive has 4,107,949 bytes and SHA-256 `b0f1fae04e2bdc04c2968e0d8e0dbb1afc4692da41e6a87b892f88578279c032`. Summary SHA-256: `b7e8e5f9c00d285e00c0af8b45477de8ddcefbd1034becabd6fd2328392290fb`; audit view SHA-256: `836248fb7c731d439eb427c8773c65a030c65424d5198c91b331d2c56a333d53`. Original run: `.lean-ci/rooted-boundary-exhaustion-native-20261209/run-1796852519667240000`. Binary outputs are not in the archive, so their recorded hashes were not independently recomputed. Qualified Linux validation remains pending.

## Contract limits

The contribution imports no PR178 source and leaves old weak convergence, rerooting negative results and old acceptance interfaces unchanged. It proves only the anchored given-boundary implication. It does not assert raw representative/infinity transport, anchored extraction for arbitrary sequences, an admissible approaching sequence for every face, interior equivalence, topology/collars or universal compactness. No artifact, compactification or blueprint action is accepted or promoted by this review.
