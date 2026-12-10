# Independent referee: private-instance visibility repair after 0ef

**Verdict: approve the exact visibility-only source for one fresh trial. This is not seven-origin compiler or mathematical acceptance.**

## Exact candidate and failed producer

The reviewed file is `JainFirst/Unconditional/RelativeContinuationUniversal/RetainedCoefficients.lean`, 14,771 UTF-8 bytes, SHA256 `a8f03de32580b198474d867383771a7f10a98778bcb499a1a0ec891d6143851c`, Git blob `d01e82743b2e24735293151db74421ab73d8a059`. Its failed predecessor at proof commit `0ef1a49f1dea74d2c352736c9ea0cff7a90f1a2b` is 14,774 bytes, SHA256 `d09be32edf3fd382e61c58fbd6b7b0e7a02b2dad415037602320e1ff30838705`.

I independently fetched the provider artifact list for run 48534724998, then rehashed the complete local original ZIP, compressed inner TAR, selected archived source and full failed compiler log. Artifact 16404523367 is 30,072,412 bytes, SHA256 `5bf77b9c7a2f1e0bf25a048be82e71934730ee099d196cdaa92e50554ea45eb2`. Its 30,072,031-byte inner TAR has SHA256 `8c6ffb4d55f5db67e14058f1617e35860101caed3ecb7ba0afbb7a6e48107749`. The original 6,153,687-byte consumer log has SHA256 `cf9e5a917d27d572edf290c10129b87563742e6c460eb2efe1d87d8645e446ab`.

The archived strict results contain 43 passes, this consumer's failure with stable inputs and no output artifacts, and a blocked Audit. No Audit log exists. The archived source matches d09 exactly. Producer-event and proof-head identities remain separate in the original context. This independent check establishes the failure boundary; it does not duplicate the monitor's entire inherited/compiler/output byte qualification.

## What the raw failure establishes

The class goals at source lines 159 and 161 are identical: `NormedSpace ℝ (Parameter × (ReferenceJet (RemainingDart edge) × Fibre))`. The line-183 goal is `NormedSpace ℝ (ReferenceJet (RemainingDart edge))`. I parsed the four explicit arguments of each raw class application. None of the three raw goals contains a private semantic constant. All three goals equal the corresponding earlier 457 goals after consistent renaming of local `_uniq` identifiers.

The first two scalar dictionaries are the normed-field projection of `Real.denselyNormedField`; the third is `Real.normedField`. Their differing printed forms alone do not prove a dictionary mismatch. Likewise, the `termR²` and `termRD` notes concern current-module notation declarations that the error pretty-printer could not access. They do not justify additional semantic imports.

The later `hSmooth`, `hZero` and `hCore` mismatches compare the supplier's literal section with `P.sectionMap` after sectionMap itself has already failed elaboration. The hSmooth diagnostic names unexposed `Complex.instNorm` and `nhds`. I do not infer that those notes identify an independent remaining cause, nor that the visibility repair will necessarily resolve all conversions.

## Pinned compiler mechanism

I independently read the relevant Lean source at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`:

- [SynthInstance.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Meta/SynthInstance.lean), lines 222–228, filters a constant instance when `env.isExporting && !env.contains constName`. Its comment explicitly identifies private-instance exclusion from public scope.
- [MutualDef.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Elab/MutualDef.lean), lines 1217–1225, elaborates public declaration headers in exporting mode. Lines 1386–1397 retain that mode for exposed definition bodies.
- [Structure.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Elab/Structure.lean), lines 974–987 and 1013–1039, disable exporting for private fields, not the public packet fields used here.

The failed consumer explicitly marks its jet, jet-by-fibre and complete coefficient-domain helpers private. It needs those helpers while elaborating public structure fields and the exposed public sectionMap definition. The successful MovingAttachment supplier uses its private helpers inside a theorem proof; its public smoothness type explicitly provides the canonical state-by-parameter instance. Reusing its private visibility at the consumer's different elaboration boundary was therefore not justified by the supplier's success.

These source rules give a concrete reason for the narrow visibility trial. No new Lean execution or typeclass trace was run by this referee.

## Exact source preservation and audit coverage

My inverse replaces only the following three `public local instance` modifiers with their previous `private local instance` modifiers and reproduces every byte of d09:

1. `retainedConsumerReferenceJetNormedSpace`;
2. `retainedConsumerReferenceJetFibreNormedSpace`;
3. `retainedConsumerCoefficientDomainNormedSpace`.

The local instance registrations remain local. The canonical product/continuous-linear-map factory bodies are unchanged. Every import, option, remaining instance, packet field, public theorem statement, proof, and the literal sectionMap body is unchanged. This source change adds no mathematical hypothesis and makes no new selection of C, G, F, the weight, radius or section. Actual elaborated dictionary arguments still require examination in the successful output.

The archived Audit remains exactly SHA256 `2e939a6423474b41421fb1e8032402e416ed4b7c01eeee68663e58f3838d6a39`. Its inventory folds over all declarations with the seven actual implementation origins, regardless of private/public status, and checks recursive axioms for every one. Thus these newly public helpers remain covered without altering the required-head list or relaxing a guard. The required 24 public types, packet.mk supplemental type, complete sectionMap definition body, actual origins/kinds and permitted-axiom restrictions all remain mandatory.

The next acceptance gate is fresh successful compilation of all seven implementation roots and Audit, followed by complete actual 24+1+1 payload and original-contract review. The accepted six-origin result is unchanged; this failed seven-origin run and this source review do not promote the blueprint action.

## Local reproducibility records

`independent-failure-and-visibility.json`: 35,400 bytes, SHA256 `5d6f1fb35d94544053f6462cb22030f3d7036a42b9a4712f7a4ccd84d5de9b7d`.

`visibility-candidate-source-readback.json`: SHA256 `8d45b9f78e7c4336f4ebec7ec63cca9e813758550babf2960c2050fd2c1032fa`.

These records and the read-only Python verifier are under `/tmp/relative-universal-f0de/referee-0ef-failure/`. All checks above were read-only with respect to the project sources, Git refs, blueprint, compiler and active workflows.
