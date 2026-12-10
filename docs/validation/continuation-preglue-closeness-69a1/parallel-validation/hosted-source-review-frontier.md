# Independent source review: exact parallel-producer hosted evidence variant

Reviewer: frontier, independent of the candidate author paper_review.

Status: source review passed for the exact bytes below. This is not a workflow execution receipt, a successful compiler result, a packet-verification result, mathematical acceptance, or authorization to activate the candidate. The configuration remains inactive; root retains publication, activation, and acceptance decisions.

## Immutable candidate

| Role | Git blob | SHA256 | UTF-8 bytes |
| --- | --- | --- | ---: |
| Hosted orchestrator | 19e07dfcedec248d426d668b68c3edd1420dc955 | ca5e31ce50394203bd34c966f1ed7859768bf8edb11934414df3a0d6f5ec89e3 | 10586 |
| Hosted workflow | 5c8ebfa383343ac817d20d2fd373bb6bc2551bf6 | 8832547efdd041ec8b48c1c01f50fb42a287edf9b989967ab14ef5b085f11345 | 5394 |
| Inactive configuration | 23177f1ef9e849380fdcaa78069279fc0fef9845 | aaf2d7e2fedd8e9ca47bd468c30e329fd19f3a401230fdede0369debaf588f7a | 2648 |
| Unchanged collector | d42f550d2fc2da8cf2e63a38229c272e391d4fe7 | 64f2ee9bbbf5d4f77934bc1a24d4e95b4b260663c08094fc7e00320fab5b7fd8 | 16606 |
| Unchanged optional blob exporter | 32e2ea437c4533626bba8eace2a7de23141e4e31 | 94422798305222ea3799c8232fa4f5a28bc2b5033b37adf342f867c1cd3a9cca | 8901 |
| Separately named parallel verifier | dab939993b4bb4db8bf29bcc54d321a3e6a2c18d | 92609d1333f8004b507b5be61d0f1373ca34633db8f95a03d809da84bf08aaa6 | 28066 |

The candidate index is blob f2d117919da62526e731bc69b7a250d63e2d2a56, SHA256 38b269557920311ecc24cbc39912b4cfacaa18fcf3114f1c8e5bec537033d3db. Its provenance note is blob 4fcf2db9378c99716f7c6a700295962b5f2008f1, SHA256 3c4fd529e407d3c61f08dbe997786e5c389a5e2a152f7c07bfb0a2d576846071.

I fetched all six source blobs independently, recomputed their Git blob SHA-1 and SHA256 from the exact UTF-8 bytes, and checked the candidate index and all five configured tool hashes against those measured bytes.

## Exact delta from the previously reviewed hosted wrapper

The previous hosted-wrapper source review is blob 80d7355a88614bf1d5b3b146e0c05a48dbafb28e, SHA256 d7f09e6565587e3ce9e412b49701f0b67bb3eda2539f76fac7ba3eb768e8bee2. I fetched the previous orchestrator, workflow, and configuration as immutable blobs and independently compared the new bytes.

The four declared orchestrator substitutions reconstruct the new orchestrator exactly. They change the verifier path and its fixed hash, replace the configuration event check by push plus one exact run/attempt/job/head/compiled-source guard, and replace the provider event check by push plus the exact producer branch. No other orchestrator code changes.

The six declared workflow substitutions reconstruct the new workflow exactly. They change the display name, isolated trigger branch, concurrency name, both verifier checkout paths, the verification-step label, and add exactly the helper preflight script and helper config to the compiled-source checkout. The workflow permissions, job separation, checkout credential policy, collector invocation, bounded raw-packet preservation, report preservation, optional exporter invocation, and cancellation policy are unchanged.

The configuration retains the same schema, repository, complete contribution, and inactive flags. It now identifies one genuine push producer and rebonds the changed tool hashes. Artifact ID and digest remain null; ready remains false; optional blob transport remains false.

The separately named parallel verifier was already independently reviewed. I rechecked its difference against the original standard verifier fe3d6564e82d3daa8e5659a811cf19d1728cb1ced75df8170dedfd657356f3d2: only the reviewed producer-workflow SHA changes to e7254a2b37593ce3c2e9825e9a011ff8881a3cd58b003c313e8eccb0a78b0208, the event guard becomes push, and a compiled-source-equals-pushed-head requirement is added. All source, compiler, strict/fresh-output, audit, and independent-review checks remain unchanged. The original verifier is not overwritten.

## Genuine producer binding

The orchestrator now requires this literal tuple before collection can proceed:

- Repository: gexahedron/unit-vector-flows-lean.
- Run: 48515247291.
- Attempt: 1.
- Job: 149043525707.
- Event: push.
- Head and compiled source: b10eb80dce8dbda315c1ee2ddd474a6db25a0314.
- Producer branch: codex/continuation-preglue-checkpoint-parallel-69a1.
- Producer workflow path: .github/workflows/lean-ci.yml.

Both former pull-request guards are changed; the implementation does not retain a hidden PR-only guard and does not introduce a broad event allowlist. The compiled-source checkout is driven by the prepared exact pin, and review compares its actual Git HEAD to that pin.

The provider run must be completed and successful, belong to the fixed repository, use the exact branch/event/workflow, and match the run/attempt/head tuple. The selected job must have the exact configured ID, run/attempt/head, and successful completed status. The artifact ID and digest must match both the explicit configuration and the recovered packet, with an unexpired provider artifact bound to the same run and head. The independent verifier still binds the checkpoint's genuine GITHUB identity to these pins and requires the exact standard plan and compiled source.

Thus b10 is honestly recorded as a genuine push producer. The implementation-source ancestor 9f is not relabeled as the producer, and a prior failed donor's checkpoint cannot stand in for the new producer's artifact.

## Preserved mathematical and executable gates

The contribution remains continuation-maps--breaking-preglue-closeness, with the same 16 implementation roots and separate Audit root. The unchanged collector remains the only packet extraction path. The exact parallel verifier still requires all 17 fresh roots, 102 fresh output companions, 42 PUBLIC heads, 8 CONTRACT bodies, the complete declaration and axiom inventory over all 16 origins, the standard-three-axiom restriction, the original source hashes, exact compiler/configuration ABI, source-stable inherited inputs, fresh owned-import relationships, and author-separated source reviews.

No new confinement, energy, convergence, or representative-selection premise is introduced by this tooling variant. Final mathematical review still uses the universal supplied-pair native/paper result. Quotient convenience adapters keep their existential witness scope and do not identify an independently retained different representative.

Provider success, successful collection, a cache receipt, and a mechanical verifier pass each remain insufficient on their own for mathematical acceptance. The helper's output explicitly says independent review is required and mathematical acceptance is none.

## Permissions, preservation, and inactive boundary

The verification job has contents: read and actions: read. Both checkouts use persist-credentials: false. The source checkout includes the exact helper script and helper configuration in addition to the original proof/controller paths, without changing proof sources or running source-checkout code.

The raw bounded packet is uploaded before verification. Hosted review reports and verifier logs are preserved on failure. A failed collector or missing packet cannot become a verifier pass because review requires the exact packet and provider metadata and rejects missing files.

The optional writer remains a separate job with contents: write and actions: read, gated by the prepared explicit transport flag. Its unchanged exporter imports the preserved relative orchestrator module path; both producer and consumer agree on the config and input directories. The exporter validates every bounded input member and configured tool hash before issuing only fixed-repository Git-blob POSTs. It locally computes Git blob identities and checks the returned identities. It has no ref, tree, commit, PR, status, merge, cancellation, or blueprint mutation operation and cannot grant acceptance. In this reviewed configuration the flag is false.

The controller push trigger is separately named codex/verify-continuation-preglue-parallel-69a1; its concurrency group is distinct and cancel-in-progress remains false. It does not cancel either actual Lean producer.

## Independent checks actually performed

I reconstructed the complete changed orchestrator and workflow from the declared literal edits, verified exact replacement counts, compared the unchanged contribution and inactive configuration fields, and checked every configured executable hash against the fetched source bytes. I separately parsed all four Python files with ast.parse and parsed the workflow using YAML BaseLoader; I checked the exact permission maps, push branch, and disabled cancellation setting. These checks did not import or execute any candidate helper or contact its provider/download/export paths.

The local proof checkout remained clean. No proof source, active blueprint, controller ref, workflow, run, or peer branch was mutated by this review.

Result: no source, permission, path-coupling, or producer-binding mismatch found in this exact inactive candidate. Actual final source/artifact acceptance and any activation remain pending root's review of the genuine completed producer.
