# Durable V8 verifier-log recovery

This data-only JavaScript helper recovers the exact ten-stream protocol emitted
by the reviewed verifier at 458fa3e79a0b681196bc48ed058df600e952ceed. It requires
no Node, imports, network, filesystem, crypto, TextDecoder, TextEncoder, atob
or btoa. It does not execute recovered documents or archive contents.

The checkpoint has primary 0c070b3b27c54d20a9cc7100c03f48070f520959 as its sole
parent. Only this note and recover_verifier_log_0b33.js are added under the
dated owned evidence prefix. It changes no verifier, proof, gate, workflow,
active integration, primary or main ref and triggers no CI.

Helper SHA256: 84437a5d9de8c19d4febec25e61162e896ebe6c88c15170f9c925e6201700e83
Reviewed Python verifier SHA256:
dd99344196adeabf827094f6520b4be2738eed1f38f2c75ed36dfa569ada1eba

## Usage after a tool-runtime reset

Fetch recover_verifier_log_0b33.js at its reviewed immutable Git commit, retain
the exact returned text, and evaluate only that trusted helper source:

    const codec = new Function(helperText + "\nreturn PhaseArtifactLog0b33;")();
    if (codec.sha256(codec.utf8Encode(helperText)) !== expectedHelperSha256)
      throw new Error("Reviewed helper source differs");
    const recovered = codec.recover(originalVerifierJobLog, {
      pinsText: exactReviewedPinsJsonText,
      verifier: independentlyObservedVerifierIdentity,
      expectedLogSha256: independentlyRecordedJobLogSha256
    });
    store("phase_verified_recovery", recovered);
    text({bindings: recovered.bindings, sourceGraph: recovered.report.source_graph});

The optional expectedLogSha256 binds an independently recorded digest. The
helper always returns its computed logSha256. Supply unmodified original
log and pins-file text; do not trim them. The verifier identity is required
and must contain exactly its real GITHUB_REPOSITORY, GITHUB_REF, GITHUB_SHA,
GITHUB_WORKFLOW_SHA, GITHUB_RUN_ID, GITHUB_RUN_ATTEMPT and GITHUB_EVENT_NAME.
The latter IDs are strings matching actual workflow metadata. Never substitute
producer identities into those fields.

The exact decoded UTF-8 documents are returned in recovered.documents under
the original stream names; recovered.bindings records every byte length,
SHA256 and chunk count. Both are serializable for functions.store. A later
runtime reset can be handled by fetching this durable helper and reprocessing
the original saved/fetched log. Never evaluate any recovered document.

For full type/body/origin/axiom review, read:

    recovered.documents[
      "run/logs/JainFirst.Unconditional.ContinuationPhysicalPhase.EquationIntegrationAudit.log"
    ]

For exact current-main dependency membership, read:

    recovered.documents["verification/producer-source-graph.json"]

These are complete verified transport strings, with the same original byte
hash after UTF-8 re-encoding. The helper's parseJson rejects duplicate keys
and unsafe numeric integers. Preserve audit fingerprints and other large
integer tokens as original text instead of silently rounding them through
ordinary JSON.parse.

## Fail-closed transport checks

UTF-8 decoding rejects overlong, truncated, surrogate, out-of-range and
invalid continuation sequences. Encoding rejects unpaired UTF-16 surrogates.
Base64 requires canonical alphabet, padding, length and zero padding bits.
SHA256 is implemented directly with 32-bit operations.

Recovery requires one initial report, then precisely the ten streams in the
reviewed verifier's order, then exactly one final marker. Both bare protocol
lines and GitHub's UTC timestamp-prefixed lines are supported. Missing,
duplicate, reordered, unexpected or post-final frames are rejected. Every
chunk and stream must have its exact index, length, count and SHA256, including
the 3072-byte chunk size and final partial chunk. The whole manifest and
source-graph hashes must also match the report.

Real producer pins and independently observed verifier identity are required.
The report's reviewed script SHA, source/run/artifact identities, 35/210
fresh-output counts and 265/57/34/1 audit counts are checked. Producer and
verifier runs must be distinct. The report and final marker must retain
pending independent mathematical review and full_action_acceptance:false.
The compiler binary and omitted dependency bodies remain explicitly
unrehashed. Transport recovery does not rerun archive verification, Lean,
source-graph reconstruction, artifact admission or mathematical review.

## Executed V8 tests

All 38 tests passed in functions V8 on 2026-12-09. The reviewed
Python source was fetched at exact 458fa3e7, Git blob
42b27a3d0c31becea369afaa6bc6ecf82f6dc08d, and its independently reviewed SHA256
was reproduced.

The SHA256 tests use the known empty, abc and NIST 56-byte
abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq vectors. RFC4648
Base64 vectors cover zero through six input bytes. The Unicode test covers
NUL, ASCII, mathematical symbols, supplementary-plane characters, combining
marks and BOM. A supplementary character is deliberately split across a
3072-byte protocol boundary.

A complete synthetic ten-stream fixture and its timestamped variant round-trip
exactly. Negative tests reject malformed UTF-8/Base64, duplicate JSON keys,
unsafe integers, missing final/chunk frames, duplicates, wrong chunk and
whole-stream hashes, lengths, indices, stream ordering/counts, post-final
data, changed acceptance, mismatched verifier identity and mismatched log hash.

The fixture is explicitly synthetic inside selfTest. Its small dummy IDs are
test-only, are never emitted as producer evidence and must never be copied
into pins.json. These tests recovered no actual successful producer transcript.
No artifact, compiler or mathematical acceptance follows from them.

To repeat the same functional checks with the exact reviewed Python source:

    const tests = codec.selfTest(exactReviewedPythonVerifierSource);
    text(tests);

The test result remains syntheticFixtureOnly:true,
actualProducerTranscriptRecovered:false, mathematicalReview:"pending" and
fullActionAcceptance:false.
