# Independent review: bounded approved-text blob publisher

Date: 2026-12-09  
Reviewer: claims/strip agent  
Verdict: approved for the exact source identities below and the five specified readable blob creations only.

## Exact reviewed inputs

| File | SHA256 |
|---|---|
| approved-blueprint-text-delta-ba51.json | ff8d3ec147b6f7fff438f3c50360fcd15d638cf1d7c1b72d0837261891e186fa |
| reconstruct_blueprint_text_delta_ba51.py | c7a7beccbff323625f9a2a7174bc3fa076df2754032f843f64e069088caa5e4b |
| publish_blueprint_text_blobs_ba51.py | ad0e25a01f07d709061099ddb5ecf3dc0835b3b7abc06012dc61025c67907175 |
| native-limit-text-publication-ba51.yml | 8e10c007630f9a2aa0de7d177e484f9d2917cd70b005a21fa35905d5d176db46 |

The package is 59,199 bytes of transparent JSON with literal UTF-8 edits. It is not a binary archive or encoded archive transport. The publisher pins that exact package digest and uses the decoder's bounded, duplicate-key-rejecting `load_package` entry point.

The immutable baseline is main `2aa025536fa72dcfb520f676bd63e180e673e5e2`, tree `012ad119fb255fd049c0d2b9cb0a05f25e367465`. The independently reviewed complete prepared tree is `521c2164b696da76f9e816f93feeba1c108fc052`, with exactly 115 changed files and preparation-inventory SHA256 `767e51243ebd5a6d496a31897d26462c5b86fea1ea6ddecbe7b4e78240053f7b`.

## Exact publication scope

The decoder and publisher independently hardcode the same five paths and original/target byte identities. The publisher's final tuples match the independently reviewed integration inventory exactly.

| Readable target | Bytes | Required Git blob |
|---|---:|---|
| blueprint/atomic/catalogue.json | 3,109,503 | 985189d210dfd0c40a108be9fc593b0c290500f7 |
| blueprint/evidence/complete-source-audit.json | 4,011,127 | 3c331e5f159898a3a908ce4f3d201ef776d3532c |
| blueprint/dependency_graph.svg | 1,784,752 | c6a89bce0a543b6ee4e7582438eb96be94eb84c7 |
| blueprint/index.html | 4,544,239 | 57a73d49e447f603ba8d4e379f52f34981c9729d |
| blueprint/frozen_layout.json | 5,871,945 | 23b90a1a4d1413a479777b4bc623ce9b6a59f2ca |

Each target also has a fixed SHA256 digest, checked before publication. No raw ZIP, archive part, compiled artifact, arbitrary path or extra record is admitted by the package or target allowlist.

## Decoder review

The JSON schema, exact keys, five-file order and unique path inventory are fixed. The baseline and prepared-tree identities are fixed as well. Loading rejects duplicate JSON keys and a package over 200,000 bytes.

Each edit has integer byte offsets and deletion length, an exact deletion digest and literal UTF-8 insertion text. Edits must be ordered, nonoverlapping and within the original file. Both edit boundaries must lie on UTF-8 code-point boundaries. Original and reconstructed files must decode as UTF-8; original text and inserts cannot contain NULs. Original and final byte counts, SHA256 hashes and Git blob identities are independently checked. The fixed final identities ensure that the package cannot silently substitute a different readable document.

The decoder performs no network or Git writes. Its optional command-line output directory must be new and receives only the five fixed relative paths, after every reconstruction has passed. Its optional full-tree check reads the existing prepared tree and verifies the exact 115-path change set, regular-file modes and all prepared Git blob identities.

I independently ran that read-only CLI with the actual base Git objects and exact preparation inventory. All five reconstructions passed with the expected byte counts and both hashes; the existing full prepared tree and all 115 entries passed. No output directory, network operation or repository modification was requested.

## Host publisher and workflow review

All five files are fetched from their pinned base Git blobs, reconstructed and validated before the first POST. Every outgoing payload is a UTF-8 string with `encoding: utf-8`. The actual bytes must match the fixed target size, SHA256 and Git blob tuple, and the returned creation SHA must equal that target Git blob.

The API helper can reach only this repository's `/git/blobs` endpoint. GET accepts a single validated 40-hex blob suffix; POST is restricted to the blob collection itself. There is no tree, commit, contents, branch or ref mutation endpoint. Publication is sequential.

The workflow triggers only on pushes to the verification branch for its own workflow or dedicated text-publication inputs. The job and Python entry point both check the repository and branch, and Python also checks the push event. Checkout uses the exact controller SHA and does not persist credentials. The GitHub token is confined to the publishing step's environment and the Authorization header. It is not printed, stored in the delta, or uploaded.

The workflow uses a separate concurrency group and a ten-minute job timeout. Its only uploaded output is the small publication receipt containing identities and provenance. The source files themselves are published solely as the five authorized immutable Git blobs. The report explicitly leaves integration-tree/ref checks to the maintainer.

## Bounded interface verification

I executed the actual pinned publisher with its actual decoder and package under an explicitly disabled-network harness. GitHub GET responses were replaced by reads of the exact local base Git objects; POST responses were replaced by receipt-only local mocks that checked the expected UTF-8 target identities. No external API was called.

This checked the concrete `load_package`/`reconstruct_file` integration and the all-files-before-write gate. The observed method order was exactly five GETs followed by five POSTs. All five reconstructions had completed before the first mock POST, and the resulting receipt contained exactly the five approved target identities. This was a simulation, not a claim that the real blobs had been published.

## Approval boundary

The earlier direct large-text connector calls stalled and were interrupted without returning an explicit denial. This bounded text mechanism addresses those unresponsive readable-file requests. The separate automatic approval-review rejection of raw binary-archive publication remains in force: this package and publisher do not include or transfer the denied archive, its raw parts or compiled artifacts.

This review approves the exact five already reviewed readable blob creations. It does not approve any ref mutation, broader file scope, change to the prepared mathematical sources, or raw-archive publication. The decoder and interface verification made no external writes, and no refs were changed. This review report was preserved separately as an immutable text blob.
