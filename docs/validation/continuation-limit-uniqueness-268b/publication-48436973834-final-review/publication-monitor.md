# Publication run 48436973834: monitoring and provenance

**New post-run report, prepared 2026-12-10T00:18:58Z.** This report records monitoring and original diagnostic preservation. It is not an original workflow output or a recovered historical review.

[Publication run 48436973834](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48436973834), attempt 1, completed successfully. Final provider responses confirm job **148778236530** and all eight job steps succeeded. The job completed at **2026-12-10T00:12:04Z**; the completed run record was updated at **2026-12-10T00:12:05Z**.

## Pinned candidate and scope

| Binding | Identity |
|---|---|
| Controller | `639b1a915fe6e797680eaad2eaf1d41db9084f0d` |
| Publication parent | `a060539ab04050e76395a6c8328c694bc4099e29` |
| Parent/controller tree | `8fc823b72d096d4ad629027541f675346d528943` |
| Pushed candidate | `b46a438c5333335578cc5034c867308ba7aa69c2` |
| Candidate tree | `b63921a39c581a61f6f9efe620e71460f429cf39` |
| Original tested Lean source | `2cd931f3f5cf256e56f3fa093a56f978fc2cfd40` |
| Target action | `continuation-maps--breaking-limit-uniqueness` |
| Target status | **Conditional** |

The workflow pushed the candidate to `codex/continuation-limit-uniqueness-20261209-268b`; a separate monitor read of that remote ref confirmed the exact candidate. It performed **zero Lean compilations**, published **no binary Git files**, and neither updated `main` nor merged PR #186. The monitor performed no remote mutations and invoked no Lean compilation.

**Final review belongs to the other reviewers.** `/root/paper_gap_review` owns independent mathematical/output review; `/root/publication_diff` owns the immutable candidate Git diff review. This monitoring report makes neither acceptance decision. The original candidate records `candidate-verified-pending-independent-final-diff-review`.

## Successful gates

The collector reported **65 readable collection files / 2,218,070 bytes**, zero Lean invocations, and manifest SHA256 `e5f374ad2f4b7d8a9ac7b78dd6aa0ace4ccc7363ef7dc37cc55981eb5524e237`. The preparation step accepted the receipt and produced six metadata changes with zero writes to its input.

The unchanged normal blueprint builder succeeded with **791 nodes, 2,340 arrows, and 235 separately archived nodes**. The target-only verifier returned **passed**, checking **17,936 baseline files** and **28 source checks**. Its exact scope was **7 changed existing files + 1 new history file + 67 new owned text documents**, for **75 candidate paths**. Frozen geometry SHA256 remained `6d981acd77030bf6091417edf6c079dbed69127f0066bd8c9d188dc0861a577c`. The full original final job log preserves these actual outputs, the successful branch push, and the successful artifact upload. No gate failed; action/Node deprecation warnings remain visible in that original log.

The accepted Lean evidence remains [original run 48425471339, artifact 16346061106](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48425471339/artifacts/16346061106), ZIP SHA256 `555ef2b34d8ddc8343a575c3865795efed30371cf4ad8c10bf80b9dacb8eab66`. This publication run reused that evidence.

## Original publication diagnostics

[Artifact 16350357517](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48436973834/artifacts/16350357517) contains the four original members below. Its **1,441,756-byte ZIP** was independently checked against provider SHA256 `708b1fab034e4603211083999a78a89bfc350a9bb5a2d0b98ceef371e478c5a7`. All four extracted files match the ZIP member bytes. The provider expiry is **2027-01-09T00:11:59Z**.

| Original artifact member | Bytes | SHA256 | Recommendation |
|---|---:|---|---|
| `candidate.json` | 23331 | `10a99cf4beec52dce758d892f548f4c63e819c1f6071adb7851c921567c4932a` | include original |
| `target-only-diff.json` | 28558 | `4a09ea7b75132732ac3a8687329773e48896aae4468e52012e4b3aa01f3c7218` | include original |
| `publication.patch` | 7877470 | `62eb258aca5c9b153884898745bde33f96ac99dbea15d75a54dcab13593f3e09` | omit payload; retain hash |
| `binding.json` | 522 | `36636bbd4358805c39ff0352fce30e6e3b2be8e6c4b2a2ef3b6835fed01e60f4` | include original |

The original ZIP and the redundant 7,877,470-byte patch should stay out of the proposed Git documentation follow-up. Their immutable identities, hashes and artifact link are retained here and in the companion JSON.

## Exact small originals recommended for Git

Use the owned prefix `docs/validation/continuation-limit-uniqueness-268b/publication-48436973834-final-review/` and mode `100644`. The seven originals total **123,900 bytes**. Preserve each unchanged, including the log's UTF-8 BOM, ANSI sequences and existing GitHub masks. Add this Markdown report as `publication-monitor.md` and its companion as `publication-monitor.json`, both newly authored reports: **nine files total**. These proposed follow-up files are outside the already verified candidate and have not been committed by this monitor.

| Relative destination | Bytes | SHA256 |
|---|---:|---|
| `original/candidate.json` | 23331 | `10a99cf4beec52dce758d892f548f4c63e819c1f6071adb7851c921567c4932a` |
| `original/target-only-diff.json` | 28558 | `4a09ea7b75132732ac3a8687329773e48896aae4468e52012e4b3aa01f3c7218` |
| `original/binding.json` | 522 | `36636bbd4358805c39ff0352fce30e6e3b2be8e6c4b2a2ef3b6835fed01e60f4` |
| `original/job-148778236530.log` | 54433 | `0e19dacb49fac7959c25cba0b5b715e854b6c6e5d8447b46a8853c6f8115f207` |
| `original/final-run-provider.json` | 13794 | `09fb84ef7491dfc9359eeadb0560051f469af6b591ee21224780cab898329ea6` |
| `original/final-jobs-provider.json` | 2431 | `3b3bdaaaf604f3283273f3613dd2cde13c2fa91a4c08e0807ae6451370677d64` |
| `original/final-artifacts-provider.json` | 831 | `613d40d759b1728a7ff0206ab924b9e7d60978c61a7a81cf276f6ae9a490e12e` |

Content inspection covered the diagnostic schemas, actual gate output, public provider fields, and full final job log, plus scans of every selected original for signed query parameters, embedded URL credentials, GitHub token patterns and private keys. All seven files are readable UTF-8 without NUL bytes. No signed download URL or unredacted credential was found. Seven token/authorization log lines contain GitHub's existing `***` masks. The log is the original decoded connector result preserved as UTF-8; the provider JSON files preserve the final response content returned by the connector. No original was rewritten or sanitized after retrieval.
