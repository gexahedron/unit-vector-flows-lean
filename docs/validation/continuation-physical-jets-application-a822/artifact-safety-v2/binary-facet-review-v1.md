# Read-only review of the second hosted packet's Lean facets

**Finding: the inspected facets have the expected Lean compiler format and source association; the bounded scans detected no credential, personal-data, or private-host-path indicators.** This is content/provenance evidence for the parent's review. It does not authorize publication, retry a blocked action, certify proof acceptance, or prove that arbitrary hidden data is absent.

Reviewer: `/root/paper_contract`.

Archive: `/home/agent/jain-a822/hosted-second.zip`.

Archive SHA256: `740ea42b3e28dfdaf8934537fa6835c4463107fd897f1504c5de55201eae9673`.

The paired JSON contains the individual facet hashes, all observed format prefixes, source bindings, exact scan patterns and aggregate counts, and hashes of the inspected installed Lean sources. It records no candidate secret or private-path contents.

## Binary format and compiler association

I inspected all 35 binary facet entries, totaling **3,825,720 uncompressed bytes**: seven each of `.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, and `.ir`. Every facet matches its SHA256 in the packet's file inventory. Every prefix begins with the observed `olean` marker, version-2 marker bytes, and `4.36.0` text.

The installed Lean 4.36 primary sources support this classification:

- `Lean/CompactedRegion.lean` describes `.olean` files as serialized compacted Lean object regions and documents the default version-2 format.
- `Lean/Environment.lean` defines `ModuleData` as imports, constant names and information, and environment-extension entries. `writeModule` serializes the exported, server, and private module parts, then `.ir.sig` and `.ir`, through `saveModuleDataParts`.
- The same file's import reader loads these exact facet names through `CompactedRegion.read`.
- `OLeanLevel` and `adjustFileName` explain the `.server` and `.private` suffixes as Lean information/visibility levels. The word “private” in the filename describes Lean module information; it is not evidence that the file contains confidential user data.

The seven `.ilean` companions are **JSON**, rather than opaque binary payloads. Each parses as the expected version-5 object with `module`, `directImports`, `references`, and `decls`. This matches `Lean/Server/References.lean` and the JSON-writing code in `Lean/Elab/Frontend.lean`.

The `.ilean` module names identify exactly `CentralFixed`, `CentralMoving`, `CentralRecovery`, `CoherentFamilies`, `EndpointEquation`, `EndpointJets`, and `PaperClosedLabels` in the `JainFirst.Unconditional.ContinuationJets` namespace. Their seven bound source files match both the packet's before/after source hashes and the exact local Git objects at proof commit `a1113b5bde6e6669eb5b136d78dc00b29b17b7c5`.

The recorded hosted provenance is run `48349680760`, attempt 1, controller `6fc5ecb5227f2817c61dffc20d75f2b32527dbdd`, with tracked inputs unchanged. These observations associate the facets with the recorded project compilation; I did not independently reproduce the emitted bytes.

## Printable-content inspection

Every binary facet was scanned as UTF-8 with invalid bytes ignored and as UTF-16LE/UTF-16BE at both possible byte alignments. The exact patterns are recorded in the JSON. They cover common GitHub, AWS, Google, OpenAI-style and Slack credentials; private-key PEM markers; authorization headers; assigned secrets; signed artifact URLs; email addresses; private home/Windows-user paths; credential-file paths; personal-data labels; formatted US social-security and telephone patterns; and URLs generally.

**All recorded pattern-match counts are zero.** No absolute GitHub-runner path was detected either.

As a separate content classification, all maximal ASCII printable runs of at least 24 characters fall into these two categories:

| Category | Occurrences |
| --- | ---: |
| Identifier/version-like strings | 348 |
| Exact fragments of the seven bound project source files | 92 |
| Other long printable strings | 0 |

No discovered secret, candidate credential, or private path was printed or saved. The companion `.ilean` metadata was parsed only for format and module/source binding; the runtime reviewer separately handles the full text/JSON/log/setup/C content review.

## Limits and actions taken

No Lean process was executed. No compiled module was imported or deserialized. ZIP members were read in memory and were not extracted into the filesystem. No cache was downloaded. No source, packet, or compiled data was modified. Only this small report and its JSON were written, under the assigned review directory. No upload or publication was attempted.

Header recognition, inventory consistency, source association, and printable-token scans do not establish the absence of arbitrary encoded, encrypted, compressed, split, or nonprintable hidden content. The long-string classification also does not constitute a semantic inspection of every short or Unicode string. The appropriate conclusion is the bounded finding above, with these limitations retained. The parent remains responsible for any subsequent publication decision and for respecting the automatic approval review boundary.
