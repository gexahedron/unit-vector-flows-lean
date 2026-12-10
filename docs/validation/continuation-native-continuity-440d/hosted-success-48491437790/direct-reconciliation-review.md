# Independent review: optional direct transport reconciliation

Result: PASS for the reviewed direct-entry source changes and the recorded Native/Coherent reconciliations. This is optional retention of existing evidence; it adds no mathematical acceptance requirement.

## Evidence and scope

| Evidence | Existing public consumer | Original module records | Retained logs / facets | Audit scope |
|---|---|---:|---:|---|
| Native continuity | https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48515045824 | 110 | 9 / 54 | 8 origins; 26 public heads |
| Coherent library | https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48517580662 | 12 | 12 / 72 | 11 origins; 68 public heads |

I independently verified the final bounded ZIP-reader change, its exact compressed-slice/expansion/EOF/CRC checks, and the observed timestamp-prefix BOM handling. The original receive-log bytes remain intact. The exact part-zero digest still binds the interpreted payload. Payload-internal BOM alterations are rejected.

The three direct root copies each have exactly three entry/schema/result substitutions. Reversing those substitutions reproduces the original immutable verifier bytes. All downstream archive, receipt, source, compiler, log and facet checks remain unchanged. Direct artifact-member provenance is distinct from hosted-emitter provenance; no unexecuted emitter job is claimed.

I rehashed all nine local code/test objects against their immutable bindings, all eight retained original execution logs, and both actual result summaries. The recorded bounded tests pass: 20 Python container/anchor negative cases and eight JavaScript provenance/schema negatives for each actual scope. The negatives include excess deflate expansion, altered BOM payload, false receive/artifact identity, wrong scope, and attempts to relabel artifact members as hosted emissions.

## Cryptographic reconciliation results

| Result | SHA256 |
|---|---|
| Native retained archive | 8b2d2f3bcdc4527aff54b98f52ae22eb6bdd0a0e88eed354298f82ad1d9c7c5a |
| Native original Audit log | 0084606296dd0886190b94125bf993f9dd40bf52a4c2babb57230f38a58dab85 |
| Coherent retained archive | a4c4735628522a778059ffaf41d5f6e05a795a5ea57b50e5bb65bd03d7a80772 |
| Coherent original CoreAudit log | 99ced23ba82c5240c917cfb0b9dcf14561724de95f1dc51234f3a3af4e95904a |

The Native reconciliation contains 74 selected regular members; the Coherent reconciliation contains 95. Their original logs and compiled facets pass the existing body-hash and receipt joins. The Equation32 direct-root source delta was reviewed, but no actual Equation direct-reception result is claimed here.

The complete executed records remain local. This reduced public note contains no raw provider/runtime metadata packet. Existing producer results, independent compiled-contract reviews, hosted verification and final-integration requirements retain their separate meanings.
