# Additional transport reconciliation

The existing Native and Coherent consumer artifacts passed bounded direct reception and the original payload, gzip/tar, body-hash and compiler-receipt checks. Each was joined to its actual receive-log anchor. The results are recorded as **direct-artifact reception**; no unexecuted emitter job is claimed.

This is additional retention and reconciliation of already reviewed evidence. Existing source/audit acceptance and original producer action statuses remain as separately recorded.

## Public evidence links and scope

| Evidence | Original producer | Existing consumer | Original module records | Retained logs / facets | Audit scope |
|---|---|---|---:|---:|---|
| Native continuity | [Producer run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48491437790) · [Source commit](https://github.com/gexahedron/unit-vector-flows-lean/commit/206143bd1b3f29489196de7ed6fd1befb40ff8f9) | [Consumer run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48515045824) | 110 | 9 / 54 | 8 origins; 26 required public heads |
| Coherent library | [Producer run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48493913706) · [Source commit](https://github.com/gexahedron/unit-vector-flows-lean/commit/38f9153fffc2ad1f5c39b376f2f6cd034ae5d32f) | [Consumer run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48517580662) | 12 | 12 / 72 | 11 origins; 68 required public heads |

## Cryptographic results

| Result | SHA-256 |
|---|---|
| Native retained archive | `8b2d2f3bcdc4527aff54b98f52ae22eb6bdd0a0e88eed354298f82ad1d9c7c5a` |
| Native original Audit log | `0084606296dd0886190b94125bf993f9dd40bf52a4c2babb57230f38a58dab85` |
| Coherent retained archive | `a4c4735628522a778059ffaf41d5f6e05a795a5ea57b50e5bb65bd03d7a80772` |
| Coherent original CoreAudit log | `99ced23ba82c5240c917cfb0b9dcf14561724de95f1dc51234f3a3af4e95904a` |

The original audit-log hashes match their original receipt and checkpoint-inventory entries. All selected archive members passed their size and hash checks. The new entry also passed 20 bounded container/anchor negative cases and eight provenance/schema negative cases for each actual scope, including refusal to label artifact members as hosted emissions.

This reduced note omits raw provider and runtime metadata. Complete local records remain separate from this public summary.
