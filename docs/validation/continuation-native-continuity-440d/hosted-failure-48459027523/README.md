# Corrected producer diagnostics: run 48459027523

This is failed incremental-build evidence, not fresh proof acceptance.

- Run: https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48459027523
- Attempt: 1; job: 148854381165.
- Validation head: 87d18f3f94f9a21e5fa536735a00ac739db18929.
- Actual checked-out integration and printed plan source: 33b9368eb6b3f1cc8ac778eb505d2833f55a8ed9.
- Corrected proof source: 4c01f80a336faaa1e3c1e8a994e189539d2487dd.

## Actual result

The incremental build ran from 03:02:17 to 03:24:21 UTC on December 10, 2026, and failed. Its sole reported failing root was RetainedAdapter.lean. Twelve diagnostics at lines 90–93 report an unknown constant D✝ while expanding the local IM/Target notation in the moving-family variable declarations.

The preceding EquationAdapter repair compiled successfully (reported 81 seconds). Core, Interfaces, Families and Paper also built in this run. PaperAdapter and the owned Audit have no successful compilation claim here.

The reviewed RetainedAdapter repair expands the two IM and four Target uses to their identical literal types. The theorem bodies, hypotheses, options and geometric content are unchanged. Its candidate Git blob is 3617e3c39e585b35e7f2e9d61e30ca2b45a852a4; independent review is stored alongside the source checkpoint.

## Actual scope and fresh-check collision

The full log explicitly records BASE_SHA=3743428f6731f92240cbec759b8eb67904d9543e, empty INPUT_CONTRIBUTION, and FRESH=false. The printed plan has 81 roots, action null, and an empty audit list. All original 65 source hashes match the corrected static bindings; the 16 additional main-source files were separately fetched at the actual integration and checked against their printed SHA-256 values.

Three contribution manifests changed from that comparison base, so the workflow's exactly-one-manifest discovery did not select ours. This run did not perform a fresh gate. The separately reviewed explicit-contribution workflow proposal retains the common planner's complete changed-root union and records actual workflow/run identity. It remains a validation-only controller proposal.

## Preserved progress and log

The complete decoded job log is preserved in eight ordered UTF-8 chunks, with its initial BOM and final newline. Concatenation gives 2,004,426 bytes, SHA-256 ae9bb79d2ce1c368177ea06ac0d9272770af28b7ae70904926b1eed81631ab5d. The manifest records every part and the complete digest.

Cache saving succeeded. Packaging and upload succeeded; job completed at 03:28:24 UTC, run concluded failure. Artifact 16362188600, lean-checkpoint-1, has provider size 3,633,377,173 bytes and SHA-256 2c1dfb147524c5a905bb65510fa149a342447777fb1a58861807624cded96195. Its raw binary bytes have not been received or republished here.

The provider JSON snapshots are preserved without rewriting their contents. plan-as-printed.json is the complete parsed log plan serialized for readable inspection; it is not a claim of receiving the on-disk plan file.

## Remaining mathematical attachment

Independent review identified the missing explicit transfer from the coherent producer's PhysicalPhaseGaugeNeighborhood.laterDomain N to the consumer's original gauge domain. An additive CoherentAdapter is being implemented and reviewed against the exact supplied finite correction family. No new correction, gauge, phase, threshold or analytic hypothesis is authorized by this attachment. No manuscript amendment is indicated. The action remains Open and its original prerequisite edges and frozen layout remain unchanged.
