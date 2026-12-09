# Independent review of the original compiler artifact

## Verdict and scope

Accepted for compiler evidence, complete owned-origin axiom coverage, and original-byte consistency at proof source `95dbf685145cff27685b7b7686850f3c06427dc4`. This review is separate from the original mathematical-contract review and final integration preservation review. It does not certify the full Jain conjecture.

The producer is the successful push workflow `.github/workflows/continuation-nearby-check-5f89.yml`, run **48257053864**, attempt **1**, job **148141260179**, on the claimed contribution branch. The independently obtained provider metadata identifies original artifact **16262056007**. The preserved provider ZIP is **28,280,794 bytes**, SHA256 `9f8fc89a660dd22e5adf034c8915124b0578116c133e863beefd8559845fc574`. Its exact outer members are `manifest.json`, `evidence.tar.gz`, and `evidence.sha256`. The original inner gzip SHA256 is `41d76ee14d80be8191bee4d2732beed08771d7cb88e66d0e9b4d7ce8e5871789`; original manifest SHA256 is `b22e55f939c6371783501dafd9883aefb01f17d8a1165d0216c6d41f11c68242`.

## Fresh compiler results

All 19 owned roots passed fresh isolated strict compilation with warnings treated as errors, exit code zero, and stable source/import inputs. The 18 implementation logs are empty. The audit log is 82,408 bytes. The original packet includes all 114 owned output companions. Cached outputs were not accepted as fresh owned results. The actual compiler SHA256 is `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` (the repository-pinned Lean 4.36.0). The common strict checker and shared build controls were not changed.

The final Paper and Consumer declarations were compiled, including `paperNearbyCoordinates_of_retained`, `paperNearbyCoordinates`, and `nearby_original_contract`. Earlier diagnostic runs and probes were not used to promote this action.

## Executed recursive axiom audit

The original audit output contains 199 unique declaration rows across all 18 implementation origins, including generated/private declarations. There are 121 private declarations, and all 41 required public heads are present. The only recursive axioms are `Classical.choice`, `Quot.sound`, and `propext`. In particular the final Paper and Consumer theorem rows have exactly these allowed recursive dependencies. There is no `sorryAx` or additional proof axiom in the audited closure.

Root separately parsed the original strict-results and audit bytes, verified their manifest lengths/digests, counted the distinct declaration names and original per-origin rows, and checked their final summary. This agrees with the unchanged independent receiver.

## Original-byte receiver and dependency qualifications

The unchanged receiver (SHA256 `f6cbf7773b6dc45c03cdcd94ae2458dc0b3f87c0575955dc8baa3d6fcae5aaee`) exited successfully using the untouched original ZIP plus independently fetched provider metadata and completed-success producer metadata. It validated 6,360 archive members; the 3,107-module project source closure and 3,118 Git-bound source/control files; all owned output hashes and strict input bindings; and the preserved original dependency receipts and logs.

The 3,088 non-owned project dependencies were source/input qualified: 3,011 from the original legacy archive and 77 from previously fresh, qualified dependency outputs. This run needed no fresh dependency fallback. These are dependency receipts, not proof acceptance for owned roots. The evidence packet intentionally omits borrowed dependency bodies, and the receiver does **not** claim it rehashed those bodies. The qualification chain and original logs remain available for inspection in the packet.

The receiver receipt is preserved verbatim as `continuation-nearby-coordinates-5f89/verification.json`; its SHA256 is `7255496ec5524eaa7327dff21ece5ef4d1b8c554c79180c6ba103eabc4921410`. Independent provider JSON SHA256 is `f834d1988c744419092ad97a5327e6b6c9b19c1aaa6b809cd5cc773de49d6d6e`; independent producer JSON SHA256 is `905a7ca1f7f0471aa5520f5f9e19e04c78b8b04c9be998164ced8dc7a2fed44a`.

Durable publication and exact integration are recorded separately. The original packet must remain byte-preserved, with reports as sibling paths.
