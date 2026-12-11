# Independent generic compiled-contract review

**Verdict: PASS.** Reviewed and attested by `/root/claims_audit`, 2026-12-10.

This is an author-independent review of the actual fresh exported contracts of Core, SequenceRoots and PhaseReturn: 15 required public heads, comprising 13 theorems and two definitions, and both complete definition bodies. It uses the original strict module log from the authenticated evidence packet, not an incremental replay or an earlier source-only review.

## Exact evidence

- Successful producer: run `48483137875`, attempt 1, job `148935403610`.
- Head: `e94b1060a25f02977f00693383b10668372a151a`; executed merge: `26fe60ff368a9e74aee99d9a1f792a3911d12bb2`.
- Evidence artifact: `16372695988`, 9,619,207 ZIP bytes, SHA256 `6949f9de9ce3b0faf5d0bbc706ab98c575d96e1ce52861ddaf514bdf4a734680`.
- Original fresh `AuditScan.log`: 84,922 bytes, SHA256 `16c5f34ffcff157e0737b4f3f223be6e7a3bf09e65d4dc08716801af38186b7b`.
- Compiler SHA256: `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.

The exact log path, all nine source hashes, complete reviewed type/body strings, decimal fingerprints, individual type/body and original-line hashes, and review findings are preserved in `generic-compiled-contract-review.json`. The reviewer independently recomputed the ZIP and transcript hashes and all nine executed source-snapshot hashes, inspected the nine successful stable-input fresh records, and checked each required public fingerprint against its actual-origin axiom row. The separate successful byte-verifier receipt was inspected without rerunning it.

## Source binding

| Generic module | Executed source SHA256 |
| --- | --- |
| Core | `7c2510b3fd68133a3f69ad032774368f91fd7f333bdd2e5a57e29e3043615c01` |
| SequenceRoots | `b08d10cac57d67e0a61c9a59439241613061e8caa027bd6469a0cc68b387fe48` |
| PhaseReturn | `5477cafab33b16faa95bbdf8493fb02b7b32c11da83ac4960d33852fc1e12980` |

## Complete exported-type review

The exported types contain exactly the intended premises. The sequence theorem assumes an open local product domain, joint continuity there, a zero at the limiting point, derivative one only at that point, and convergence of the supplied sequence. It requires no differentiability at nearby maps, continuous choice of roots, new compactness extraction, or replacement subsequence. Its roots tend to zero along the original sequence and eventually remain in the original local domain.

PhaseReturn applies that result to the same supplied phase and physical map. The derivative curve is explicitly `phase (physicalTranslate (-r) u)`, matching the geometric positive-coordinate derivative. Its output uses the opposite root sign as the physical shift, without selecting another phase or another representative.

Both signed Core conclusions preserve the supplied original centres and limiting map. Negative breaking uses `physicalTranslate (R n) (w n)`, meaning `w_n(s-R_n,t)`; positive breaking uses `physicalTranslate (-R n) (w n)`, meaning `w_n(s+R_n,t)`. Each conclusion gives `R_n` tending to positive infinity, `R_n-|a_n|` tending to zero, eventual positivity and exact original phase zero, and convergence of the adjusted readbacks to the same `u`.

The three legacy return wrappers visibly assume `HasContinuousPhaseReturn`. That stronger assumption is not hidden or silently discharged. The direct normalized-phase theorem has no such premise; the separately reviewed Native route supplies the derivative and uses this direct theorem.

| Public head | Exact type fingerprint |
| --- | --- |
| `physicalTranslate` | `1379964924` |
| `physicalTranslate_apply` | `4207558731` |
| `physicalTranslate_zero` | `3777998221` |
| `physicalTranslate_add` | `3383213029` |
| `continuous_physicalTranslate` | `267587653` |
| `tendsto_physicalTranslate_of_small_shift` | `2301260962` |
| `HasContinuousPhaseReturn` | `3418550392` |
| `exists_small_phase_returns` | `3763630953` |
| `exists_negative_normalized_necks_of_small_returns` | `1917826233` |
| `exists_positive_normalized_necks_of_small_returns` | `1813595859` |
| `exists_negative_normalized_necks` | `1433610108` |
| `exists_positive_normalized_necks` | `844117555` |
| `exists_small_signed_radius` | `1204402495` |
| `exists_roots_tendsto_zero_of_local_continuity` | `2001250086` |
| `exists_small_returns_of_normalized_phase` | `1839005868` |

## Definition bodies

The complete `physicalTranslate` body constructs the map `z ↦ m(z-(q,0))` with its audited continuity witness. The complete `HasContinuousPhaseReturn` body quantifies an open neighbourhood of the supplied `u` and a shift function continuous there, zero at `u`, returning neighbourhood maps to the supplied domain and zero set of the supplied phase. Neither body substitutes another phase or limit.

| Definition | Exact body fingerprint |
| --- | --- |
| `physicalTranslate` | `2077986833` |
| `HasContinuousPhaseReturn` | `2161663825` |

## Audit and original-action boundary

The same fresh transcript enumerates seven implementation origins and 82 actual declarations, including 43 private declarations. It exports 32 required public heads and five contract bodies; the broader exported count is 39 because generated helpers are also audited. All 82 axiom records have `unsafe = false` and `partial = false`, and only `propext`, `Classical.choice` and `Quot.sound` occur recursively. All required public fingerprints agree with their corresponding actual-origin records.

The original action is asymptotic. Domain membership, positivity and phase zero are explicitly eventual; an arbitrary finite prefix need not lie in the local phase domain. This is the same qualification already recorded in the independent paper review, and no manuscript edit is required by these generic contracts.

This review covers the three generic modules only. The reviewer authored ReferenceDerivative, whose independent mathematical review belongs to the other reviewer; the geometric and native contracts require their separate acceptance. This record does not claim a complete unconditional proof of Jain conjecture.
