# Independent v7 evidence and diagnostic review

## Verdict and immutable scope

Run [48471044711](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48471044711), attempt 1, job 148895032918, supplies authenticated incremental diagnostic progress. It does **not** supply full proof acceptance.

- Helper commit: `1bafec5712a6074fa3ae9e6a49c12112fb463d0b`.
- Tested proof source: `926aef7c6c9e6d21f839f3ea452992e6cf49e163`.
- Tested contribution: 15 implementation origins, 89 public heads, 13 expanded definitions, with one additional Audit root.
- Result: five incremental owned roots passed, five failed, and five were blocked by their import boundary.
- All 44 explicit dependency warmup roots passed, across the ten authorized stages.
- The complete external boundary remained unqualified. The full fresh check and the exhaustive Audit did not run.

The original action `continuation-analysis--identity-face-regularity` must remain Open. These receipts cannot be reused as acceptance for a subsequently repaired source.

## Independent artifact authentication

I fetched the live GitHub artifact metadata and independently hashed both complete small ZIP files. Their exact sizes and SHA256 digests match GitHub:

| Artifact | Bytes | SHA256 |
| --- | ---: | --- |
| 16368740960, bounded diagnostic evidence | 9,073,223 | `f59232d1a793bd4c0183ccbee18489832ac1d75a311fc0ac4743fef1bf8feec9` |
| 16368133413, checkpoint status | 13,869 | `4fa1dd06118145d5f14157fef40cef6708ad95035f4b1a634c38c7504ad82f86` |

Both ZIPs passed the archive CRC check. All extracted files used in this review match the authenticated ZIP members. The two artifacts contain byte-identical copies of `guard.json`, SHA256 `ee07bf55c239ca542c1f9a27806381a812a6d726f47508dbe40ef474b85e7bc4`.

I checked all 20 executed build-log hashes, all 20 corresponding plan hashes, and all 26 native no-build probe-log hashes against that guard. The guard records `inputs_stable: true`, `status: compiler-failed`, and `complete_non_owned_boundary: false`.

The guard's 60 source Git blobs and SHA256 values match the 60 files independently fetched from immutable source 926a for the earlier helper-binding review. Its four verifier-input identities and three compiler configuration hashes also match those original published bytes. This check uses the immutable source inventory, so later worktree edits cannot silently change the source being reviewed.

## Exact incremental outcomes

The following owned roots passed the common incremental `--wfail` checks:

- `IdentityNative`
- `ReferenceGauge`
- `ReferenceReadout`
- `ReferenceRadius`
- `SameTube`

These runs reused cached outputs where the common controller permitted. They are incremental checks, not the required fresh-root acceptance.

The following five owned roots failed:

| Module | Actual diagnostic |
| --- | --- |
| `NativeRelativeContinuationSectionMovingAttachment` | Four unused automatically included section instances on `movingRelative_nativeContinuationSection_at_reference`; `--wfail` rejected the warning. |
| `CertifiedTransfer` | Two deterministic `whnf` timeouts at 8,000,000 heartbeats in the unused realized-chart branch, followed by its missing declaration; a separate missing `NormedSpace` instance in an unused stage wrapper and downstream elaboration cascades. |
| `MovingIdentity` | The actual identity-readout hypothesis was not included in the dependent theorem context; root owns its explicit inclusion repair. |
| `ReferenceGeometry` | Two unused `IsManifold` section-variable warnings, ambiguous `closedStrip`, and two deterministic 6,000,000-heartbeat timeouts when elaborating the concrete state argument/membership. |
| `ReferenceMoving` | Ambiguous `closedStrip` in two theorem binders; the displayed unresolved map goal already has an error-recovery `sorry` in the domain hypothesis. |

The five blocked roots are `CertifiedIdentity`, `CertifiedMovingIdentity`, `ReferenceAdoption`, `SelectedIdentityAdoption`, and `NativeRelativeContinuationSectionMovingSelectedAttachment`. A blocked root was not compiled, and absence of a diagnostic for its source is not a pass.

The complete external no-build probe reported these five frontier modules as requiring a rebuild:

- `JainFirst.Unconditional.CylindricalRegularity.Aligned.Interfaces`
- `JainFirst.Unconditional.CylindricalFredholm.FamilySections`
- `JainFirst.Unconditional.CylindricalRegularity.Stationary.ConstantModel`
- `JainFirst.Pairwise.CobordismFixedBoundaryHilbertUniversalFromRegion`
- `JainFirst.Pairwise.CobordismFixedBoundaryHilbertJointSectionAt`

Those are reported frontier failures, not a proof that a larger ancestor closure is ready. Any later bounded warmup requires its own explicit import guards.

## Source-only repair review

The actual Transfer log has SHA256 `d3ffa8e3cd50a8c91b8d32d361f80b6eac0b958338ab51e74fe052dc2b567f57`. Its failures justify activating the previously reviewed deletion of eight unused realized-chart/stage wrappers. The active selected packet does not reference those wrappers. The physical-residual lemma, generic same-tube derivative comparison, restriction comparison, and original certified surjectivity route are retained.

The two complete original files are preserved byte for byte in the proposed research archive. The new Transfer and Identity candidates differ from the reviewed deletion-only candidate only in their introductory module comments. Every retained declaration, proof, parameter, import and surrounding program context is unchanged. Candidate SHA256 values are:

- Transfer: `e4d30261d12da698796b955e1828eb11ae62d1ac7014053ddd25a07167b88570`.
- Identity: `5816abf54a447000d08c77070326fb843c4f12bace1f363845d3bba8a52fe5f7`.

If integrated, those deletions require an exact coordinated Audit/inventory/verifier update to 15 origins, 81 heads and 11 expanded definitions. The tested v7 source still has 89 heads and 13 expanded definitions.

I independently checked the two paper-agent repair candidates against their original source hashes and authenticated logs. ReferenceMoving changes exactly three bare `closedStrip` uses to `Floer.closedStrip`; the remaining proof is unchanged. MovingAttachment inserts exactly the four scoped omissions suggested by the compiler, without changing its explicit theorem statement or proof. Their candidate SHA256 values are respectively `428e0b1ddedec20320b843d3d0f89e3b25fc05e782e1b45034838ec0a6e53b66` and `d784786b90ebec56dc2c14e0106005937c206da8083a48f3cf4b6be371e4a10d`.

The ReferenceGeometry candidate explicitly supplies the original frame, certificate, weight and trace-plane indices before the state argument at the two timeout sites. It also makes the two reported scoped omissions and qualifies the three domain uses. No new premise, radius, geometric selection, import, head or heartbeat increase is introduced. The independent paper review checked each named implicit argument against its owner signature. Candidate SHA256: `a75bce36c2c090493977443fe23b8b3e4666f787c9354ff8f561438c20e31702`. Only a compiler rerun can establish that this resolves the timeout.

All these are uncompiled candidate repairs at the time of this review. In particular, the failure of the original Transfer module does not certify an isolated successful proof of its retained lemma.

## Native checkpoint scope

The authenticated status artifact reports a successful native checkpoint pack for source 926a. GitHub reports artifact 16368332923 with outer ZIP size 3,622,348,019 bytes and SHA256 `89e2c6db73e6d6a2eb94c8d87b36591112abe5ed9c551f90b3660edbbf3a9268`. The small status artifact records the inner archive size 3,622,347,661 bytes and SHA256 `db449b684b2f3fde1ddda2f12c3f8c6231edd6036504d092748a976d9f02209d`.

I did not download or independently hash that large checkpoint and did not restore or mutate a native cache. Its metadata may support a later authenticated common-controller restore; it supplies no proof acceptance.

## Original contract and current-main status

This diagnostic review does not narrow the target or add a sixth hypothesis. The selected local packet remains the actual producer witness, with the original weighted section and its full chord-pair, profile, proper-stage and empty-stage quantifiers.

Main 6065574 has since proved the original parameter-data prerequisite with its archived contract correction; parameter-sections remains Open. Root's complete Git-tree comparison reports 36 newly added Lean files and no modified/deleted existing Lean files from d053 to that main revision, with the shared compiler/controller configuration unchanged. The target record and all five original prerequisite arrows are unchanged. The separate paper/current-main review governs eventual publication: after genuine fresh/Audit acceptance, only the original parameter-sections prerequisite is still conditional. This failed diagnostic run authorizes no status promotion.
