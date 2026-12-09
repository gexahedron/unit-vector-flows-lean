# Independent final acceptance of corrected regional compact escape

Date: 6 December 2026. Artifact reviewer: `/root/frontier_review`.

## Verdict

**PASS — the exact corrected first compact-escape archive is accepted as compiler and audit evidence for its five owned roots.** The actual hosted run, job and all 17 job steps succeeded. The downloaded ZIP matches GitHub's independently re-fetched digest and size. All five roots were compiled freshly in this run with the frozen strict recipe, all 30 output parts are present and rehashed, and the exhaustive actual-origin audit passed.

This is independent review of the artifact producer and verification helpers: this reviewer did not author the hosted builder or frozen independent verifier. The reviewer previously authored the Separation proof; its mathematical source has a separate independent review by `trine_class_design`. Complementary independent reviews cover the other implementation sources. This report does not represent a new independent authorship review of every proof file.

The initial failed run `47662202030` remains **unaccepted history**. Its individually successful source-bound prerequisite receipts were eligible only as guarded build progress. Its failed Selected receipt remains an archived exit-code-one receipt and is not substituted for the current successful strict receipt.

## Exact accepted identities

| Item | Exact binding |
|---|---|
| Repository | `gexahedron/unit-vector-flows-lean` |
| Proof source | `606d2ee896863f8fd3dd06431d2fc5ab3e766b1f` |
| Published helper | `680eddf4bf6fe5e58ee7b9fb815a4526b3a94be4` |
| Workflow | `443076775`, `.github/workflows/trine-compact-escape-validation.yml` |
| Run / attempt | `47674423862` / `1` |
| Job | `146160793389` |
| Synthetic workflow merge | `5af47f886c07c9db3e8955697a40b0f8b57fa52e` |
| GitHub artifact | `15998786696`, `trine-compact-escape-v2-evidence-47674423862-1` |
| ZIP bytes | `15374875` |
| ZIP SHA256 | `79dd67680b567164b3fdabcd89d6a8b957c9bdb2f892f3aada8e3ecc4a633755` |
| Frozen full verifier SHA256 | `bd949fd7d3c2160a64932dc0a3543e0b73dc960fdc9d9aa85a92d0ddb6a895fe` |
| Accepted full-verifier result SHA256 | `d46ec484ba162110541fbbf2427be03ba31fe9888910755ee8b0e12dba6b7b15` |
| Root-collected provider JSON SHA256 | `d9c31739e63357aa685a5a026a552386eb00a95f2065414a55a3ddb7dd196dc3` |
| Full job log SHA256 | `b74bf7bb9515d4a73f5b43cf66e779529f721e1cbcf3b9b33ab54f3a96fa04e6` |
| Lean binary SHA256 | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |

The accepted result is `build/final-escape-v2-artifact-review.json`, with schema `independent-compact-escape-evidence-review/v2` and status `packet-pass-provider-success-authenticated`. The separate attestation accompanying this report uses `native-trine-regional-escape-independent-acceptance/v2` and binds the exact result, ZIP and report bytes.

## Independent inspection performed

I independently re-fetched the completed run, its jobs and its artifacts through the GitHub connector, rather than relying solely on the supplied provider JSON. There was one job and one artifact. All 17 job steps were completed successfully. The live artifact's ID, name, run/head identities, unexpired state, SHA256 and byte count agree with the downloaded ZIP and the recorded provider fields. The full log also confirms the exact new owned cache key `trine-compact-escape-v2-linux-x64-ecb52-run-47674423862-attempt-1`; this is separate from the failed predecessor's cache.

I then independently reran the already source-reviewed, frozen full verifier on this actual archive and immutable Git objects. It returned PASS. Its complete result agrees with the root's accepted JSON after disregarding ordering of the independently verified inherited-retry list. The accepted root JSON itself remains byte-bound above.

In addition to executing that verifier, I performed a separate direct inspection of the ZIP, immutable source blobs, compiler receipts and audit output:

- Checked the actual archive digest and all 5,072 manifest member size/hash pairs; the ZIP has 5,073 files including the manifest. No duplicate member, absolute/traversal path or symlink was accepted.
- Rehashed all 2,092 project source files against their actual Git blobs at the exact proof commit and rehashed the three root configuration files. Checked their agreement with the archived before/after source snapshots.
- Checked every project receipt's exit-zero/stable/direct-compilation status, compiler binding, six-part output inventory, log hash and exact before/after own-source and direct-import source/output snapshot.
- Inspected all five owned receipts individually: current run/attempt/merge identity, invocation times inside the candidate window, exact strict command, fresh source replay, no memory retry, candidate receipt digest, and all six actual artifact bytes. All four non-audit owned compiler logs are empty; the audit log contains the checked information records.
- Independently recomputed the changed-source seed set from the immutable baseline-to-proof Git diff and the complete affected-descendant set; it agrees exactly with the 15 source-replay validation rows.
- Parsed the actual audit log and compared its required names and owners with the immutable audit source. Checked the full declaration inventory, public kinds, private flags and recursive axiom lists.
- Checked that the failed predecessor's Selected receipt and matching diagnostic log remain present as history with exit code 1, distinct from the current successful receipt.

The original local verifier attempt was temporarily blocked by a missing immutable baseline Git object. The root fetched that object and the unchanged source-replay check was then executed successfully; no baseline comparison or other guard was removed or weakened.

## Five current strict roots

Every source below is under `JainFirst/Pairwise/`. Each has all six actual output parts and a current-run direct receipt.

| Source | Source SHA256 | Current strict receipt SHA256 |
|---|---|---|
| `NativeTrineRegionalEscape.lean` | `8fef1a50e0c7e308f734199dc5fbcc75f64e695ae67913bc4b6f2fd81ff12955` | `df1ecc466ca3391eec8f3c458753dea8179498329eb82b3731391ec07a715ae5` |
| `NativeTrineRegionalEscapeAudit.lean` | `43b9e2ef9a144a0b8126fe282d2b230fa19b43b2c1e693abf9d9ef2d6e0e62dc` | `c112ce468121de38290143cd6f17209066d55b236760101955f9acb07dda227d` |
| `NativeTrineRegionalEscapeFinite.lean` | `f91afa92d69f244d54973252a8444056bdb2f151ca1fd126cb272eec59e00d6f` | `e4ac2797c8656464b0e80158818e96de8fce2da04a344dc8ffd9bbcb4ebcb75a` |
| `NativeTrineRegionalEscapeSelected.lean` | `b7df0cb99b2d50ed25112da86a11e15e4d22e9409641d505ab8244be344242f9` | `7485e66ae7a55e7e87a989ac1cb606618f3b98df0524680474cb42d80432c4d5` |
| `NativeTrineRegionalSeparation.lean` | `8aebade35f6ccb8cacb53b87fca998e1e8ddf795166462ff58bed64452ad991d` | `dd8ba878b30b3aa09aa1d45817acf6ee9b0b85b4763ab187872484504a6ae143` |

The command for every root uses the pinned Lean binary with `-j1 -M10000 -DwarningAsError=true`, plus the recorded exact input/output paths. All five receipts are freshly produced by run `47674423862`; none uses an automatic retry or a previous owned artifact. The corrected Selected source therefore has actual strict compiler acceptance, superseding the earlier source-only qualification review for elaboration purposes.

## Observed audit and dependency scope

| Implementation origin | All declarations | Private declarations | Required public theorems |
|---|---:|---:|---:|
| `NativeTrineRegionalSeparation` | 18 | 15 | 2 |
| `NativeTrineRegionalEscape` | 30 | 23 | 6 |
| `NativeTrineRegionalEscapeFinite` | 4 | 0 | 3 |
| `NativeTrineRegionalEscapeSelected` | 3 | 0 | 2 |
| **Total** | **55** | **38** | **13** |

The audit includes private and generated declarations using their actual originating modules. Every required head has the expected actual owner, exported visibility and theorem kind. Every observed recursive axiom closure is contained in exactly the allowed set `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or other custom axiom was accepted.

The full source closure contains **10,366 modules**: **2,092 project modules** and **8,274 external inherited-cache modules**. The project receipts comprise **five fresh current-run invocations** and **2,087 inherited direct receipts**, split as 668 individually successful prerequisite receipts from the failed predecessor, 799 from run `47634734963`, and 620 from run `47597719407`. This is not a claim that the entire closure was freshly recompiled in the accepted run.

The full verifier checks 1,919 frozen normal resource recipes and **173 inherited bounded memory-retry envelopes**. It independently enforces the exact first failure/diagnostic/recipe, embedded and separately archived history hashes, same producer/environment/source/configuration, no competing worker, sufficient available memory, one-shot retry limit and stable replay. There are **no current-run or owned-root retries**. All 15 affected modules have valid source-replay certificates; the five owned roots are fresh in this run, while the other valid certificates may come from the source-bound predecessors.

Official pinned external caches remain an inherited foundation. The archive records their source and six-part artifact inventories and the successful bootstrap provenance; this review does not claim to have rebuilt their proof kernels or to have independently retained every external binary. Actual byte rehashing of compiled artifacts in this archive covers all 30 owned parts. The full verifier additionally validates the inherited receipt/artifact hash chains and recursive source certificates under the reviewed policy.

## Mathematical acceptance boundary

The accepted sources establish separation and compact escape for arbitrary supplied original regional zeros with a vanishing original-source norm bound, then make the threshold uniform over the complete finite carrier and obtain that finiteness from the original selected packet. They retain the same family, original full endpoints, literal native maps, original nonstationary translation quotient and supplied nonstationarity witnesses. The namespace correction changes none of those statements or proofs.

Independent mathematical coverage is recorded in `reviews/separation-audit.md` (SHA256 `85470ddf1efb9fd90d1bdb053d0119c1786ab56da13c797dfc4f826175fac0b2`) and `reviews/escape-consumers.md` (SHA256 `57673d19056f3862fa5b370d24dcf4e4bd689420695de4d868620fc83707ad11`), with the exact source-delta review `reviews/hilbert-parameter-qualification-fix.md` (SHA256 `a153d8b7fc853f7804f753b25600f053f1ec61431a5b267f4de417dc8e124736`).

This first artifact does **not** contain compiler acceptance of the later coherent-family bridge or continuity package. It does not construct the missing uniform two-phase-slice inverse, establish the coherent family's unconditional existence, or prove a gluing collar. The intended first metadata update remains supporting accepted evidence; status application to the actual same-C actions requires the separate corrected second package and its exact contract review. No blueprint metadata, proof source or hosted helper was modified by this artifact review.

## Reproducible review records

- `reviews/escape-v2-independent-provider-observation.json`: `621aaf660a2c4c7ca19df5978fe5c274c7e3d3873c5afe0ab05ff9a14cd5bc5a` — this reviewer's own live provider observations.
- `reviews/escape-v2-independent-verifier-replay.json`: `1e4481d08f951365aed04f009c84caf1db3e7379fda7536a03838fb16c7049db` — independent execution of the unchanged frozen verifier.
- `reviews/escape-v2-independent-archive-crosscheck.json`: `cb0a9114942236105cba801019e3540cde7f3f9c0bc5d0b469651836e123fcaa` — separate actual archive/source/receipt/output/audit cross-check.

The final attestation is valid only for the exact archive and accepted-result hashes listed above. The initial failure is retained, and neither its failed candidate nor a future different archive inherits this acceptance.
