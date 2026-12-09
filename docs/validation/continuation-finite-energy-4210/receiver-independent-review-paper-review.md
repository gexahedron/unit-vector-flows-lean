# Independent review of the continuation finite-energy evidence receiver

Date: 2026-12-09  
Reviewer: paper_review, a separate agent from the receiver author cache_validation.  
Reviewed receiver commit: `6dce5598d795e60d6b53ec1b1f1c1d301cf83f4a`  
Reviewed receiver tree: `558e0f66d19cf9ccdcef0f10d92c335ed4b2f2df`  
Reviewed proof head: `a85dae74dca74188be2acc09288f8dc205b528cc`  
Reviewed proof tree: `51b0ba9aece19d1ccdc09b20ceaf0ae1e5888dc9`

## Decision and present evidence boundary

No source-level blocking defect was found in the receiver script, its pinned specification, or its inert workflow proposal. The proposed receiver is suitable for the specified successful common-checker run, subject to its own hosted syntax check and successful execution.

The original proof producer `48310532278`, attempt `1`, was still pending when this review read the provider API. No successful receipt, compiler result, receiver result, or mathematical acceptance is asserted here. The workspace was offline, so this review used immutable GitHub source and API responses and did not execute Python or Lean. The workflow proposal remains stored as `receiver-workflow.yml.txt`; this review neither activates nor dispatches it.

The receiver checks transport integrity, the original producer identity, unchanged common build controls, fresh owned results, complete transcript inventories and recursive axioms. The separate independent original-contract review and assessment of the actual printed types and contract bodies remain required for proof acceptance. That distinction is also explicit in the receiver's output.

## Exact reviewed controls

All paths below are relative to the repository and refer to the receiver commit above.

| Path | Git blob | Independently recomputed SHA256 |
| --- | --- | --- |
| `tools/lean/continuation_finite_energy_receive_4210.py` | `81151e7f289cd4f0dcfdf1daacc42c5420cbd42e` | `8bb10cbf4d595717480aebf22ad23413c901a86893073dd5320af8ec165ac69e` |
| `docs/validation/continuation-finite-energy-4210/receiver-spec.json` | `18908c7066272d01fa38c902ccf52dfb2390c5bc` | `11ce0f19b50a36552e338acae5539a1a76ca5dab9fed51a4758a917b5f57bf83` |
| `docs/validation/continuation-finite-energy-4210/receiver-workflow.yml.txt` | `f95fa984460d2a9c912c3b49af5844f07eb90d9b` | `847a435a45093227698c44a8f487490464cfa1d0f9e909961c0f3da56188e3cd` |

The parent of the receiver commit is exactly the reviewed proof head. Its three additive control files leave the proof sources unchanged.

The producer implementation was also read at the immutable proof head. Relevant independent hashes are:

| Producer control | SHA256 |
| --- | --- |
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| `tools/lean/lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |
| `.github/workflows/lean-ci.yml` | `1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45` |
| `ci/lean/contributions/continuation-finite-energy-4210.json` | `5f520740abfa34d5bf018cbb479f6e762872e875c2c4eca5c625ae8780e55f02` |

## Original provider identity and API assumptions

The script requests the exact run-attempt endpoint and checks run ID, attempt, successful completed status, immutable proof head, PR event, common workflow path and same-repository head. It then requests that attempt's job collection and requires the one successful `lean` job and each relevant successful installation, planning, cache, build, packaging and upload step.

The API shape assumptions were checked through the GitHub connector. For the target run, the exact attempt endpoint returned run ID `48310532278`, attempt `1`, event `pull_request`, path `.github/workflows/lean-ci.yml`, same-repository head, and PR `148`. Its published base was `34094ae6cdde2fced418063e4d096645aeaabc59`. Jobs and artifacts were empty while pending.

For the completed common baseline `48301018681`, attempt `1`, the provider returned one `lean` job with the script's exact required step names. Its artifact `16283546905` had the expected name `lean-checkpoint-1`, `size_in_bytes`, a `sha256:` digest, and `workflow_run.id` and `workflow_run.head_sha`. This validates the currently used field and endpoint shapes; the receiver must still obtain and validate the target producer's own completed data.

The receiver selects exactly one unexpired artifact named for the pinned attempt, binds it to the original run ID, downloads by provider artifact ID, and checks both the provider ZIP digest and declared byte count. The inner checkpoint checksum is then checked independently. The final report records run, attempt, job, artifact, provider digest and archive digest.

The token is sent only to the API endpoint. Redirect downloads construct a new token-free request. This review found no shell execution, Git write, workflow dispatch or repository API mutation in the receiver.

## Actual compiled merge and source binding

The API proof head and the PR checkout are distinct identities in the common workflow. The receiver handles that distinction explicitly.

It checks checkpoint producer repository, run, attempt, event and `GITHUB_SHA`; binds the checkpoint source commit to the producer's logged planning commit; retrieves that immutable Git commit; and requires its two parents to be the exact proof head and the base published with the original run's PR entry. It also checks the proof commit's expected tree.

For every owned source, the receiver fetches the actual executed commit's GitHub bytes and compares SHA256 with the independently reviewed specification. I separately recomputed all seven source hashes from the published proof head and found exact agreement with that specification.

For the common workflow, checker, compiler gate, three configuration files and contribution manifest, it compares actual checkout bytes with the pinned proof head's bytes. It separately fetches the file identified by `GITHUB_WORKFLOW_SHA` and requires the same workflow bytes. The checkpoint's compiler executable digest, version, Lake version, platform, architecture, complete ABI key and configuration digests must match the pinned values and source configuration.

An independent recomputation using the pinned source configuration digests and the exact `ci.py` sorted-JSON identity encoding gave ABI key `46bc52e7df9951794fac271d46a5013a`, matching the specification. The schema string and configuration inventory also agree exactly with the producer.

This establishes the intended producer/control association under the repository's existing trusted common-Lake workflow. It does not claim an independent clean rebuild of every inherited library.

## Safe archive handling and retained evidence

The outer ZIP must contain exactly the two expected fixed filenames. Directory and link entries are rejected. The ZIP download and member bounds prevent unbounded reception under the expected scenario.

The tar stream requires the bounded checkpoint marker first. Every member must be a regular file, have a canonical relative POSIX name, avoid parent components and backslashes, and occur exactly once. Inventory entries must carry SHA256 values and belong either to the pinned ABI cache namespace or to a numeric run directory. The receiver checks the exact complete member inventory and hashes every member body.

The common 64 GiB total unpacked bound is retained. Only raw run material is written out; its total has an additional 384 MiB bound. Cache members are streamed through hashing and remain outside the restored cache. Files are created exclusively under a new task-owned output directory.

No source or binary from the checkpoint is imported or executed. The receiver does not invoke Lean, Lake, a subprocess, a shell, or cache restoration. The eventual workflow's syntax check concerns only the independently reviewed receiver source.

## Fresh owned results and ordinary cache provenance

The original common checker compiles owned roots afresh into a private namespace, excludes cached owned outputs, records exact source/compiler/import/output/log hashes, checks source and dependency stability, and checks the inherited namespace again after the fresh pass. Its packer intentionally retains only owned fresh outputs; borrowed dependency bodies already belong to the common incremental cache.

The receiver requires one current run, the exact contribution action, the exact seven-root plan, the sole Audit root, the pinned source hash dictionary, and agreement between plan, summary and checkpoint identity. It requires the successful strict status, zero exit code, stable inherited inputs, and exactly one successful record for every owned root.

For each record it checks the warning-as-error, single-thread and 10000 MiB compiler arguments, the fresh output paths, the gate/compiler argument agreement, exact source/compiler hashes, raw transcript digest, and exact six-facet output inventory:

- `.olean`
- `.olean.private`
- `.olean.server`
- `.ir`
- `.ir.sig`
- `.ilean`

Every owned facet is rehashed from its retained body. An owned import must refer to an earlier fresh owner and match that owner's recorded output digest. The inherited namespace must not contain owned outputs.

The original job must show restoration from the compatible common ABI cache prefix. Whether every inherited input also appears as a top-level raw body in the checkpoint is reported separately and is explicitly not an acceptance gate. That matches the repository's standard Lake cache model and the producer's deliberate omission of duplicated borrowed outputs.

One intentional scenario restriction deserves preservation in future reuse: the receiver requires evidence of an actual compatible cache hit. A cold but otherwise successful build would need a separately reviewed receiver policy or revised specification. This restriction is appropriate for the currently selected cached producer.

## Exact audit inventory and semantic handoff

The specification's required name, actual owner and kind inventory was mechanically compared with the literal `required` rows in the pinned Audit source: all 24 rows agree, comprising 21 theorems and three definitions in six implementation origins.

The seven fresh roots are FramedEnergy, PreglueLp, PreglueComponents, Compact, Moving, Paper and Audit under `JainFirst.Unconditional.ContinuationFiniteEnergy`.

The complete audit transcript must contain:

- The exact 24 public name/kind/owner rows, with nonempty types and no printed omission character.
- Exactly the three contract bodies: `CompactFiniteEnergy`, `MovingFiniteEnergy` and `PaperFiniteEnergy`, each with the expected owner and an untruncated nonempty body.
- Unique actual-origin declaration rows, including private and generated declarations, with recursive axioms contained in `propext`, `Classical.choice`, and `Quot.sound`.
- Exactly the six origin summaries and one total, with declaration, private, exported and required-public kind counts reconciled against the rows.
- Public type fingerprints matching their corresponding exhaustive-origin rows.
- Complete and consistent per-origin and global axiom unions.

The receiver saves both the raw log and parsed rows. Source review confirms that the Audit itself inspects actual module origins, uses direct public and import-all imports, rejects open types and contract values, and recursively collects axioms for every declaration owned by the six sources.

A reviewer must still read the successful run's actual printed types and the three contract bodies in conjunction with the independent original-contract review. Receiver control success alone does not close the blueprint action.

## Remaining execution steps

The owner should preserve the exact control hashes above when activating the workflow on the separate receiver branch. If the proof head, run attempt, compiler identity or source bytes change, the specification and this review need a corresponding update.

After the original producer succeeds, the receiver's hosted syntax and reception steps can establish whether the real artifact satisfies these reviewed controls. Any rejection should remain an explicit incomplete evidence result. The original source proof and mathematical review remain frozen until a concrete compiler diagnostic requires an owned source correction.

No proof source, existing workflow, action status or repository ref other than this isolated review branch was changed by this review.
