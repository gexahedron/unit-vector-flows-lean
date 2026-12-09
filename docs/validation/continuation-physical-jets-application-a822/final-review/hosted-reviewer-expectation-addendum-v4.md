# V4 reviewer expectation update

**Preparation only: no v4 artifact or compiler result has been reviewed.** Historical reviewers remain unchanged.

| Expected input | Commitment |
| --- | --- |
| Proof source | `e5c73b8dd1ce617983554552d2610fa97e990345` |
| Proof tree | `3265e65c6b0e1fd2b00ee6911ec033ccd0e27f2a` |
| Controller | `251a6509ae5ad8a470f965a1a6faaa5f8b52b843` |
| Run / attempt / job | `48356443837` / `1` / `148490844075` |
| Workflow blob | `b45afd968111ffd792f47464dec88d27b10e1189` |
| Workflow SHA-256 | `abd1b776e4d235d66a7bbd0821ebf280b94818de06b957d09e1d2421769603eb` |
| V4 reviewer SHA-256 | `79ec6fd7e6a0bb636a12f2afb723b211b87581aea512a6d10d021697bbfa8613` |

An independent immutable GitHub file fetch confirms the workflow blob; the only workflow change from v3 is the proof SHA. The immutable proof diff changes only `RetainedFamilies.lean`, from SHA-256 `6842ac55d1690acf34f02d85cbaf4f914f7becf9f4e5b35f6462c10910464c7a` to `de40a182ca8a9b8448f149818bb9a8a4b431d24b3d3097b4ad8079704a77dcf5`. The two exact changes are a direct public import of the existing `CrossBlock.Compactness.Cylinder` module and full qualification of its existing ambient-isometry theorem. Reconstructing those two changes reproduces the corrected file byte for byte.

The independent source review `independent-retained-isometry-import-review-v3.json` binds those same hashes, with review SHA-256 `54c4283eeaad488da0d7415fc221a7e7964b97a9beeb171dbb4680a7ae5eb6b3`. The source theorem remains unchanged at SHA-256 `b6743f1286e91b45c996054ebda4263ff07eda01e835b80c45a40a4341f4ce67` and uses the existing `Fintype D` assumption. Its module was already in the previous project closure according to the independent review. **The direct-import inventory changes and must be freshly checked.** No acceptance is inherited merely from the unchanged closure size.

The v4 helper changes five frozen identity constants and two version labels only. Fifteen functions/classes, including the complete artifact/receipt/import/output/audit verifier, are AST-identical to v3. Normalizing the two labels makes `main` AST-identical too. Every assertion and acceptance decision remains unchanged.

Source-only preparation passed for 3,314 project sources, twelve implementation roots plus `ApplicationAudit`, 44 public heads, 10 definition contracts, and 12 dependency fields. It checks the unchanged generic core, checker/gate, manifest, audit, and configuration commitments. The artifact gate still requires authentic run/job/artifact snapshots, the independent archive digest, complete stable fresh checks for every owned root, actual emitted audit records, and separate original-contract review.

| Record | SHA-256 |
| --- | --- |
| `hosted-reviewer-expectation-addendum-v4.json` | `eff9d04e1ae68fda7f485daa6fa2ddcc6595226644d21a96fe215612864f3d35` |
| `hosted-review-helper-preparation-v4.json` | `6aa0c922de9e8b1c86f9a9fcce6e437902f5231bdf0d61c4cceaacfe06931119` |
| `hosted-review-helper-v4.diff` | `86422d83da8e51ef92b999e53df512aabc144f98c352a3e00ed3c8a7b75edb92` |

No local Lean process, cache download, repository edit, publication, or v4 artifact acceptance occurred in this preparation.
