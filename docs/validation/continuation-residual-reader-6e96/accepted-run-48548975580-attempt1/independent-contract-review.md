# Independent fresh acceptance review: residual reader

**Result: PASS for the exact two implementation modules and their exhaustive audit at proof source `9542f87ad69dbb6f0f20b6dd91942af416216b9c`.** The full continuation action remains **Open**.

## Immutable source and producer

The accepted proof tree is `8497b989cf8716b05f22d7807611dfaf7fced0eb`. [Hosted run 48548975580, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48548975580) checks out this proof commit explicitly. Its separate orchestration producer is `563e946997bc4a38d02feb8b02f7d2f60d43b577`; the reviewed workflow SHA256 is `eecaa2512f6b21fbd4f04cb80f6e003ed5a0f836a8bc54c8389ff8a5477037e7`. The live run API reports completed success.

| Logical source | SHA256 |
| --- | --- |
| `JainFirst.Analysis.SpatialChartHamiltonianResidualCorrection` | `9bf722dba2a4f24aaa0a551b9a096692b1f29944ae1a29b03b3f7182c980ba66` |
| `JainFirst.Pairwise.NativeContinuationPreglueReadoutResidualBound` | `075a90bbff26936d83f1c5dd3a01396aa72c98e134e0fafcd35a0acf374ef295` |
| `JainFirst.Pairwise.NativeContinuationPreglueResidualReaderAudit` | `76ca01da57db2f814cf4115df6df80b5995d517cabcb8e9c368b038ddf05c038` |

The manifest SHA256 is `5fccbfe3c986ed71fe9193a605f49d2aadb1d137bb953d599ea15a73213e5f91`. The exact official Lean 4.36.0 compiler hash is `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.

## Independent receipt verification

I separately ran the unchanged reviewed verifier `cec5a27b6a5c363876651818f7c9546f59e4ea334392fcb929b063ad7b5c4510` with the unchanged audit parser `d23ed60d7f0ca02d5b6d852864486f33f78fc869b0e415938dff23b0dc179d25`. My 51,888-byte output exactly matches SHA256 `c6db2911a14c56c4c047a85a0ad92d3651c4d034ecc4317ae16c60f33c2479f8`, independently reproduced by the build monitor.

The original readable artifact is `16408288452`: 1,905,825 ZIP bytes, SHA256 `4b0d7c9fda7aa3391bd0c7e85cb8e5d6c8e11e12b94cea5ea8005c208d734511`. I verified its live API identity. The verifier checks the original ZIP and all sixteen indexed text members, exact immutable sources, manifest, seven pinned controls, compiler identity and the actual fresh commands. It reconciles 40,235 inherited mappings and 89 distinct import receipts, excludes owned roots from inherited outputs, and confirms that the fresh audit imports both freshly compiled owners.

| Fresh root | Exit/status | Seconds |
| --- | --- | ---: |
| SpatialChartHamiltonianResidualCorrection | 0 / passed | 2.330153465270996 |
| NativeContinuationPreglueReadoutResidualBound | 0 / passed | 10.485909938812256 |
| NativeContinuationPreglueResidualReaderAudit | 0 / passed | 6.543358564376831 |

All three records report stable inputs. The summary is `strict-roots-passed-review-required`, exit 0. The original fresh audit log SHA256 is `0ab59087101668f176d6ea74eda550a2a026f42417842bbab10e0208987ff77c`. The strict-results SHA256 is `f08abc34a9b15c37495d339118bc30a4c0addcdbe8cc5eccd9f171b7c6554742`.

These are genuine hosted fresh compiler receipts. This review rehashes and reconciles their source, log, input and output records; it does **not** claim an independent download or replay of the inherited or generated binary artifacts. I ran no Lean compiler and mutated no build cache.

## Actual mathematical contracts

I checked all **nine full public types**, comprising **seven theorems and two definitions**, and both **actual definition bodies** in the fresh audit. Each rendered type and body is also byte-for-byte equal to its separately inspected historical incremental form. Acceptance here is bound to the new fresh records; the earlier failed run is not promoted to acceptance.

The generic theorem is in `JainFirst.Analysis`; the other eight heads are in `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft`.

| Required head | Verified mathematical content |
| --- | --- |
| `fderiv_spatialChartPerturbedCRResidual_in_frame_with_residual` | The product derivative at arbitrary fibre state retains the derivative of the reader applied to the actual residual. No residual-zero premise is inserted. |
| `preglueOutputReader` | Its body is the literal smooth Gram left inverse of `fiberDerivative A.readout`. |
| `exists_uniform_preglueOutputReader_fibre_deriv_bound` | One bound precedes every feature in the original compact carrier. It controls the reader's fibre derivative at zero, using the actual fixed coefficient geometry. |
| `preglueReaderResidualCoefficient` | Its body applies that reader derivative to the ambient image of the actual `continuationNativeResidual K centre z`, for the same framed section. |
| `preglue_zeroth_vertical_eq_ambientResidual` | The vertical image of the actual zeroth coefficient at the frame's origin is exactly the ambient physical residual on the open strip. |
| `preglue_zeroth_fderiv_eq_reader_plus_residual` | The actual fibre derivative of the zeroth coefficient equals the reader applied to the derivative of its vertical image, plus the retained residual correction. |
| `exists_uniform_preglueReaderResidualCoefficient_bound` | A constant chosen before the centre, framed section and point bounds the correction by the norm of that same ambient physical residual. |
| `negative_preglueReaderResidualCoefficient_exp_of_original_weight` | The original endpoint-rate supplier and negative exact collar yield a positive rate greater than the original weight and a constant before every sufficiently large neck and every admissible neck proof. The coefficient is evaluated on the actual `T.frames`. |
| `positive_preglueReaderResidualCoefficient_exp_of_original_weight` | The reflected positive statement preserves the same quantifier order, original weight, exact collar and actual frame family. |

The two linter annotations used in the compiler repairs preserve the original public instance premises. The fresh printed types confirm that preservation. No bounded-reader conclusion, coefficient-defect estimate, or preglue residual-zero assumption has been substituted for the geometric inputs.

The exhaustive actual-origin traversal reconciles **30 declarations: 8 private and 22 exported**. All 30 stored bodies are checked. The only recursive axioms are `propext`, `Classical.choice` and `Quot.sound`. The nine required public contracts and two printed definition bodies reconcile with that complete traversal, including generated and private declarations. There are no structure or recursor contracts in this scope.

## Scope of acceptance

This discharges the reviewed reader-residual identities and estimates under their printed hypotheses. The endpoint results retain their original endpoint-rate supplier and exact-collar inputs. They do not assert the complete splice comparison, central index-zero witness, common-parameter regularity construction, phase-sliced inverse, or the full Jain conjecture.

The mathematical implementations were authored by another agent. I supplied their independent source and contract review and prepared the audit specialization, whose controls were separately reviewed by the root agent. The executable receipt check and this mathematical interpretation are separate checks; both pass for the exact source above.
