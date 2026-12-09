# Moving-track coefficient labels: compiler status and source repairs

The current proof source is `863f809080d7226119f55e3000227c1b39029333`. **Full fresh acceptance remains pending.** The action remains Open. No complete runtime audit or proof-evidence projection has been accepted or published by the work described here.

## Genuine common-run diagnostics

At source `bbbf2576088cfd9465eaf883f1befc0f3d1b017c`, common run `1796854908992105100` freshly checked Geometry and NativeView successfully, with six output companions each. OriginalContract failed. At line 117 the local profile notation was parsed so that `prof q`, a function of type `ℝ → ℝ`, appeared where `And` expected a proposition. The compiler also reported unexpected closing parentheses at lines 227, 236, 255, 267 and 288. Audit was blocked by the failed owned import and did not execute.

The first narrow correction added explicit maximum argument precedence to five local notation declarations. Independent source review verified that the expansions, theorem statement text, proof terms, imports and mathematical parameters otherwise remained unchanged. This produced source `b8bd45498dc78c4ce92e54413239e015b54e60b7`.

At that source, common run `1796855416610354289` again passed Geometry and NativeView but reported one remaining OriginalContract parser error at line 274: an unexpected identifier in the application `HTrack T q`. Audit was again blocked. The second source correction groups the notation's family value explicitly as `(HTrack T) q`. Independent review verified that this adds only two parentheses and preserves the original H-track family, parameter and boundary assertion. It yields the current source commit.

These are Lean parser/application corrections. The source reviews found no mathematical discrepancy requiring an amendment to the paper. They do not establish that the corrected file has completed elaboration.

## Current diagnostic attempt

A subsequent scoped diagnostic attempt at the current source terminated the actual OriginalContract compiler process with return code `-9`. Its Lean log is empty, it produced no output companions, and the recorded inputs remained stable. Audit did not start. This diagnostic is explicitly unaccepted and cannot replace the complete four-root common gate. An empty log from a terminated process does not identify a Lean theorem or type error.

The latest attempt supplies no successful OriginalContract/Audit result. The current-source complete common gate has not yet produced accepted evidence. The guarded public projector remains unexecuted.

## Exact record bindings and acceptance boundary

| Record | SHA256 |
| --- | --- |
| First common-run OriginalContract log | `5a51d93785d1aa501096b12bd44785054885516a5205280d03f3947613cbd052` |
| Second common-run OriginalContract log | `0f1dc111b70219574600afb8fe4e982ccc64acded5933e7df883a12a4b1ea72b` |
| Current-source failed diagnostic receipt | `e1a914bdd93736fba2201a6365f1fc086fd9e78b0645286ded162b6e9fc91fb0` |
| Current-source diagnostic sequence result | `4374dbfbe0c189594e608e6855de7cc80fac37fe55757b19820abd53f6deded0` |

The complete raw records remain local. This summary deliberately contains no raw host paths, environment values or CPU/memory/I/O observations. It does not change a failure into acceptance, infer successful execution from source review, or authorize either historical raw archive's publication.

Acceptance still requires a successful source-pinned common run of Geometry, NativeView, OriginalContract and Audit, all 24 original output companions, the complete actual mathematical transcript and independent evidence/original-contract review. The original relative-family construction remains a separate open prerequisite even after the fixed-label attachment is accepted.
