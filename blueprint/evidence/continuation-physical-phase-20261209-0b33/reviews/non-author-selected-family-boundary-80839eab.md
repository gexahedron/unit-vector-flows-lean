# Independent non-author review: boundary traces on the exact equation-selected family

Reviewer: `/root/final_contract_review`. Date: 2026-12-09.
This reviewer authored neither the phase source, the equation adapter, nor this boundary attachment. This is an additive follow-up to `non-author-original-contract-ddb652cd.md` (review blob `6840c234157027ba0201ffd59a8df97011f87805`). No compiler, build, cache or runtime operation was run.

## Verdict

**Bounded source-level GO** for the added `equationRetainedPaperBoundaryTraces` definition. It constructs the previously missing boundary-trace input on the exact `continuousRetainedPaperFrames` value already used by the phase adapter. Its source adds no analytic premise and asserts no equality with an older independently selected frame or trace value. Full elaboration, the enlarged integration audit and exact artifact acceptance remain pending.

## Immutable inputs inspected

| Item | Pin |
| --- | --- |
| Helper commit | `80839eab1389bf5a8f7808a454640e2c004f7d09` |
| Revised EquationPredecessor.lean blob | `22858b72b688be4eac7aa305832b1b0740c0ab16` |
| Revised source SHA256, independently recomputed | `5fb45b80245fa74b1ee966de1849c4c55d62f6323dee28a96dc8f28c52404a7a` |
| Preserved six-head adapter blob | `2da594edb47a847e1867bd9056c43813343e8e32` |
| Preserved source SHA256, independently recomputed | `298aa8a0d637b68fb783458fb8dd144997ea16c4e47c55ee478c2caa7a9ccc09` |
| Main snapshot | `cd1598997c9a2424672a254c4079ef8789996640` |
| Equation predecessor | `ce64be11f681e2d7f4a14d503af8c8fc723df174` |
| Prior integration head | `eac6407bcc72539ba756e1b732ae1a17e6879c45` |
| Author's scoped metadata blob | `7d52e9f91829416dc5e8ad91152d43d9eeac7447` |

I read the actual [revised adapter](https://github.com/gexahedron/unit-vector-flows-lean/blob/80839eab1389bf5a8f7808a454640e2c004f7d09/JainFirst/Unconditional/ContinuationPhysicalPhase/EquationPredecessor.lean). Removing the one new public import and the complete appended `BoundaryAttachment` section, including its separating blank line, reproduces the previous adapter text byte-for-byte. The appended section contains exactly one named declaration: `JainFirst.Unconditional.ContinuationPhysicalPhase.equationRetainedPaperBoundaryTraces`. The previous six declarations and proof bodies remain intact.

I fetched and compared [ContinuationBreakingTraces/Paper.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/cd1598997c9a2424672a254c4079ef8789996640/JainFirst/Unconditional/ContinuationBreakingTraces/Paper.lean) independently at all three main/predecessor/prior-integration pins. They have identical bytes, blob `9f458c75614998c8e76c6aceb1a4a627f52b1c6b`, and independently recomputed SHA256 `662342c601d308bf229f28b383a9a3e5158b545389aa7bdadd0e96bb6eb415a4`. The original `ContinuationBreakingFrames/Paper.lean` is also byte-identical between main and the predecessor, blob `5b2d9d525e23d3d859a6edb6670f1976721ee3f6`.

## Signature and same-family check

The result is literally:

```lean
RetainedPaperBoundaryTraces hQ W ordinaryAxes F aL δ problem
  (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem)
```

The proof binds that selected value once as `T`. It then applies the existing arbitrary-family trace producers to explicit `T b` or `T c` arguments and uses `retainedCompactBoundaryTraces` / `retainedMovingBoundaryTraces` to select trace certificates about those values. Those selectors choose only trace data; their types do not return new frames.

I inspected both retained trace structure definitions and the actual producer signatures. `compactBoundaryTracesOf_of_end` accepts the supplied retained family; its proof derives the brane facts from the given nondegenerate end and invokes the negative/positive trace theorems on its exact families. `movingBoundaryTracesOf_of_embeddings` likewise invokes both signed moving trace theorems on the exact supplied family. Their finite-dimensional assumptions concern physical/chord-coordinate models, not the Sobolev source.

| Original branch | Supplied proof data and retained family |
| --- | --- |
| `ordinary` | Original stage nondegenerate end; explicit `T b` |
| `compactPhysical` | Original physical cylindrical end; explicit `T b` |
| `compactFinal` | Original final nondegenerate end; explicit `T b` |
| `ordinaryToIncoming` | Original incoming cylindrical brane pair; explicit `T b` |
| `incomingToOrdinary` | Same original incoming brane pair; explicit `T b` |
| `selectedCompact` | Original selected `pminus` end certificate for the shared branes; explicit `T b` |
| `ordinaryToSelectedIncoming` | Original selected incoming end certificate; explicit `T b` |
| `selectedIncomingToOrdinary` | Original selected incoming end certificate; explicit `T b` |
| `selectedMoving` | Original lower/upper embeddings and their proved closed ranges; explicit `T c`, original arbitrary `forward` |

The branch terms match the corresponding original trace producer branches, while making the retained-family argument explicit. The selected-moving branch uses the same original height datum, buffered window, outgoing profile, lower embedding, upper embedding and closed-range theorems. No frame, endpoint, boundary brane, gauge, weight or source norm is changed.

## Radius and downstream consumer scope

I read `ContinuationBreakingTraces/Interfaces.lean`, blob `d53c51d59f31faba69b49360a66b175ca2faf1c4`. An attached `BreakingBoundaryTraces T` has a positive uniform trace-validity radius bounded by `T.coefficients.radius` and an eventual threshold. This is the existing boundary-trace contract. Selecting this certificate does not modify the original tube radius or the phase construction's exact identity on every original regional state. This review does not claim that the boundary equivalence itself holds on the full original tube ball when the existing certificate only supplies a smaller validity ball.

I independently read the actual main [ContinuationNearbyCoordinates/Paper.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/cd1598997c9a2424672a254c4079ef8789996640/JainFirst/Unconditional/ContinuationNearbyCoordinates/Paper.lean), blob `b50024df86dddfa7284bdc9307bc6da34506ffea`. Its `paperNearbyCoordinates_of_retained` accepts arbitrary `T : RetainedPaperFrames ...` and `B : RetainedPaperBoundaryTraces ... T`. The new definition supplies precisely this `B` for the same selected `T` used by `equationRetainedPaperPhaseContract`. Thus the previously stated selector mismatch has a concrete same-family attachment for this generic consumer; no equality with the old convenience selector is needed.

That consumer retains its independent `OriginalPacketCylindricalWeight` input. The new boundary attachment does not prove or remove that weight certificate. It also does not redirect an unrelated consumer already fixed to the old selector: such a consumer must use the arbitrary-family interface explicitly. The adapter correctly imports only the trace module, without adding a nearby-coordinate import or claiming a new nearby-coordinate theorem.

## Required executable follow-through

This addition raises the adapter to seven public heads: two definitions and five theorems. Its new definition requires an expanded-body record. The full integration inventory should therefore be 34 owners, 264 required heads and 57 expanded definitions; the primary phase inventory remains 33/257/55 and the native-core inventory remains 12/49/7.

The new source composition, protected inventory/recipe pins, full compilation, rendered-type/body review and exhaustive actual-origin/recursive-Std3 checks must cover this exact added definition. This review establishes source correspondence only; it does not claim that the enlarged audit or selected integration has run successfully.

Only this additive review file is created by the reviewer. No Lean source, manuscript, gate, primary ref, integration ref or main ref is changed by this review.
