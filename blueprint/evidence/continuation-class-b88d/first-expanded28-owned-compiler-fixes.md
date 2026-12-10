# Owner repairs from the first expanded28 compiler run

Status: exact compiler-directed source repairs, pending a new build.

Evidence source is hosted run `48558582025` on commit `ff9880ed2826d713264a20664ff1f4270f3b2bff`. The complete durable raw log is Git blob `5976dbf3c87fb397c6db880e0332c781616f94a3`; the owned primary diagnostics and numerical goal were read directly in its lines 1223–1415. The log shows no further primary owned-source errors beyond the three reported categories below.

## Interior whole-disc estimate

Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalNativeInteriorDiscWholeMark.lean`.

Old blob `cb86c242551abcca2aac1032d8ee09a890d2d8bb`; new blob `92b0201513956dbd1e55f06de5cbedcb6ed102c0`.

Two exact repairs:

- Eight uses of `IR.prod I` are written explicitly as `ModelWithCorners.prod IR I`. The notation `IR` is the real-plane model; field notation on that notation token was parsed as an unknown identifier at lines 110 and 126, with dependent occurrences affected likewise. The explicit constructor is the same intended product model, including in the public smooth-embedding input. No model or smoothness order is changed.
- The elementary scalar identity at line 91 now uses `field_simp [hr.ne'] <;> norm_num`. The compiler had reduced it to the remaining numerical equality involving `2^2 = 4`. No inequality, tolerance or radius is changed.

## Occupied native source-area formula

Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMovingOccupiedUniform.lean`.

Old blob `5e6c40b282877672ada8bd25b77c9dd93e2e5f73`; new blob `86dcb6a58ed290cbcd6151bfa2955c924345c541`.

The only change restores `one_mul` in the explicit simplifier list for the transported integral of the constant function one. The current compiler result retains `1 * volume.real (...)`, so `mul_one` alone does not close the comparison. The affine footprint, signed density transport, native mass, fixed original clock and both public propositions are unchanged.

## Same formula in the actual interior consumer

Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalInteriorUnrepresentedWholeMark.lean`.

Old blob `c143abe8631677a775d09c711a3558e2ad0f4af6`; new blob `998265810f7f400214302945b074f0161e50aae0`.

The only change restores `one_mul` in the identical source-area change-of-variables simplifier list. This prevents the same observed constant-integral mismatch in the dependent actual consumer, which is currently blocked by the helper. No other proof body, public premise or output is altered.

The corresponding copied formula in `OriginalBoundaryAttachmentFill` was reported to its owner for the same repair. No current branch source was mutated by this agent; these are saved replacement blobs for root integration. No guard or linter is disabled.
