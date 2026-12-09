# Independent source review: exact upstream moving-coefficient repair

Repository: gexahedron/unit-vector-flows-lean.
Reviewer: integration_reviewer.
Upstream PR: 173.
Old upstream pin: ef8e08d8f6918e0fa2285c1ad0713dc47acfab21.
Reviewed upstream pin: 02600358a0e7149dc36b6a763656b37e99a7486b.

## Decision and limits

PASS for adopting the exact upstream files and the documentation-only consumer repin bound below. The reviewer independently fetched the files at the new commit, compared them to the old pin, reconstructed the coefficient change by four unique substitutions, and recomputed the SHA-256 digests.

This is source review only. No Lean process, current compiler result, full Audit/type transcript, dependency-graph traversal, or final action acceptance was obtained during this review. The execution environment remains unavailable. In particular, no equality of compiled old/new declaration types is claimed. The actual-index action remains Open.

The upstream sources are adopted without local edits and retain peer attribution. The separate two-owned-file repair review is blob 7e6ed99034b5077babfa25bcc282aa999583dc23 with binding 36cd35db383839f6a149a5e225caf529a73064b9.

## Exact upstream bindings

Paths are under JainFirst/Pairwise/.

| File | Exact Git blob at the reviewed upstream pin | SHA-256 | UTF-8 bytes |
| --- | --- | --- | --- |
| NativeRelativeContinuationSectionMovingCoefficients.lean | 27a3237a94eff112cc7f6dd435a471aa44084e8e | 04cb53cfeab27b3f0aeb45bdbef690882ae3bd4e06c6dd2b7c6417f4a250d823 | 9618 |
| NativeRelativeContinuationSectionJointReadout.lean | 3d514f97241018e41ed00aae01a28c3d68372457 | 6e3fce07b9aed72249f26d1ee11bc2d45fda33aa334ab4ee8bb57e9bc180893a | 10023 |
| NativeRelativeContinuationSectionMovingNormalize.lean | 05f47a09bb98489a8ccd3dff35c64538178ff85d | 3fdf2ca5a81a9c233bd0b48a57724dc1894d387ca5e39df272fa3250600d77a5 | 4243 |

The latter two files are byte-for-byte identical to their versions at ef8e08d8. The old coefficient source was blob 39679e4deaebd19babf16dcfa5f2c2b6365b3e48, SHA-256 bf886c2f07201c3deb83069e2e4a6a38cc446ebe0be8dcd277a76c912aa9036c.

## The four coefficient edits

Exactly four unique substitutions transform the complete old coefficient file into the new file:

1. Add include hform in before moving_coefficients_of_retained_readout.
2. Replace Model.prod by ModelWithCorners.prod Model in the target model of the smooth tangent-endomorphism claim.
3. Qualify TotalSpace.mk' as Bundle.TotalSpace.mk'.
4. Give the existing hDom application its intended argument explicitly: v := (background z, x).

All imports, section-variable declarations, and the written theorem binders and conclusion after the theorem keyword are byte-for-byte unchanged. The remaining proof text is unchanged after accounting for edits 2–4.

The hform change requires precise interpretation. The old source already declares hform : form.IsNondegenerate in its section and uses hform in the proof of smooth ambient Hamiltonian coefficients. The include command preserves that witness in the theorem's generalization. It can change the elaborated parameter list relative to what an incomplete old declaration would have produced, so this review does not call the compiled theorem type unchanged. It restores the intended nondegeneracy input, which the owned consumer already explicitly supplies. It does not demand an additional witness from that consumer.

The product-model and total-space edits name the intended existing constructions explicitly. They do not change the manifold model, ambient space, tangent bundle, symplectic form, or chosen tube. The explicit hDom argument specializes the existing domain argument to exactly the background jet and state displacement used immediately below it. The proof still obtains injectivity from the same coefficient-domain membership and then rewrites by the same hJet equality; no new domain or injectivity assumption is supplied.

The supplied S, its radius, original weight and boundary planes, reference neck, physical readout and clock, retained background jet, both original continuation families and fixed base parameters, and the pointwise identities for G and F remain the same. The two coefficient functions still realize the principal and zeroth native residual on the relativeMovingTube built from that S. No new index formula, Maslov equality, endpoint substitution, selected independent chart, or full-parameter Fredholm assertion is introduced by these edits.

## Owned consumer compatibility and documentation repin

The recovered owned consumer is
JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHJointRelativeIndexInterop.lean.

Its previously reviewed blob was bd4a285eb6361f2b35e4994f44ba13e7d7d91e71.
The reviewed documentation repin is blob 37c92fd9948f5627647d7fa2a4040f71ce4ca12a,
SHA-256 5ed9078b01df8a70b41838d9681c7c83952d40536cfd3ebab771d678435679dd,
21966 UTF-8 bytes.

An exact one-occurrence replacement of the upstream commit identifier in the header transforms the entire old consumer into this repin. Every byte from its exposed noncomputable section through the end of the file is identical. There are no import, theorem, proof, option or axiom-guard changes.

The existing call is:
moving_coefficients_of_retained_readout W forward hform Kplus Kminus bplus bminus
followed by the supplied S, reference neck, and the same C.readout, C.clock, C.compactFeature, C.background, background jet and coefficient-domain witnesses. Thus the intended nondegeneracy argument is already present at the call site. Whether the full current file elaborates must still be established by a fresh build.

The existing consumer's same-section argument, S/G/F/Σ/L construction and equality of the actual state derivative with the literal frozen operator are unmodified. Its paired original-data index statement, BOrig, full ordered end/chord data, weight, independent nonnegative necks and orientation are likewise unmodified. This is an inference from exact unchanged mathematical source bytes, not a substitute for checking the resulting compiled theorem types.

## How this updates the previous integration binding

The prior integration review is blob 375bbd55e9dd1e4a652c06f0e0dc968f550e63db with binding 7eb9f4d785a48ddc9a0b03264cb7af4df5d702b4. That historical review accurately binds the ef8e08d8 coefficient file and bd4a285e consumer. For the new assembled source checkpoint, this review supersedes only those two source bindings with 27a3237a and 37c92fd9 respectively. The two unchanged peer companions retain their exact blobs. The previously reviewed Audit and manifest are not modified by this peer adoption.

The full acceptance record must identify the new exact assembled tree, include these source bindings, and contain a fresh common build plus exhaustive Audit/type/contract evidence. Existing source-preservation reviews and failed old hosted logs must not be represented as a successful build of the new tree.
