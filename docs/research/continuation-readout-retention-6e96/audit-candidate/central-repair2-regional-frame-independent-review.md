# Independent review: central frame repair 2

**Result: PASS for the bounded source, API and mathematical delta. This is not compiler acceptance.** The original hosted run failed; the repaired source requires the unchanged fourteen-root fresh replay and review of its actual generated contracts. The full breaking/sliced-inverse action remains Open.

Reviewer: `/root/witness_geometry`, independently reviewing root-authored changes. Review completed 2026-12-10 23:39 UTC. No Lean compiler, source edit, workflow activation, archive download or cache operation was performed for this review.

## Immutable scope

Repository: `gexahedron/unit-vector-flows-lean`.

- Reviewed commit: [9764c798605e55b4a31f3758816e51903c9f43d4](https://github.com/gexahedron/unit-vector-flows-lean/commit/9764c798605e55b4a31f3758816e51903c9f43d4).
- Direct parent: `5cdc32f0f225d0a49e8c075f48a25482bbd55143`.
- Reviewed tree: `63c1ddb5323814089a33a7b925c2365f6b18e813`.
- Owner: `JainFirst/Pairwise/NativeContinuationPreglueReadoutRegionalFrame.lean`.
- Whole immutable compare contains exactly this modified owner and one added repair note: `docs/validation/continuation-central-cutoff-commutators-6e96/source-promotion/second-compiler-repair.json`. No other source, manifest, audit, compiler control or workflow changes occur in that commit.

| Item | Bytes | SHA256 | Git blob |
| --- | ---: | --- | --- |
| Original owner | 14,219 | `68021ecd949de659b75b4d5a9823566ea1ec5cc7913c938ab6f6fff5d6fb62ac` | `1f733a58f77982bf2f86b575008a1b689e192d23` |
| Repaired owner | 14,311 | `e7e4e95acfabf77512776ca39fdaa7fe0d047ced78701b6c4a7f190b86996fb2` | `06e09b6c09395cfdffcb78b2db0cb2c108d0be48` |
| Repair note | 2,931 | `7b2f4db44a0313627306bb4fb7caca59abd4d7bbde22d2521e287932b4e0ebd4` | `ee3c13725ab387a637cea2aed9795b64c66b99c6` |

The complete old and new files were read and hashed, not just the displayed patch.

## Binding to the original failure

The independently read terminal run API identifies [run 48670097150, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48670097150), orchestration `20f8cd1f8361c48d091b8cdeddf6ea29f77325ce`, branch `validation/continuation-central-cutoff-commutators-repair1-6e96`, and workflow `.github/workflows/central-cutoff-commutators-reviewed-cache-6e96.yml`. Job `149593550357` and the run conclude **failure**. Its incremental/fresh-check step 14 failed; readable collection and upload steps 15 and 16 succeeded.

I independently fetched the original decoded full job log: **163,198 bytes**, SHA256 `a98cb03eb788ffeee46530a17d42e0b230cf368f5fc01e84497952d000e5a959`. Removing only the Actions timestamp prefixes from the indexed incremental text, with its original terminal newline, reconstructs **5,028 bytes**, SHA256 `7907e858903645accfce350c26c1dcb86bc475e270dd13aac666d1692cf9f21b`. This matches the original printed index exactly. It is a verified text reconstruction from the original job log, not a claim of native archive extraction.

The actual owner diagnostics are:

1. Line 81: the automatically included `[FiniteDimensional ℝ Amb]` is unused in the private `component_vertical_atState`.
2. Line 114: the centre readout identity produces the literal ambient derivative composed with the fibre inclusion, while the goal uses opaque `fiberDerivative`.
3. Line 122: the same opaque derivative obstructs the private left-inverse application.
4. Lines 216 and 240: the extra simplifications of `hFrames` make no progress.

Only the RegionalFrame owner fails in this incremental record; `SpatialTubeHamiltonianLocalIntertwining` built. That observation does not establish acceptance of the complete dependency closure, nor was there a successful fresh audit.

## Exact source transformation

I independently applied all five disclosed substitution groups to the complete original owner and reproduced every repaired byte. The reverse transformation, including reinsertion of the two deleted simplification lines at their unique anchors, reproduces every original byte.

| Change | Scope | Review |
| --- | --- | --- |
| Direct `import all ...CompactFiberDerivative` | One already transitively imported definition owner | Exposes the body needed for the two literal derivative conversions. It adds no mathematical premise or replacement geometry. |
| `omit [FiniteDimensional ℝ Amb] in` | Exactly one private helper | Removes precisely the compiler-reported unused class from that helper's inferred telescope. Public statements and all other declarations are unchanged; no file-wide linter setting is introduced. |
| Add `fiberDerivative` to the first `simpa only` | Private centre vertical-derivative proof | Converts the actual derivative to the existing defined fibre derivative, then uses the original continuous-linear equivalence cancellation. |
| Explicit `simpa only [fiberDerivative]` with `W.tube.frame 0 z a` | Private centre left-inverse proof | Applies the same smooth left-inverse theorem to the actual frame vector with the original readout-injectivity certificate. |
| Delete two no-progress simplifications | Lower and upper forward-plane proof bodies | The unchanged frame equality is already at source shift zero; the subsequent rewrite and the original plane argument remain in place. |

The relevant pinned production owner is [CompactFiberDerivative.lean at the exact parent](https://github.com/gexahedron/unit-vector-flows-lean/blob/5cdc32f0f225d0a49e8c075f48a25482bbd55143/JainFirst/Floer/V4/PairExistence/CompactFiberDerivative.lean): **6,001 bytes**, SHA256 `09e11a45ae413acee780d969f027db5c453f8df8c6baac5bd8a7e30f4de0b31b`, Git blob `6d8ea24eef4b77515581e48c875278e8e5e57630`. Its definition is exactly:

```lean
def fiberDerivative (F : Z × V → W) (p : Z × V) : V →L[ℝ] W :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ Z V)
```

That exact expression is the one printed in the two mismatches. The direct visibility change therefore addresses a concrete reported API obstruction rather than introducing a different derivative or chart.

## Public contracts and mathematical scope

All seven public theorem headers are byte-identical:

- `componentToPreglueReadout_eq_frames`
- `preglueToComponentReadout_eq_frames`
- `preglue_component_readout_inverse`
- `componentToPreglueReadout_mem_lower_plane`
- `componentToPreglueReadout_mem_upper_plane`
- `preglueToComponentReadout_mem_lower_plane`
- `preglueToComponentReadout_mem_upper_plane`

The complete repaired source retains the same selected chart, represented state, original tube radius, weight, physical point, preglue frame and both original boundary planes. The actual pointwise physical-coincidence assumption is still explicit where it is needed. The trace arguments still consume the original brane/tangent certificates; support equality is not substituted for tangent-space equality. No old weak witness is enriched or reselected.

The actual frame composition and its inverse remain justified only on their stated physical coincidence domains. This repair does not infer a full first-jet identity from pointwise frame equality, discard the nonzero residual elsewhere, create a global boundary-plane assertion outside the original premises, or assume a weighted translation isometry.

The other thirteen required roots, exhaustive audit, fourteen-root contribution manifest, comparison base `9b42308384135afc99512ca7d6b3672fe677797b`, and all compiler/controller controls are unchanged by the complete two-file compare. This statement concerns unchanged source bytes; it is not a claim that pending roots have passed.

## Conclusion and remaining gate

No concrete mathematical or source/API defect was found in this bounded repair. The changes faithfully target the five observed diagnostics and preserve every public contract. The private unused-class removal is the only intended private-telescope change.

A subsequent genuine hosted build must still elaborate these exact bytes, replay all fourteen owned roots from fresh outputs, and produce the unchanged exhaustive audit for independent contract review. This report does not declare that the repair compiled or that the full action is closed.
