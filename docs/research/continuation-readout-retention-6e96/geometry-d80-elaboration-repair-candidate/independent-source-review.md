# Independent review of the d80 geometry elaboration repair

**Result: PASS for the exact source delta, mathematical preservation and inspected API uses. The repair is uncompiled; no successful fix, fresh audit or ten-owner acceptance is claimed.**

## Immutable sources and actual diagnostic

The failed proof source is `d80edaa713e4a0dbf202603a4e45513301485960`. Its owner `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry` has SHA256 `280197d5b382295321fe57fe906a7d13a0d4f3d34e08c3c9565f74704e9b87dc`.

The reviewed repair is frozen at research commit `4111e30e8fc7523b334664d6412cadcf382c1eba`, tree `c2a11afbb4c69019588f51720eb831488e1bb418`, under `docs/research/continuation-readout-retention-6e96/geometry-d80-elaboration-repair-candidate/`.

- New source: 244 physical LF lines, 12,696 UTF-8 bytes.
- New SHA256: `29d3bbb60fee514a818237d243af0f9b30aed1ec394e5c1c78b6983318f45a2f`.
- New Git blob: `892ff3599bca27c498a898bae9cc30c7151f5314`.
- Exact diff SHA256: `64db6372a889033ae4d08c2887d1dfe250a18b99fbeb5005d336809c878ab67a`.

I fetched the complete immutable source and diff and checked both byte hashes. The research checkpoint is one child of `b80a6578a4986a109c76c0869688c60faa1c0a99`, adding exactly 14 files inside the stated research prefix, with no production path changed.

Original run `48543416483/1`, job `149141145513`, failed incrementally before fresh replay. Its full job log SHA256 is `180470d5bae1826e128e8db2d422eb9d97b63e2856aaaea06679109da0e377ec`; its original incremental log is 4,874 bytes with SHA256 `18679a3aeb58c1bbd816bf9f4d48c03e39dabe35ddacbe9e0bf3c957a1217f87`. I independently verified those original records and the small hosted artifact. The earlier detailed failure inspection remains at review commit `e2fefdc11b067e2bf46ae01a2378286f9eda78c0`, SHA256 `594ad877cc1f43073c7ba1accb5410bfaeb8d103ec1cf19d8dece5e6dfdc6165`.

The actual diagnostics separate two issues: unknown long background field expressions in the two feature proof bodies, and six deterministic `whnf` heartbeat limits exactly at the final state argument of `RetainedReadoutAt (X := X) incl C x`. The original log does not establish which hidden index causes the expensive reduction.

## Exact eight-edit scope

An independent mechanical reversal of the six explicit-index applications and the two replaced feature proof bodies recovers every byte of the old `280197d5` source. Both structure declaration blocks, their fields, imports, all remaining proofs and the 4,800,000 heartbeat setting are byte-identical.

The two feature theorem headers are unchanged. Six written applications of `RetainedReadoutAt` acquire explicit named arguments, so the surrounding headers/result type are not textually identical. These arguments name only their original in-scope values; this review does not describe them as new hypotheses.

## Typed background proofs

The new local `b : Point →ᵇ Jet` is the fully qualified existing projection

`ContinuationSectionCoefficients.background (Z := Jet) (RetainedNativeChart.coefficients C)`.

Thus it is definitionally the same coefficient background of the same chart C. The companion smoothness proof is the existing `background_smooth` projection of that same coefficient record. These public fields are reached by the original import chain; the repair adds no import, certificate field or smoothness assumption.

The smoothness proof projects the stored background to its first component and uses the original `g.background_jet` equality. The final congruence has the correct orientation: the desired feature function equals the first projection of the smooth stored background.

The first-jet estimate still chooses the literal constant ‖b‖. It bounds the second component of b(z) by the bounded-continuous-function norm, then rewrites that component by the same true background-jet equality. It assumes neither a feature derivative bound nor a frame bound and changes no radius or domain.

The inspected public APIs are the original `NativeSelectedContinuationRegularityData`, SHA256 `a890351859b165d005e9bb197bccbdf182eb96ca280d88a68dff553f7907d507`, and `NativeSelectedContinuationFredholmChartData`, SHA256 `f122b2bf17040c47972693cb082cfd610c189967053097c26772369e68bfe8c5`.

## Exact original state and geometric indices

Each of the six failing applications now explicitly supplies the original E, A, X, H, M, I, form, reference continuation data, endpoint data, open/compact sets, family, δ, boundary supports, named branes, full end maps, incl, C and x.

All those names already occur in the original section and structure parameter types. The written state remains exactly `StripW1p δ C.planes 4`. The same C and x are supplied explicitly; no chart, state, parameter, weight, norm, radius or endpoint is reselected or replaced.

The actual native-solution constructor keeps its body unchanged: the original map equality `C.tube.map x = v.map` and end jets of that same v produce the physical derivative bound. It does not replace this bound by one at C.centre. Strict margin, smooth coordinate, compact injective domain, off-centre readout identity and readout first-jet proofs are also unchanged.

## Acceptance boundary

The repair addresses the observed identifier forms and makes the original dependent indices explicit. It is a faithful elaboration candidate, but source inspection cannot establish that it resolves every reported timeout or that downstream owners elaborate. A fresh compiler run and the unchanged complete actual-origin audit remain required.

This review covers the repaired owner bytes; any later production promotion must independently preserve the other owners, audit, manifest and pinned controllers. The full breaking/sliced-inverse action remains Open.

The reviewer performed no compiler invocation, source edit, cache mutation or workflow activation.
