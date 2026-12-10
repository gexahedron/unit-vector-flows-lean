# Independent review of the declaration-local geometry binder repair

**Result: PASS for faithfulness and exact scope of the source repair. The repair is UNCOMPILED; successful elaboration and fresh audit acceptance remain pending.**

The reviewed candidate is [NativeSelectedContinuationReadoutGeometry.lean at bb4badaa0af392caba501554c7666dd102fa43ca](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb4badaa0af392caba501554c7666dd102fa43ca/docs/research/continuation-readout-retention-6e96/geometry-second-binder-repair-candidate/JainFirst/Pairwise/NativeSelectedContinuationReadoutGeometry.lean). Its SHA256 is `aeeceae8e0bd42e63b7249031eeaf59272a74d75dcf66182f9b793a8a36ab88a`, Git blob `763cad1b209b797ec0fe2f92e00c432a120f4ede`, size 12,947 bytes, and LF physical-line count 249.

The comparison is the exact owner at proof commit `3baa0e023db62adb0ccb8957685b0650f0637db8`, SHA256 `29d3bbb60fee514a818237d243af0f9b30aed1ec394e5c1c78b6983318f45a2f`. Other research additions at bb4badaa are outside this review.

## Exact source change

The ambient section declaration now retains only the embedding. Each of the two feature lemmas explicitly binds its own original `{C : Chart}` before the geometry certificate. The constructor `ChartReadoutGeometry.atNativeSolution` and the five retained-state theorems each explicitly bind `{C : Chart} {x : StripW1p δ C.planes 4}` before their geometry/state arguments.

I independently reversed the one section-telescope replacement and all eight declaration-local binder insertions. This reproduced every byte of the original 29d3 source. Consequently both structure declarations and their fields, all eight definition/proof bodies, all existing explicit index arguments, imports, options and resource budgets are unchanged.

The six state-bearing declarations remain:

- `ChartReadoutGeometry.atNativeSolution`
- `RetainedReadoutAt.strictMargin`
- `RetainedReadoutAt.coordinate_smooth`
- `RetainedReadoutAt.exists_compact_domain`
- `RetainedReadoutAt.readout_of_state`
- `RetainedReadoutAt.readout_firstJet_bound`

The two feature declarations are `ChartReadoutGeometry.feature_smooth` and `ChartReadoutGeometry.feature_firstJet_bound`.

## Binding to the actual diagnostic

The original failed attempt is [48575199008, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48575199008/attempts/1), job `149253694315`, with producer `3e57c6392775c4159b7a188604675b3d7e6f25b6`, proof source `3baa0e023db62adb0ccb8957685b0650f0637db8`, and workflow SHA256 `beeb1b98f55b554b303d146368fc741f90726ecf346f559bd09ec4a2d945145b`.

I independently fetched the complete original job log: 159,631 bytes, SHA256 `e1286f6fdabd3e3e9d2d8bfb5861620bb1906912bd4182d6b4f87e76974abe53`. Removing only the job timestamps from the original incremental payload reproduces the original indexed incremental log exactly: 6,103 bytes, SHA256 `e8ce5d879e9926202c24937beabc18d407914b03c41f849c6d81781907585a3a`.

The original diagnostic reports unknown C at the two typed coefficient projections, with unsolved feature smoothness and feature first-jet goals. Both printed contexts contain `g : ChartReadoutGeometry incl sorry` and omit C, the family, weight, branes and endpoints. There is no preceding diagnostic establishing another cause. Six further deterministic whnf timeouts occur at the original fully indexed RetainedReadoutAt applications with the unchanged 4,800,000-heartbeat limit. The attempt failed incrementally; it produced no fresh audit acceptance.

The declaration-local chart binders directly make C available to those two proofs. The local dependent state binders establish the intended type of x before each indexed state-certificate application. This is a faithful elaboration repair hypothesis. The exact reason the earlier section-variable telescope was lost, and whether the change resolves every whnf timeout, are not established by source inspection.

## Mathematical contract preservation

C remains the same retained native chart with the original coefficient background, tube, planes, family and weight. The state x still belongs to the same `StripW1p δ C.planes 4`. The patch does not select a new chart, parameter, state, radius, frame or inverse.

The unchanged constructor still requires the actual represented native solution v, the equality `C.tube.map x = v.map`, the original core-membership proof, and the end jets of that same v at δ. Its physical derivative bound is therefore attached to the represented map at x. It is not replaced by a bound at C.centre.

The unchanged compact-domain argument uses the original state’s strict norm margin inside C.tube.radius. The same-state readout equality and derivative bound retain the original closed-strip domain. No bounded coordinate derivative, frame-transition bound, inverse bound, or desired conclusion is introduced as a premise.

The source headers change syntactically by making the original intended implicit indices local. This review asserts preservation of the intended same-C/x contract, not a comparison between two successfully elaborated theorem types: the original attempt failed, and the new one has not yet been compiled.

## Required next evidence

The normal exact-source contribution build must still compile all eleven fresh roots, execute the unchanged exhaustive actual-origin audit, and expose the full public types and required definition bodies. Those actual contracts must confirm the original C/x and physical-map inputs. Runtime success is not inferred from this source PASS or from the reused dependency checkpoint. The larger sliced-inverse action remains Open.

No Lean/Lake process, cache mutation, proof edit, controller change or workflow activation was performed by this reviewer.
