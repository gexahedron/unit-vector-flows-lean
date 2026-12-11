# Proper-ray exact acceptance recovery — UNDER REVIEW

**The exact original generic action has existing independent mathematical and mechanical acceptance. A promotion of `generic-topology--proper-ray` from Open to Formalized is justified without a new build, subject to the parent integrating the recovered evidence.** Baseline5540b7a7c accounting: 52→51 Open,608→609 Formalized,660 nodes unchanged. No new adapter, prerequisite or broader theorem is introduced. I performed no compilation, source/canonical edit, Git mutation, cache restore or publication.

## Exact theorem and original contract

`JainFirst/Topology/ProperRay.lean:221–223` proves

```lean
exists_exactProperRay (hloc : LocallyReal Y)
  (c : HalfRay → Y) (hc : Continuous c) (he : EscapesCompacts c) :
  Nonempty (ExactProperRay c)
```

The only ambient assumptions are `[TopologicalSpace Y] [T2Space Y]`. `HalfRay` is the actual subtype `Ici0`, `ProperRayLastHits.lean:20`. `EscapesCompacts`, lines34–35, means eventual avoidance of each literal compact subset. `LocallyReal`, `ProperRayArcBarrier.lean:22–24`, means a neighborhood open-embedded in the real line. These match the original Hausdorff/locally-real/escape hypotheses.

`ExactProperRay`, `ProperRay.lean:199–217`, supplies **one common** gamma,times,theta with all of:

* continuous, injective, proper gamma and its positive-source open embedding;
* `times(n)+1≤times(n+1)`;
* for every integer n, `gamma '' rayAbove n = oldTail c (times n)` — both sides are **strict** tails;
* `gamma(r)=c(theta(r))` and `theta(n)=times(n)`;
* for n<r<n+1, theta(r) lies in the short **additive** old window `[times(n),times(n)+1]`, not the interval ending at the next last hit;
* bounded old-time values on every bounded new prefix, theta→infinity, and for **every** sequence r_j, r_j→infinity iff theta(r_j)→infinity.

The exact definitions are `ProperRayFinitePrefixes.lean:24–28` (`oldWindow`,`oldTail`) and `ProperRay.lean:19–26` (`rayAbove`,`aboveRayInclusion`). The actual fresh public-type transcript includes the theorem, constructor and each field with full binder types. No continuity, monotonicity or smoothness of theta, eventual injection of old c, early collar, or extra target properness is assumed.

The proof uses original last hits, short-window arcs, disjoint/slab pasting, compact escape to closedness/properness, then the open/closed connected-tail argument at `ProperRay.lean:64–116`. The pointwise reader is selected at119–144 and receives its bounded-prefix/cofinal-sequence laws at146–195. Final assembly248–268 retains the same witnesses.

Current baseline and the previously reviewed original node agree exactly in `id,title,statement,assumptions,needs`. The sole dependency `generic-topology--compact-path-arcs` remains Proved. Current consumers remain `collar-coverage--disc-coverage` and `cylindrical-comparison--identify-end-complexes`.

## Located provenance

270 is the **claim issue**, not a PR. The implementation is [merged PR271](https://github.com/gexahedron/unit-vector-flows-lean/pull/271), proof head `e77e6c1140ae6b4f03dbceb2a999f2207f4b9e21`, merge `4a68d2bbb058137d194c295cb57c5d95852e0bf2`.

The exact original [run48569965869](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48569965869), attempt1, successful [job149234981314](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48569965869/job/149234981314), checked integration `503cd0a47803c93b17b390c7d4aacf451bc1255d`. Its internal strict run is1796913607771806822. I independently re-read current live PR/run/artifact metadata with authenticated gh; outputs are preserved here. The GitHub connector cannot access the private repository; the CLI succeeded outside its network-blocked workspace sandbox.

Artifact16416837072, `lean-checkpoint-1`, is428800003 bytes, advertised SHA256 `3bba391dd9b4025e6a9e28b8f672a95f4ea05f3e70adc8d9a64d7909e5fb3931`; current metadata says not expired, expiration24December2026. **No download or rescan of this428.8MB archive was needed.**

The earlier independent mechanical verifier had already streamed and authenticated the complete13280-file checkpoint and retained exact selected records. Its accepted report is recoverable from local private candidate commit `962df41c22a19d3abbf46072e669b747a4f31169` at:

```
blueprint/evidence/proper-ray-270/independent-original-contract-review.{md,json}
docs/validation/proper-ray-270/accepted-run-48569965869/mechanical-acceptance.{md,json}
blueprint/evidence/proper-ray-270/final-node-source-projection.{md,json}
blueprint/evidence/proper-ray-270/final-candidate-review.json
```

These are also extracted under this report's `selected-snapshot/`. The original-contract report's initial checkpoint-pending language is completed by the separately accepted mechanical report and final candidate referee; it is not an outstanding failure. The original strict receipts correctly continue to say acceptance:none/pending-review, preserving runtime provenance separately from the later independent acceptance.

## Verification performed in this audit

1. Independently hashed **all11 source modules** in the complete project closure and **six pinned controls** against the accepted original binding. All17 match physical baseline5540b7a7c files exactly. This includes all six implementations, Audit, the compact-path theorem closure, NativeCurveLocalFullness, exact contribution manifest, compiler lock, Lake config/manifest, and unchanged ci/gate drivers. `base-parity.json` records every expected/observed hash.
2. Compared the current original contract fields with the archived before-action; all five exact. Read the actual theorem/record definitions and the actual fresh theorem/field types, including strict tails and arbitrary-sequence theta law.
3. Read the portable selected-record verifier before running it. Replayed it once against the identical baseline source/control snapshot and89 recovered scoped evidence paths. It passed: **54 unchanged originals,42 physical owned native facets,seven fresh roots,67 full public types,18 expanded bodies,117 actual-origin declarations,six origins**. The seven roots used warningAsError,true,j1,M10000 and original source/import/output/log hashes. Only propext,Classical.choice,Quot.sound occur recursively; all14 programmatic guards have exactly those three axioms. Output is `selected-replay.stdout`; `LeanExecuted:false`.
4. Confirmed current live PR271 merged status, exact proof head, successful named run/job, and matching artifact ID/digest/size/expiry. No workflow was dispatched.

The seven fresh roots are the manifest's six named implementation owners plus `JainFirst.Topology.ProperRayAudit`; full manifest remains unchanged. Original package/SDK binary qualification retains its explicit original runtime-receipt boundary. This audit does not claim locally rehashing absent external binary paths or independently rerunning Lean.

## Bounded integration instruction

Do **not** cherry-pick the old candidate's whole blueprint: it was prepared at an older678-node graph. Do not retry its prior rejected publication. That candidate has a private publication rejection record and no downstream publication authority is supplied by this report.

The parent can recover only its scoped proper-ray evidence bytes, archive the current exact Open record, and promote this **single** node with the seven source paths/audit and accepted provenance above. Keep its title, statement, assumptions, compact-path-arcs prerequisite, all dependency arrows and frozen positions unchanged; rebuild the actual blueprint by its normal status-update path. Preserve the two consumers and their own Open analytic/geometric duties. No node is pruned and no new native collar/coverage theorem is claimed.

Every-tail and physical-reader requirements continue verbatim downstream. For any original physical readout P, `P(gamma(r))=P(c(theta(r)))` follows by rewriting the literal same-point `reader_value`; no strip, full chord, energy,class or coefficient is reselected. The arbitrary-sequence iff transfers only divergence/cofinality; it supplies no physical decay rate or smooth dependence on the new ray parameter. Exact old/new strict-tail image equality, rather than eventual injectivity of c, is what supports every-tail reverse coverage. Native Hausdorff/local-real/escape and actual collars/coverage remain their original producers.

## Deliverables

* `acceptance-review.json`: machine-readable result, source/control parity, exact provenance, original consumers and−1 ledger.
* `base-parity.json`: all17 hashes and full current/archived node records.
* `selected-replay.stdout`/`.stderr`: successful zero-Lean replay.
* `live-pr271.json`,`live-run48569965869.json`,`live-artifact16416837072.json`: current read-only provider metadata.
* `selected-snapshot/`: scoped unchanged previous evidence and identical17 source/control bindings; no Lake cache.

**Cheapest verified baseline: the already accepted original packet. No new build, Linux restore or worker slot is needed.**
