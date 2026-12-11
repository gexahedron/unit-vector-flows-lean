# Independent referee: pruning the unused full inverse intermediate

Provenance: `/root/inverse_scope_referee`, 2026-12-10. Immutable reviewed baseline `1d8a17ec916043f8c7684540c8d99a6339b47725`. I independently read the original contracts, their downstream prerequisites, the cited native sources and the author's report. My graph check was written from those original records; it does not invoke or import an author migration. No models or subagents were consulted, no Lean compilation, cache copy, job, canonical edit, commit, push or merge was performed. The only writes are this referee directory.

## Verdict

**ESTABLISHED as a one-node structural reduction.** Remove `uniform-right-inverse` as a separate stronger requirement, archive its original record, pass all its actual prerequisites to the surviving inverse construction, and remove the instruction to assume its seed inverses. Keep `face-pregluing--disc-slice-inverse` fully Open with its actual original norms, physical normalizations, representatives, operator and transports.

This completes **zero geometric inverse constructions**. It does not repair the fixed-node measured-norm obstruction. It does not justify replacing the surviving uniform inverse/uniqueness contracts by a diverging inverse bound.

| Item | Verdict | Reason |
|---|---|---|
| All-node inverse bound required by a surviving consumer | Not found | The correction and coverage route fixes a node assignment before its constants and scale range. |
| Moving extracted nodes can be put at a chosen fixed physical node | ESTABLISHED in existing source | The exact supplied-reading closeness theorems use `longitudinalShift (reading.node n - node)` for arbitrary fixed `node`, retaining the same scales and marked fibre representative. |
| Every nearby native strip can be put in the retained normalization kernel | GAP already explicitly retained | `disc-slice-normalization` still has to construct this physical normalization; no small completed state or translation-isometry premise is assumed. |
| Normalized inverse on the same inherited source norm supplies a full inverse | ESTABLISHED elementary implication | Compose with the subspace inclusion, which has norm at most one. |
| Uniform normalized inverse on the exact obstructed measured row | FALSE under the recorded existing-face hypotheses | The inclusion implication would contradict the fixed-node scale-uniform inverse obstruction. |
| Nonuniform Newton smallness suffices for unchanged coverage | FALSE as an abstract implication | Smallness of the correction does not give the fixed-ball/value uniqueness required by the actual coverage contract. |

## 1. The actual dependency and quantifier audit

The only direct consumers of the retired action are `face-pregluing--disc-slice-inverse` and `face-pregluing--disc-corrections`. The first currently says to use its seed inverses. The second's coherent correction is already constructed through the normalized inverse, smooth-recovery, original-equation and finite-energy children.

The full inverse's own evidence retains an inverse bound uniform in scale **and node**. The surviving exact statements instead say:

- `disc-scale-continuous-frames`: fix a face, node and positive base scale before the local identifications.
- `disc-centre-residual`: fix a finite node assignment before the small correction scale; the residual bound can depend on that assignment.
- `disc-coherent-corrections`: for each fixed assignment choose common positive `rho`, `M` and `epsilon_C`, then cover every face and sufficiently small scale.
- `disc-slice-inverse`: retain that same family, normalizations and kernels for corrections and coverage. Its original assumptions already fix nodes before the correction scale, while expressly reserving the stronger parent contract separately.

Thus the required order is

    for every fixed finite assignment of nodes,
      choose common constants and a small-scale threshold,
        for every face and every scale in that range.

It is not one inverse constant chosen before every unbounded assignment. `DiscRightInverse/Canonical.lean:423`, `exists_fixed_charts_common_bound`, has precisely the permitted order: the disc charts are chosen before the nodes, and the bound is chosen after an assignment. `DiscRightInverse/Selection.lean:61`, `selectedWeightOrder_nodalInverses`, retains this order on the original common selection for all three scopes.

The existential selected-order theorem is not a license to choose a second packet downstream. Keep the already supplied nodal actions at the existing F/aL/delta and base charts, using their component constructors; do not identify two independently selected existential outputs. Pruning the full inverse adds no selector.

I also traced the full downstream chain: native recovery, class/nonstationarity, continuity, physical jets, scale injectivity, local fullness, native collar, physical normalization, global preglue closeness, completed coordinates, sliced zeros, value uniqueness, coverage and collar-tail convergence. None adds a separate requirement that the inverse bound be uniform before all node assignments. The common finite-face constants are retained throughout.

## 2. Fixing nodes does not require transporting a weighted inverse

This is more than an informal appeal to translation symmetry. Existing source already proves the exact physical readback:

- `DiscCollarPreglueCloseness/PaperApplication.lean:56`, `ordinaryWholeSquareClose_of_suppliedReading`, applies at every ordinary stage, including the empty stage.
- The same file at line 105, `trineWholeSquareClose_of_suppliedReading`, covers the original local-S family in its retained height range.

Both take an arbitrary **fixed** real `node` and conclude whole-square closeness between

    ((w n).val.longitudinalShift (reading.node n - node)).map

and the published preglue at exactly that `node` and `reading.scale n`. The given full native strip, full chord, side, `fibreDisc` representative and reading scale are retained. The underlying proof in `OriginalConvergence.lean:102–200` proves the physical translation/rescaling identities before applying whole-square closeness; it does not transport an inverse or a completed-state norm.

Consequently the fixed node may be chosen before the source estimates. Weighted translation need not be an isometry. The completed coordinate state is recovered **after** physical reanchoring, in the same fixed-node W, by the already separate coordinate theorem. This use neither prescribes a node varying with epsilon inside supposedly fixed constants nor silently compares norms at two nodes.

The additional position/scale feature normalization whose pullback is `K_epsilon` is not supplied by that closeness theorem. It remains the existing Open `collar-coverage--disc-slice-normalization`: its statement explicitly asks for translations and scales retaining the same stationary component and marked representative while making that same physical normalization vanish. `disc-slice-closeness` then recovers the zero in that same K. This construction may be difficult or fail for a proposed normalization; no proof of it is asserted by pruning the parent. There is no newly added translation/norm argument being hidden in it.

## 3. What the normalized inverse must still prove

Let the actual derivative be `D : X -> Y`, let K be its stated closed normalization subspace carrying the inherited X norm, and suppose `B : Y -> K` inverts the restriction of D. The inclusion `i : K -> X` has norm at most one, so

    D (i (B y)) = y,
    ||i o B|| <= ||B||.

Therefore a normalized inverse already supplies the full right inverse at the **same fixed assignment**. It does not supply the discarded quantifier exchange to one bound before all nodes.

The surviving action must still construct the physical normalizations, their kernel, exact restricted operator, actual uniform small-scale inverse bound and local continuity. `Gluing/SliceCoverage.lean:56`, `sliceRightInverse_spec`, assumes a full right inverse and precise kernel/normalization identities. It cannot be used with those assumptions silently omitted. `eq_of_ker_of_finrank_two` likewise assumes the actual kernel dimension; the corrected-strip Maslov/index theorem does not prove that dimension for an off-shell preglue derivative.

The nodal component theorems do not discharge the actual geometric splice and representative transports. The fixed disc chart can differ from the published fibre representative, and its completed source, stationary chart and frame must be connected to the literal operator used in W. These costs remain necessary within the already Open normalized inverse construction; the pruning claims no completed transport or commutator estimate.

## 4. The actual measured-row obstruction survives

`DiscNonlinear/RetainedJointOriginalDiscW.lean:78–95` defines `ordinaryMeasured` and `trineMeasured` from the retained native rows by the actual conformal density transport. `RetainedNativeDiscMeasuredOperator.lean:65–94` identifies their derivative and residual with the original physical operator and equation. The current nonlinear estimate records explicitly use these measured source/target norms, rather than a silently substituted completion.

`DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean:48`, `ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face`, assumes the retained W, an actual ordinary face, StageWeight, W.PhysicalDomains and a nonempty dart set. At the single fixed node zero and epsilon `exp(-3R)`, it excludes every proposed scale-uniform inverse bound for sufficiently large R. `RetainedJointOriginalDiscWExistenceWithDomains.lean:41` constructs W and those physical domains on the original packet.

By the inclusion argument, a scale-uniform normalized inverse into a subspace with the inherited norm of that **same** measured row is also excluded under those hypotheses. Fixing the node is not a repair. No quantitative growth rate or failure of surjectivity is inferred from this theorem; it only excludes every fixed inverse-norm bound.

This limitation must remain visible. A new physically consistent completion, if pursued, would require actual readouts and all inverse/nonlinear/coverage estimates in that same completion. Pruning must not be used to switch norms, drop a target equation mode, replace the selected representative or declare the current normalized inverse proved.

## 5. Why controlled nonuniform Newton is insufficient for this route

The existing Newton theorem in `StageGluing/Nonlinear/ConsumerFit.lean:39–46` requires, on its chosen ball,

    4 M_epsilon K r_epsilon <= 1,
    M_epsilon ||F_epsilon(0)|| <= r_epsilon/2.

For the accepted fixed-node residual bound `b_epsilon = O(sqrt(epsilon))`, the forward smallness condition is `M_epsilon^2 b_epsilon -> 0`, not merely `M_epsilon b_epsilon -> 0`. Inverse growth `epsilon^(-alpha)` is therefore compatible with this argument when `alpha < 1/4`, with the logarithmic endpoint and constants handled explicitly. This proves neither a useful actual inverse estimate nor uniform uniqueness.

Here is an independent exact counterexample to the abstract coverage inference. For `0 < t < 1/2`, put

    epsilon = t^8,
    f_t(x) = t*x - x^2 - t^4.

Then `||f_t'(0)^(-1)|| = 1/t`, `|f_t(0)| = t^4 = sqrt(epsilon)`, and `M_t^2 |f_t(0)| = t^2 -> 0`. The nonlinear remainder is `-x^2`, so its difference has the uniform quadratic bound with K=1. Nevertheless the two distinct roots are

    x_± = (t/2) * (1 ± sqrt(1 - 4t^2)).

Both lie strictly between zero and t, so both eventually lie in every fixed positive norm ball and below every fixed positive value tolerance. The small Newton ball distinguishes one branch, but the stated estimates cannot distinguish it among all small-valued zeros. This is an abstract scalar counterexample, not a purported native Floer solution.

The actual value absorption theorem, `Polygon/Close/SliceValueClose.lean:51,72,91`, requires `2 A kappa nu <= 1`. The current `disc-slice-closeness` only gives value size tending to zero, with no rate relative to a diverging inverse bound. Hence quantitative normalized closeness or a separate coercivity/uniqueness theorem would still be needed for such a replacement. No such added work is credited as eliminated here.

## 6. Exact integration recommendation and independent ledger

Archive `uniform-right-inverse`; promote nothing. Expand its five existing inputs at its two consumers before optional transitive-arrow deduplication:

- `face-pregluing`;
- `mixed-regularity`;
- `uniform-right-inverse--disc-nodal-inverse`;
- `uniform-right-inverse--base-disc-nodal-inverse`;
- `uniform-right-inverse--trine-disc-nodal-inverse`.

At `disc-slice-inverse`, replace this old proof-plan text:

> Use W, its local trivializations and seed inverses supplied by uniform-right-inverse for these exact derivatives and norms. Nodes are fixed before the correction scale; this does not discharge or weaken the held action's separate node-uniform contract.

with:

> Use exactly W and its retained local trivializations. Fix the physical node assignment before choosing the common small-scale inverse bound and threshold. Do not assume a seed inverse of the actual preglue operator. Retain the supplied nodal component data; all representative, completed-source, frame and geometric splice estimates needed to construct the stated same-norm normalized inverse remain required here.

Keep the remainder of its existing assumptions, including the requirement to prove actual kernel/transversality facts. Make the fixed-assignment quantifier explicit in the statement if helpful; this is the existing assumption order, not a new selected witness. Continue to require the exact same normalization and K for corrections and coverage. Remove the stale assertion in `disc-corrections` that a separate full-face inverse is an independent required input; its actual coherent-correction children already use the normalized inverse.

My independent `audit.py` reads the immutable baseline, performs only this simulated retirement and dependency expansion, and checks every prior surviving ancestor. With transitive-arrow deduplication at the two affected consumers, it obtains:

- **770 nodes: 615 Formalized, 145 Open, 10 Conditional**;
- **2111 arrows**, compared with the baseline's 2122;
- no new action or surviving status change;
- no cycle or missing input;
- exactly the full target prerequisite closure;
- every prior surviving prerequisite retained transitively.

The reduced direct input list for the normalized inverse is the scale-continuous frames plus the base and trine nodal inverse actions; the proper nodal inverse, mixed regularity and pregluing remain ancestors. The corrected-native-strip aggregate's direct list reduces to coherent finite energy; all its older surviving inputs remain ancestors. These exact arrows are only one valid deduplicated representation, not a requirement to remove otherwise useful direct arrows.

The original record, all prior source/evidence references and every pruned formalization must remain outside the active graph. `verification.json` binds the source files inspected by this review. This verdict verifies a redundant requirement and unchanged remaining duties; it grants no new inverse proof, source compilation or artifact acceptance.
