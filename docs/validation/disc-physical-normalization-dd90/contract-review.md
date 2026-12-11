# Original-contract audit: physical disc normalization

## Scope and source

Reviewer: independent `contract_audit` agent in campaign `dd90`.

Baseline: `795f192cdcfa3f100692009a84bef56660ba3236` on `main`, read through the GitHub connector on 11 December 2026. Claim: issue #325. This is an original-contract and implementation-plan review; it is **not** Lean acceptance or a claim that the action has been proved.

The current `blueprint/atomic/catalogue.json` and `blueprint/milestones.json` agree on the following complete action record. `blueprint/frozen.json` contains its identifier, title, group and dependency but no separate mathematical statement.

```json
{
  "legacyId": "face-pregluing",
  "group": "Nonlinear gluing",
  "paper": "foundations",
  "paperLabel": "Analytic foundations",
  "files": [
    "JainFirst/Unconditional/Gluing/SliceCoverage.lean",
    "JainFirst/Native/GluingNodalMatchingNorm.lean",
    "JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperApplication.lean"
  ],
  "id": "face-pregluing--disc-physical-normalization",
  "title": "Choose physical disc position and scale normalizations",
  "status": "open",
  "needs": [
    "face-pregluing--disc-scale-continuous-frames"
  ],
  "statement": "For the same originally selected local trine datum S = F.data aL, retained W and complete original face carrier, after fixing a finite assignment of attaching nodes, choose one family of physical position-and-scale normalizations whose exact pullbacks to W tube coordinates are continuous linear maps Lambda_{f,epsilon} into R^2. Their closed kernels K_{f,epsilon} and normalizations are retained for the inverse, corrections and normalization of approaching strips, and vary continuously under the original local identifications at every positive base scale.",
  "assumptions": "Keep the same W, original source and target norms, weight, datum, marked representatives and full ends. The two functionals need not be independent. No inverse or existence of normalized approaching-strip gauges is assumed; the latter remains collar-coverage--disc-slice-normalization.",
  "evidence": "Open geometric normalization construction, split from the previous disc-slice-inverse record. Generic slice and block-inverse tools do not choose its actual physical normalization. The previous complete record must be archived with its source provenance. No status promotion or completed normalization is claimed.",
  "label": "Normalize disc faces"
}
```

## Meaning of the contract

The producer must fix one geometric normalization family for the original local datum and complete original face carrier. It must export a physical map-level normalization, its exact continuous-linear pullback through each original tube, the literal closed kernel in the original completed source with its inherited norm, and continuity through the already retained local source identifications. It must preserve the original nodes, marked disc, source and target structures, positive weight and full chord paths. A fresh representative or convenient replacement chart would not meet this contract.

Neither the actual Cauchy--Riemann derivative inverse nor a gauge-normalization theorem for all approaching strips is an input or a conclusion here. Those belong to `face-pregluing--disc-slice-inverse` and `collar-coverage--disc-slice-normalization`. In particular, proving an inverse to the finite-dimensional normalization map is permitted as an auxiliary fact and does not discharge either of those downstream actions.

The two functionals are explicitly allowed to be dependent. This permission removes a mandatory rank-two conclusion; it does not permit the zero map or two arbitrary coordinate readers to be relabelled as physical position and scale without a geometric relation to the original disc.

## Closed kernels versus continuous kernel families

The action's sentence explicitly has both “kernels” and “normalizations” as the subject of “vary continuously.” A continuous linear map has a closed kernel, but operator-norm continuity of the maps alone does not imply continuous variation of their kernels. For example, on a one-dimensional source, multiplication by a real parameter tends to the zero operator at zero while its kernel jumps from zero to the entire source.

The current manuscript, at the paragraph labelled `par:disc-gluing-hypotheses`, is more specific: it requests closed linear kernels and continuity of the **pullbacks** in the retained local identifications. Its later block-inverse argument proves the needed slice-inverse continuity conditional on the actual analytic inverses. Thus there is a wording mismatch between the stronger literal registry sentence and the manuscript's stated input. This review does not silently weaken the registry sentence.

A strong sufficient implementation for the literal registry is a locally operator-continuous family of projections onto the transported kernels, or local continuous linear identifications between the same kernels. For a rank-two phase family, locally continuous right inverses of the phase maps give the projections `id - R_epsilon * Lambda_epsilon`. For constant lower rank, use its actual fixed-rank image. The analytic PDE inverse must not be used to establish this producer, since it is a downstream obligation.

## Existing source that can be reused

1. `JainFirst/Unconditional/DiscScaleFrames/Main.lean` defines `trineFrames` for every original full local chord, both boundary sides, every `RetainedOriginalTrineFaceFibre`, every fixed node and every positive base scale. `trineFrames_source_eq` identifies its source map with the retained `W.trineSourceMap`.

2. `DiscScaleFrameFamily.physicalValue_continuous` in `DiscScaleFrames/LocalChart.lean` gives operator-norm continuity of the **actual** physical value reader composed with the same source identification. `DiscScaleFrames/PhysicalValues.lean` proves the exact pointwise readback `sourceTransport_physicalValue` on the closed strip and the operator-norm estimate leading to that continuity.

3. `SpatialStripTube.stripMap_eq_tube` in `Floer/V4/PairExistence/SpatialStripTube.lean` identifies the literal physical map of any state in the original region with its tube applied to the original value reader. The same structure supplies injectivity of each tube fibre on the entire original radius. These facts can establish exact pullback identities for physical inverse-tube observations.

4. `DiscSliceCoordinates/InverseGeometry.lean` proves local existence and continuity of physical inverse coordinates using the actual tube's inverse inequalities. It supplies useful map-level domains, but its quantitative inverse hypotheses must be instantiated from the same original family, rather than newly assumed.

5. `Pairwise/NativeTrinePhysicalPhaseSlicesPhysical.lean` and its `Graph`, `Ambient`, and `Independence` companions provide a model of honest physical phases: an actual graph chart, an open domain of physical maps, exact inverse-chart integration, and exact pullback to a continuous linear source functional. The ordinary broken-strip producer also proves independence for its particular construction. Those are patterns and auxiliary tools; they are not a disc position-and-scale producer.

## Assessment of averaged physical observations

A mathematically sound construction can use two smooth, compactly supported tests against the true position and dilation directions of the retained disc in its original physical frame. Let `V_epsilon` denote the original value reader and let `A_epsilon` be the paired integral functional on physical value fields obtained from those tests. Then `Lambda_epsilon = A_epsilon * V_epsilon` is a continuous linear map in the original source norm. Its physical version applies the same tests to the original tube's pointwise inverse of the actual map; fibre injectivity gives exact pullback for every state in the original region.

For positive-scale continuity, it is sufficient to prove operator-norm continuity of the paired tests on physical value fields (for example by an L1 bound on their difference), then compose with `physicalValue_continuous`. Compact support and a jointly continuous density on a common compact window near a fixed positive scale make such an estimate available without any change of the source norm. A scale-dependent test window must carry the actual Jacobian and physical side convention.

The construction still needs a genuine geometric binding to the original disc's translation and dilation directions. A plausible route uses an interior point of the nonconstant holomorphic disc: translation and radial dilation are independent at a non-real half-plane point where the disc derivative is nonzero. Compactly supported tests near such a point can distinguish the two directions. An exact finite-dimensional response matrix can then normalize the tests. This is a plan, not an already proved Lean lemma; all original mark, side, scale and frame adapters must be checked.

Once the paired source functionals have constant rank, compactly supported smooth source sections in the original source completion can provide finite-dimensional right inverses and hence local continuous kernel projections. This does not require the Cauchy--Riemann derivative to be surjective. A generic chosen right inverse without continuity is insufficient.

Two fixed physical observations may be useful, but a design must explain why they normalize actual position and scale. Poorly placed fixed observations can be blind to dilation or lose sensitivity as the bubble shrinks, potentially making the downstream inverse-growth requirement impossible. The present action does not itself prove a good inverse bound, but its chosen normalization must be retained downstream.

## Specific invalid shortcuts to reject

- Arbitrary or zero functionals renamed as position and scale, even if they have exact coordinate pullback and closed kernels.
- A generic structure taking the physical tests, exact readback, dual continuity, or original-family adapters as additional hypotheses and then announcing construction of those same data.
- Operator-norm continuity of moving point evaluations inferred solely from continuity into `C_0`. Point evaluation at a moving location is not operator-norm continuous on the full supremum-norm function space. A Sobolev/Morrey estimate on the actual completed source, or averaged test estimates, is needed.
- Continuity of kernels inferred only from continuity of their defining maps, without constant-rank or direct kernel transport evidence.
- Choosing an analytic PDE inverse first and using its image as the normalization kernel. That reverses the action dependency and hides the main open inverse obligation.
- Replacing the original measured source or target, treating weighted translations as isometries, or proving a bound only in a convenient alternate norm.

## Acceptance status

Original contract: recovered and checked against both current mathematical registries and the manuscript.

Implementation plan: averaged original physical tests are viable in principle, subject to the geometric binding, exact full-region pullback, positive-scale dual continuity and kernel-family points above.

Lean implementation and compiler evidence: not yet reviewed by this report. The action must remain Open until the completed implementation and its exact original-contract coverage are independently checked.
