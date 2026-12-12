# The joint section on the moving lower track

[Source db8468a5a](https://github.com/gexahedron/unit-vector-flows-lean/commit/db8468a5ac805d13cfbd9b7bf87fcf4a6d94359b) in [PR #347](https://github.com/gexahedron/unit-vector-flows-lean/pull/347) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#continuation-analysis--parameter-sections) `continuation-analysis--parameter-sections`.

## Which section is needed

The [moving comparison](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1826-L1837) separates two geometric transitions as the neck grows. In the retained graph application the real neck and both relative Hilbert coordinates vary. The two selected continuation members, their full paths, the end member, the stage, the test window and the weight stay fixed. The admissibility conditions include the stage restriction on the incoming comparison and the two spectral rate bounds at this same δ. Positivity of the selected weight gives the required nonnegativity.

[The theorem](../../../JainFirst/Unconditional/RelativeContinuationFredholm/MovingJointSection.lean) takes an arbitrary native centre of the literal translated datum with this lower track. It applies for both directions. Neither the finite-dimensional trine parameter argument nor a translation of the original strip realizes this family.

## Identity of the witnesses

* When the neck is zero, the returned choice equals [retainedMovingSection_at_regularMember](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean#L204-L229). The existing identity-face proof therefore applies to the actual section at the selected regular member.
* At positive neck the proof opens [the coefficient construction](../../../JainFirst/Unconditional/RelativeContinuationFredholm/MovingAttachment.lean#L312) once. The existential equality retains the reference, section map and both derivative columns of that one packet. The equality is between the full [chosen records](../../../JainFirst/Unconditional/RelativeIdentityRegularity/SelectedIdentityAdoption.lean#L157), so subsequent arguments can use the same fields.
* In both cases the [nine original clauses](../../../JainFirst/Unconditional/RelativeContinuationFredholm/MovingAttachment.lean#L143-L192) give joint smoothness on the weighted state region times the full parameter space, vanishing at the centre, the state and joint derivatives, the formulas for their two columns, equality with the framed residual on the smooth core, recognition of its zeros and the almost-everywhere weak equation on the completed region.

The boundary theorem follows the varying lower track while leaving both complete end paths and the upper boundary fixed. It compares the tangent spaces in the very frame used to measure the residual. The parameter theorem restricts the joint derivative along q ↦ (0,q). Its pointwise formula differentiates the full framed residual, including the motion of the readout, at weight exp(δ|s|).

## Scope

This proves the local smooth-section assertion. The identification of completed zeros with finite-energy solutions, relative boundary charts and continuous overlap maps remains a separate action. The theorem makes no continuity assertion about the choice of a packet as the centre changes.

## Verification

Native run `1797071531541325000` checked 2 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/RelativeContinuationFredholm/MovingJointSectionAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 69 declarations, including 61 private ones, and checks 3 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48963685725, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48963685725/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/moving-joint-section-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
