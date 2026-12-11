# Independent f79 NativeContinuousCoefficientNodeExcision repair review

**PASS for the exact source delta; compiler acceptance remains pending.**

Old source: `be9d07602baeab7f811dd41fcdcae0727cccc47d`.
Candidate: `b9fee7770b900a85e5241bb38144a66790099759`.
Machine comparison and exact replacements: `aeedc511f9ef236622b7b719c92b479426bed1cb`.

Read the complete owner diagnostic block in `522f34c30317c16696cf111942c60e6af6f6d52e`, bound to f79afbcc305c8995080001ab5367a6dd44412d5c, run48751640647/job149868595054. Its only primary sites are the composed signed-scale mismatch at250 and affine-source rewrite failure at346; later two axiom-guard failures cascade from those.

The candidate is exactly two proof replacements:
- Add Function.comp_apply to the existing neg_zero simplification. This evaluates the original P.scale i composed with σ inside hScale.neg and retains the same signed scale and limit.
- Before the unchanged planeRescale/Complex.real_smul rewrite, expose both applications as the literal stripMap of the same continuous square. This is the defining readback of signedStripPhysicalMap, not a new map or coordinate assertion.

The second block matches the existing readback pattern in NativeInteriorGraphLeafExcision `c962366dc25fc0909e2d0b0d93e11751320b14a8` at161–164. I independently read the actual wrapper definition SignedStripPhysicalMiddle `a81887e6499b7b37b9b1e0f01a3eefe34daa5795` and the exposed affine definition StableExtraction3PlaneRescaling `f765bd8a5569b713b3801be9d154c11fc37ac001`. Both defining modules are already directly import-all; no import addition is needed.

Mechanical reversal of those two regions recovers the complete old source. All three full public theorem statements, names, imports, options, and axiom-print/guard lines are byte-identical. The original node/payload, coefficient class, arbitrary continuous square, original selector, full cut geometry, full endpoints, and cap/exterior bounds are unchanged. No PDE, maximality, graph-leaf, image-smallness, or additional convergence premise was added.

No heartbeat increase, local Lean run, branch mutation, or new compiled acceptance is claimed.
