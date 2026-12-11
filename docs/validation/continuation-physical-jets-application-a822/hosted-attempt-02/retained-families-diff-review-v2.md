# Independent retained-family diagnostic repair review

**Verdict: accepted as source-contract-preserving repairs.** Reviewer: `/root/paper_contract`; reviewed author: `/root`.

The paired JSON binds the actual second hosted packet and log, the complete checked proof commit beginning `a1113b5`, the source before and after the repair, and all inspected reference files. The reviewed source is `JainFirst/Unconditional/ContinuationJets/RetainedFamilies.lean`.

Before SHA256: `a490924b658bc556929ad1d1722e48c272d98c8a4d0fe063cab210cb82ef58e0`.

After SHA256: `6842ac55d1690acf34f02d85cbaf4f914f7becf9f4e5b35f6462c10910464c7a`.

## Generic instances preserve the original metrics

The previous local instance registrations named the compact and moving frame instances specialized to `Dart E` and `RemainingDart edge`. The actual diagnostics require properness for an arbitrary existing finite index type `D`.

The repair instead enables seven existing generic instances from `ContinuationBreakingFrames.Paper`: `paperCompactJetProper`, `paperMovingBaseNormedGroup`, `paperMovingBaseNormedSpace`, `paperMovingFeatureNormedSpace`, `paperMovingFeatureDerivativeNormedSpace`, `paperMovingJetNormedSpace`, and `paperMovingJetProper`.

I inspected their definitions and their existing audit entries. They are generic in the existing `D` and `[Fintype D]`. The moving base instances unfold the original feature product and infer its canonical structures; the remaining normed-space instances use the same product and continuous-linear-map constructions. Properness follows from finite dimensionality of those exact feature and jet spaces. These are also the instances used by the retained-frame declarations in the imported paper module. The correction metric, product norms, derivative norm, and frame data therefore remain the intended original ones. No properness premise, new instance proof, rescaling, or alternative norm was introduced.

## Explicit target and model

The removed `Target` and `IM` local aliases were used in moving section-variable declarations. Their replacements spell out the same target `CobordismFixedBoundaryAmbient (D → UnitSphere)` and the same nested model product with `sphereProductModel D`. This resolves the actual `D†` quotation-hygiene errors while retaining the existing index variable and every dependent parameter. The resulting block matches the established pattern in `ContinuationSmoothRecovery.Moving`.

The remaining repair qualifies the existing isometry theorem as `JainFirst.Floer.V4.sphereProductInclusion_isometry`. I verified its signature in `GraphNativeStripConcentration`: it applies to arbitrary finite `D` and proves isometry of the exact ambient inclusion already used here.

## Contract and verification boundary

All four public heads are unchanged: `CompactPhysicalJets`, `compactPhysicalJets_of_upgrades`, `MovingPhysicalJets`, and `movingPhysicalJets_of_upgrades`. Their supplied retained family, original correction states, maps, full boundary labels and chord paths, both signs, original predecessor dependencies, and all chart-window jet conclusions remain intact. No paper mismatch or manuscript modification is indicated.

This is an independent source and definition review. The revised file still requires hosted compilation and the full emitted audit. No local compiler was run by this reviewer, and blueprint acceptance remains pending.
