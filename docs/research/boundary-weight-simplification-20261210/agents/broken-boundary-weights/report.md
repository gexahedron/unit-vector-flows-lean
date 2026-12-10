# Broken-boundary native weights: source/math audit

Provenance: `/root/build_basis`, immutable baseline `58abe02da7f225570adffc57046f083269e20a33`, branch `codex/boundary-weight-simplification-20261210`. Baseline: 761 actions, 618 Formalized / 134 Open / 9 Conditional. Source-only review: no compiler/build, model/subagent, download, cache copy, provisioning, job, canonical edit or status promotion.

## Verdict and net ledger

**A genuine one-Open cut is justified for the chosen full proof.** Retire `pair-square--boundary-weight-identity` as a separate task and derive its conclusion directly at its two existing consumers. Add zero Open tasks and broaden zero existing contracts. The Open count becomes 133 if this is the only Open cut.

This is **not** a new standalone compiler acceptance inferred from the three Formalized parent statuses. The original wording “at every actual broken-strip boundary” needs a geometric boundary identification. Both consumers already require that exact identification from the unchanged Open `strip-gluing` action. Its assumptions explicitly require:

> Identify the actual finite tagged ends with the boundary carrier of the retained compactification by a class-preserving equivalence, retaining multiplicities.

They also explicitly retain the original native geometries, full endpoints, chosen recovered collars and original labelled class, and use `ClassFibreCollar.ofStrip` on those exact maps and class identities. No arbitrary-building exhaustion is an input. Thus no new geometric obligation is being moved into that action: the needed class statement is already stronger than its character-valued consequence.

The only direct consumers are `pair-square--curved-identity` and `pair-square--local-height-curvature`. Each already directly requires `strip-gluing`. Neither consumer needs an independently constructed boundary-weight datum once that required class-preserving equivalence is available. The separate disc-boundary weight action and both curvature actions remain Open.

All three current Formalized parents presently feed only this node. During graph pruning reconnect the genuinely used class/character support to the appropriate consumer or geometric producer, and archive any completed alternatives that then become unnecessary. Do not retain orphan actions merely to keep the Formalized count. The certified ledger here is **-1 Open, +0 Open, +0 broadened producers**; final total-node counts depend on that completed-leaf cleanup.

## Exact tagged-end proof

Fix one of the original required data Q, both complete exterior chords `input,output`, its original coefficient field/units and its original positive weight delta. A positive tag is

    t = (middle, qL, qR),
    qL : IsolatedStrip middle output,
    qR : IsolatedStrip input middle.

Keep this ordered Sigma carrier, not a set of unlabelled maps or just a class value. Write iota_Q for the original relabelling homomorphism into Q's common labelled relative-class group. Set

    B(t) = iota_Q(class(qR)) + iota_Q(class(qL)).

At fixed total class B, retain the subtype of these exact tags satisfying B(t)=B. The existing geometric requirement supplies a bijection from the actual boundary carrier in that class to these tags, preserving their original classes and multiplicities. Let chi_Q be the already defined original unit-valued character on that group. For every actual broken boundary e with corresponding tag t,

    weight(e)
      = chi_Q(class(e))
      = chi_Q(iota_Q(class(qR)) + iota_Q(class(qL)))
      = chi_Q(iota_Q(class(qR))) * chi_Q(iota_Q(class(qL)))
      = originalWeight(qR) * originalWeight(qL).

The middle full chord is the same in both pieces. Addition takes place in the signed integral labelled-class group, before characteristic-two counting. The input-side/output-side convention above matches the unary positive-face class. If the gluing class theorem writes output-side plus input-side, additive commutativity and then coefficient commutativity align the displayed scalar product without swapping the actual tag or its ends.

Equivalently, for `w : Class →+ Additive Kˣ`, define `chi(c)=(w c).toMul`. The proof is `map_add`, the defining multiplication on `Additive Kˣ`, and the two exact orbit readbacks. No neck estimate, new weight, inverse bound, cap, representative choice or limiting argument occurs in this algebraic step.

## Local S: exact native character and full-path readback

`NativeCoefficientAssembly.nativePolygonWeight` is the original evaluation's multiplicative value; `nativePolygonWeight_add` (line181) is the exact sum-to-product theorem. `NativeCoefficientStrips.nativeStripWeight` (line31) is that character on the actual strip polygon class.

`TrineLowEnergyWeights.nativeLabelChord` (line25) retains the full path `x.val`. `nativeLabelStrip` (line36) keeps the literal map, input/output conditions, smoothness, equation and finite energy, changing only the proofs of the identical native boundary labels. `nativeLabelModuli` descends that same translation class; `trineModuliWeight_mk` (line57) reads the original quotient weight as `nativeStripWeight lambda (nativeLabelStrip u)` definitionally. There is no new coefficient or capping choice.

The Formalized native-product parent already applies these identical objects in `TrineHeightGluingClassNative.eventually_nativeStripWeight_eq_mul_of_map_eq` (line115). It retains the component quotient weights and actual recovered map. The original three units lambda are unchanged. The finite-profile-weight parent is consistent with the same local character, but its selected-sequence theorem is not a graph-stage theorem and is not required for the elementary tagged-class calculation.

## Every ordinary stage, including the base

`NativeGraphStrips.stageClassMap` (line34) is the ambient identity with the original vertex/stage label map; `stageExponent` (line41) is a Z-linear map on the original strip-class group. `stageStripExponent` (line50) evaluates it on the actual strip class, and `stageStripWeight` (line92) is exactly `stripWeight f` of that exponent. Consequently a same-P class equality gives

    stageExponent(cL+cR) = stageExponent(cL)+stageExponent(cR),
    product_e f(e)^(a(e)+b(e))
      = (product_e f(e)^a(e)) * (product_e f(e)^b(e)).

`NativeGraphBackground.polygonWeight_add` (line112) is the equivalent common-label character theorem, with the original inverse-circulation sign convention already built into `polygonExponent`. No endpoint normalization or extra scalar is introduced.

`NativeGraphModuli.stageModuliWeight_mk` (line68) and `canonicalStageCounts_exponent` / `canonicalStageCounts_matrix` (lines84/104) identify those values with the actual quotient and matrix weights. These definitions are uniform in arbitrary s; there is no s!=empty premise. Thus the same proof applies to P(empty) in its actual full graph ambient space. It does not identify that space with one local three-factor S or invoke a Dart-E result as a local-S theorem.

The Formalized `AllStageCorrectionFamily.classAdditionAt` (Recovery/Invariants.lean:159) and `exists_quotientNeck` (line252) retain the same P, delta, full three chords and original quotient points, for every stage including empty, past one common finite-carrier neck. At the base the particular pointwise choice of zero does not affect that statement.

**Choice boundary:** that public record theorem concerns its specified all-stage family. I do not infer equality with an unrelated coherent correction family merely because both use P and delta. The present cut uses the already required chosen class-fibre collar / class-preserving boundary equivalence; its class property remains an unchanged obligation of `strip-gluing`. No new identity of correction choices is assumed.

## All downstream consumers and multiplicities

For ordinary P(s), `pair-square--curved-identity` already asks for the native curved identity with the original full matrix and coefficient units; `canonical-stage-count` supplies its exact exponent/weight readback. For local S, `pair-square--local-height-curvature` already requires the same geometric boundary theorem at that fixed S and its four full chord carriers.

`PSSClassCounts.ClassPreservingGluing` (line42) is an actual equivalence preserving the entire class label. `classCount_equiv` (line81) transports the complete class-refined count across it. `classCount_twoStage` (line113) counts the original intermediate-generator Sigma of ordered pairs and gives the product of the two counts. `specialized_classCount_eq_of_boundaryEven` (line161) then preserves the identity under the chosen coefficient specialization.

Pointwise applying the original character before or after that reindexing gives precisely the two component coefficients. Tags remain distinct even when their classes or physical maps agree. No sum is replaced by a set of class values; no orbit/pair multiplicity is cancelled or silently divided out. The actual compactification, its full interior topology, boundary parity, class-preserving bijection and disc term are still supplied by their existing actions. This calculation alone does not prove either curved matrix identity.

## Stronger source leads are not new premises

The source-only modules PositiveFaceWeightedContribution and PositiveFaceWeightReadback express the same elementary reindexing and native readbacks. Their absence from the complete-source-audit hash inventory is recorded; I do not grant them compiler acceptance from source text or guard comments, and the cut does not rely on importing their unqualified outputs.

PositiveBoundaryWeightCore/Stage/Trine address the stronger arbitrary FullConverges-limit route. Their interfaces explicitly need actual positive-face classification, sequence-class stabilization and exact native character readback. Those are genuine geometric hypotheses; `map_add` cannot supply them. They are unnecessary for the chosen proof, which already counts the class-preserving actual tagged boundary. If one instead demanded an independent theorem about every arbitrary full-building limit before the retained boundary identification, the unpaid adapter would be: identify that very building with the original ordered isolated-pair tag and transport the original approaching sequence's signed class to its exact building class. No such stronger acceptance is claimed here.

## Reproducibility and boundary of this verdict

`source-bindings.json` fixes the inspected source bytes/Git blobs at the immutable baseline and distinguishes existing recorded source pins from source-only leads. `scope-and-ledger.json` records exact consumers, current parent statuses, the unchanged geometric gate, and the -1 Open proposal. Hashes establish identity only; the mathematical justification is the explicit same-class/same-character argument and the unchanged consumer contracts above. A fresh independent referee should check this deduction before the active graph is changed. No graph/status edit was made by this review.
