# Independent interior-chart initial-choice review

Provenance: `/root/compactness_corollary_referee`, 2026-12-10, baseline `5248247e1a24878df4f141b0153b37a42d0ecb72`, isolated branch `codex/initial-choice-simplification-20261210`. Read-only source/contract audit and my own hash/receipt checks. No Astra, external model, subagent, Lean execution, build, cache copy, canonical edit, commit or push.

## Verdict

**ESTABLISHED: the D032 native interior-stratum conclusion does not need the selected-chain or critical-concentration caps. It does not even need a local relative-chain law or a local index-system witness.** Its exact source consumer is universal on weaker retained data already supplied by accepted main initial selection and ordinary regularity APIs.

The published Conditional guard is stronger than the premises of the accepted Lean theorem. It groups three compactness caps into a common global initial-selection interface. This is safe as a sufficient premise but unnecessary for the interior-chart conclusion itself. Removing that excess premise must not be presented as acceptance of the old three-cap selector.

This audit supports releasing **one Conditional application**, with no new Open action. It removes **zero Open actions by itself**: the old three-cap selection parent still has local-S breaking as a second consumer. Retiring that parent requires the separate breaking/initial-choice audit.

## Exact weakest supplied-data premise

The accepted definition `retainedSelectedInteriorHomeomorphisms` in `NativeInteriorCharts/Selected.lean:45` takes:

1. the same graph/axes, local height, `F`, `aL`, rate and original positive weight `delta`;
2. the retained `P : OrdinaryStageFamily G phi axes F aL` and its `hw : StageWeight G phi P delta`;
3. `hRegular : AllStripsRegular G phi P hw`;
4. the original `hPacket : OriginalLocalPacket epsilon P.local_pos P.local_lt_pi rate delta F aL`;
5. the **inner** `baseCap`, `BaseModelWeightCap G phi epsilon baseCap`, and `delta < baseCap`;
6. the **supplied** family `Qbase i o u : RetainedBaseProductChoice G phi F aL P delta i o u`.

That is the full displayed argument list. The outer `HeightWeightCap` and the inner `BaseModelWeightCap` are different objects and must not be interchanged. No selected-chain conclusion, critical-alternative conclusion, relative-chain theorem or `LocalIndexSystem` occurs in this definition's premises.

The ordinary part, `retainedOrdinaryInteriorHomeomorphisms` at `Ordinary.lean:52`, uses `hRegular` at proper stages and the supplied `Qbase`, original packet and base-model cap at the empty stage. `BaseStratum.lean:84` identifies the native one-dimensional stratum with index two of **that same** product chart derivative. The code does not replace it by a local limiting index or an index from another product choice.

The local-S part, `retainedTrineFullIndexTwoClassHomeomorph` at `RetainedTrineStratum.lean:174`, takes only the original packet at the supplied `F`, `aL` and `delta`. `RetainedTrineChart.lean:49` obtains the actual realized chart from the packet's own pair acceptance, two end gaps, decay and off-center regularity. Its file explicitly records that no extra restriction on the already selected weight is used. It detects the actual full spatial derivative, not a selected-chain surrogate.

Here the retained local datum is literally `F.data aL`. A separately named local index system may be retained by other proof consumers, but this theorem does not choose, change or use one. The local datum S and a witness of `LocalIndexSystem` should not be conflated.

## Same maps, class and topology

`ConsumerD032.lean` exposes the original global ordinary class transport and both original unary quotient directions. Proper and base forward maps are the original `UnaryQ.symm` with the same subspace restrictions; their reverse maps are the original `UnaryQ`. The local-S forward/reverse readbacks likewise retain its original unary quotient. These are literal readbacks, not new chart choices.

Class fibres retain the full signed class and original induced topology. The argument supplies both directions of the one-dimensional local-interval criterion using the actual completed derivative. It makes no compactification, bubble-extraction, full-building exhaustion or critical-profile assertion. Those unrelated conclusions cannot justify adding their caps to this theorem's weakest premise.

## One initial packet, one ordinary member, one product family

The accepted main theorem `NativeBaseStageRetainedInverseSelection.lean:39`, `selectedWeightOrder_with_originalPacket_baseModels`, already makes **one** original packet call below the minimum with the datum-independent base-model cap. Its returned data include:

- the full original packet at the chosen `F`, `aL`, rate and `delta`;
- an inner base-model cap above that same `delta`;
- `StageWeight` for every `P` in the same fixed ordinary family;
- the original native base conclusions on that same family.

Then use existing `mixedRegularityAll` in `StageRegularity/Main/AllStrips.lean:78` at these fixed `F`, `aL` and `delta`. It selects the ordinary member **within that same family** and supplies `AllStripsRegular` at its retained weight. This is the existing member-selection step. Do not call `mixedRegularityAllOrder` afresh: that wrapper invokes a weight selector and would not preserve an already retained tuple.

The original packet gives `gap`, `hAcc` and `hOff` through `NativeBaseStageOriginalPacket.lean:76`, `originalLocalPacket_nativeFields`. If the full proof names a product family from those witnesses, retain them once and set exactly

    Qbase i o u := retainedBaseProductChoice G phi F aL P hAcc hOff i o u.

`NativeBaseStageRetainedProductChoice.lean:38` stores the actual factor charts, centers, models, normalizations and full product regularity. Its `retainedBaseProductChoice` at line 83 chooses that record, and `.spec` at line 99 projects the same chart/center rather than another witness from a bare existential.

At the D032 consumer, **pass the already supplied Qbase**. Its theorem is universal in that family. There is no need to identify the supplied record with a newly chosen chart from an existential base-regularity statement, and no authority to make that replacement. If gap/hAcc/hOff or Qbase were already selected by a stronger initial construction, use those literal witnesses unchanged; the weaker D032 premises are simply projections of its output.

The local-S proof may internally derive packet acceptance facts, but its final datum, full derivative property and native quotient are those of the same original `F.data aL` and `delta`. This does not select another local datum or replace the externally supplied base product family.

The direct application is already the accepted definition:

    retainedSelectedInteriorHomeomorphisms G phi P hw Qbase
      hRegular hPacket hBaseCap hDeltaBase

No new analytic lemma is needed to apply it. I did not compile or claim a newly named end-to-end selector wrapper. The historical note about the uncompiled **stronger PR151 adapter** remains historically correct, but it does not make the unused selected-chain/critical-cap premises necessary for this weaker universal consumer.

## Evidence checked

I independently rehashed all **19 D032 implementation/audit sources** against `blueprint/evidence/native-interior-charts-d032/acceptance.json`; all match. That acceptance records the actual successful run `48373133683/1`, 48 public types, 18 implementation origins, 252 originating declarations including 157 private declarations, and only the standard three recursive axioms. This audit relies on that accepted evidence and does not replay its compiler or artifact verifier.

For the weaker initial selector, `blueprint/evidence/native-paper-frontier.json` has an exact fresh strict receipt for `NativeBaseStageRetainedInverseSelection`:

- source SHA256 `133c40293fe4ee2693e673aa65d6c638f54b14da7d350ed4dc3b34ebeea88987`, matching current main;
- receipt SHA256 `848d957da1d1429cea8acd9a6214a2563bd3ede147c3db87763e785c281135e7`, independently rehashed;
- `warningAsError = true`, `stable = true`, `exit_code = 0`, and all five compiled artifacts present in the recorded strict receipt.

The accepted `NativeBaseStageRetainedInverseAudit.lean` source is unchanged and explicitly guards `selectedWeightOrder_with_originalPacket_baseModels` as an exported theorem. Its recorded exhaustive actual-origin inventory contains both declarations of that implementation module, including the required theorem, with only `propext`, `Classical.choice` and `Quot.sound`.

The existing six other boundary-interior-chart parents are all Formalized. They retain the actual native geometry, proper/base/local-S quotient coverage and original full derivative attachments. The actual all-strip-regularity and selected-weight steps remain available through those parents. Removing the excess cap guard therefore need not add a new Open prerequisite.

## Proposed scope correction

Preserve the original D032 statement and its required maps, topology, full derivative indices and selected data. Replace the three-cap selected-packet premise by the exact weaker supplied-data premise above. Cite the accepted original-packet/base-model selector and fixed-family `mixedRegularityAll` application, and retain the same named Qbase in every consumer.

Preserve the old node record and Conditional acceptance as history; do not rewrite the historical packet into an unconditional producer. A new source-level application review should record why the extra guard is unused and which existing accepted sources discharge the weaker selected-data application.

This does not prove that an arbitrary already chosen packet meets a new cap, shrink a retained weight, reselect a member, or identify unrelated Classical.choice products. It also does not settle local-S breaking, critical concentration extraction or the remaining global compactification construction.
