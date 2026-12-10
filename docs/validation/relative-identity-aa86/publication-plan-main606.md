# Identity-face publication update against main 6065574

**Prepared source and contract review only. The identity implementation remains unaccepted pending its actual strict build, exhaustive audit and independent evidence review. No proof pin, active blueprint record or status is changed by this document.**

The proof candidate remains [926aef7c6c9e6d21f839f3ea452992e6cf49e163](https://github.com/gexahedron/unit-vector-flows-lean/commit/926aef7c6c9e6d21f839f3ea452992e6cf49e163). This addendum updates the publication baseline to [6065574c66934524c0000a56478c4b00d0681364](https://github.com/gexahedron/unit-vector-flows-lean/commit/6065574c66934524c0000a56478c4b00d0681364) and supersedes only the predecessor-status/publication parts of [the 926a plan](https://github.com/gexahedron/unit-vector-flows-lean/blob/3d2a9be40ebe5bf899963383c6e7baeeabe6611c/docs/validation/relative-identity-aa86/publication-plan-926a.md). Its original source map, selected-witness argument and pending evidence gates remain applicable to the unchanged proof pin.

## Exact target and predecessor comparison

The entire `continuation-analysis--identity-face-regularity` record is unchanged between 926a and current main, in both catalogue and active milestones. Its five incoming arrows, in their original order, are unchanged. The source-audit digest remains `081417b5a455177221613708f64d52d86418817df7bb2b7a8b48fc758af63ff3`.

| Original predecessor | Status at 926a | Status at main 606 | Record comparison |
| --- | --- | --- | --- |
| `cylindrical-test-curves--all-strip-regularity` | proved | proved | Entire record unchanged. |
| `continuation-analysis--parameter-data` | open | proved | Explicit contract correction; five fields changed, own prerequisites retained. |
| `continuation-analysis--parameter-sections` | open | open | Entire record unchanged. |
| `continuation-analysis--common-weight` | proved | proved | Entire record unchanged. |
| `cylindrical-test-curves--selected-comparison-endpoints` | proved | proved | Entire record unchanged. |

The current target's old evidence paragraph still calls parameter-data Open. That is historical wording in an otherwise unchanged record. The eventual identity evidence update should describe current predecessor statuses; it must retain the target statement, assumptions and all five original needs.

## What changed in parameter-data

The current [parameter-data record](https://github.com/gexahedron/unit-vector-flows-lean/blob/6065574c66934524c0000a56478c4b00d0681364/blueprint/atomic/catalogue.json) is Proved for the relative inverse homotopy on every nonnegative neck: literal original identity at zero neck, and the same two fixed selected comparisons at the ordered broken end. Only its statement, status, files, assumptions and evidence changed. Its own three prerequisites did not change.

The [new reconstruction report](https://github.com/gexahedron/unit-vector-flows-lean/blob/6065574c66934524c0000a56478c4b00d0681364/blueprint/evidence/open-obligation-reduction-20261210/mathematical-reconstruction.md) explicitly removes the former demand for an additional finite selected-K face. It does not claim that the stronger old statement was proved. The [archived original record](https://github.com/gexahedron/unit-vector-flows-lean/blob/6065574c66934524c0000a56478c4b00d0681364/blueprint/atomic/history/open-obligation-reduction-20261210-before.json) is exactly the parameter-data record present at 926a. The correction retains the full endpoints, original moving tracks, same admissible families, fixed selected parameters and the zero-neck/broken-limit vanishing of the relative addition.

I read the complete reconstruction report, its [source bindings](https://github.com/gexahedron/unit-vector-flows-lean/blob/6065574c66934524c0000a56478c4b00d0681364/blueprint/evidence/open-obligation-reduction-20261210/source-bindings.json), the relevant active source-audit entries and the earlier [source-author contract note](https://github.com/gexahedron/unit-vector-flows-lean/blob/6065574c66934524c0000a56478c4b00d0681364/blueprint/evidence/native-relative-continuation-contract.md). The new record relies on already accepted constructors and historical runs 47782169343, 47806765541 and 47818700065; it explicitly claims zero new Lean sources and no fresh compilation. This review checks the current contract/evidence and exact source identities. It does not claim a new execution or reauthentication of those historical archives. The earlier contract note's Open status is historical and is superseded by the explicit current reconstruction.

## Paper-faithfulness finding

The manuscript [s2_flows_bridgeless_graphs.tex](https://github.com/gexahedron/unit-vector-flows-lean/blob/6065574c66934524c0000a56478c4b00d0681364/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) has identical bytes at 926a and main 606, Git blob `4abf5fbc99229a6d8eac2d6201aad6423053d418`.

- [Lines 1306–1314](https://github.com/gexahedron/unit-vector-flows-lean/blob/6065574c66934524c0000a56478c4b00d0681364/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1306) define the round-trip clock and state the stationary lower boundary at zero neck and separated comparisons in the infinite-neck limit.
- [The paragraph “Uniform curvature along the relative homotopies”](https://github.com/gexahedron/unit-vector-flows-lean/blob/6065574c66934524c0000a56478c4b00d0681364/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1360) fixes both selected comparison parameters, specifies the vanishing multipliers at zero, and retains those same comparisons at the broken end; the explicit formula and conclusion are at lines 1375–1385.
- [Lines 1408–1420](https://github.com/gexahedron/unit-vector-flows-lean/blob/6065574c66934524c0000a56478c4b00d0681364/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1408) describe the compact construction from the two already selected members and its uniform allowance.

Those passages require the identity face and the broken composition end. They do not require a separate finite geometric face equal to a selected comparison map. The new parameter-data statement therefore matches the paper already in the repository. No manuscript amendment is indicated. This assessment does not identify a finite continuation datum with an algebraic composition operator, and it does not restrict the identity action to constant solutions: a stationary boundary still allows every native identity solution quantified by the target.

## Source and peer-interface snapshot

All eleven accepted moving-section implementation files from PR173 are byte-identical between its merge `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231` and main 606. The four additional checked files `NativeRelativeContinuationCompactRelative`, `NativeRelativeContinuationMovingRelative`, `NativeRelativeContinuationMovingTracks` and `NativeRelativeContinuationMovingJets` are also byte-identical. The companion JSON records all fifteen exact Git blob comparisons. This is a bounded interface check, not a whole dependency closure or compiler acceptance claim. The two attachment modules changed by our adopted selector remain changes owned by the proof candidate; main has not independently changed their accepted base.

[Claim170's latest inspected update](https://github.com/gexahedron/unit-vector-flows-lean/issues/170#issuecomment-7574263742) retains parameter-sections as Open. Accepted PR173 is merged at d053. The next [draft PR220](https://github.com/gexahedron/unit-vector-flows-lean/pull/220) has source `dc0622104da5c7c87f05c5b869f4b43d0650fbe2`, base `66fd24c6e772ed443a11acc99ccca074eee4425a`, and an update timestamp of 2026-12-10 03:54:53 UTC. It concerns compact native recovery/coverage and conditional local charts, with thirteen implementation modules plus Audit. Its atlas explicitly retains closed range and finite-dimensional kernel of its literal operator; full validation is pending. Those are that peer contribution's stated premises, not new premises for our identity derivative argument. The inspected claim/PR comments contain no request to adapt our selected packet. No peer source or claim was edited.

## Revised eventual publication boundary

After the unchanged identity candidate passes all required acceptance gates, the appropriate current-baseline transition is **Open to Conditional**, with exactly one original unfinished predecessor:

```json
[
  {
    "node": "continuation-analysis--parameter-sections",
    "hypothesis": "The original full local native-zero correspondence, including relative boundary charts, for the same H_tau,c and its actual selected local sections. The local reference, joint section, state and parameter derivatives are the fields already constructed by retainedMovingSection_at_regularMember; its native theorem and identity-regularity theorem refer to that same packet. The remaining native-zero/relative-boundary-chart application belongs to this original predecessor, without an additional chart-compatibility or global-atlas assumption."
  }
]
```

Keep parameter-data as a proved incoming dependency. Do not keep its old Conditional premise or introduce a replacement finite-face obligation. Keep the other four incoming arrows, including the remaining parameter-sections arrow. The native theorem and identity theorem still use the same explicitly chosen packet from `retainedMovingSection_at_regularMember`; there is no sixth compatibility premise, extra global-atlas requirement, parameter-Fredholm premise or reselected weight/member.

The actual source argument is unchanged: every proper stage, including the empty stage; both original starting profiles; every full ordered chord pair and native solution; every relative parameter; the original positive weight; and equality of the actual state derivative to the original certified operator. The original parameter-sections predecessor continues to own its remaining full native-zero/relative-boundary-chart application.

The generator `blueprint/build.py` is byte-identical to 926a (blob `ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7`). Its existing rule requires Conditional premises to be incoming arrows and forbids Proved applications with unfinished inputs. The current active diagram has **779 actions / 2207 arrows / 615 Proved / 155 Open / 9 Conditional**. If this target alone later becomes Conditional, the corresponding counts are **615 / 154 / 10**, with the same action and arrow counts. Preserve the current-main frozen/layout state; never restore the historical 791-action counts from the earlier plan.

Compilation and evidence gates remain **15 implementation origins, 16 fresh roots including Audit, 89 required public heads and 13 expanded definition bodies**, exhaustive actual-origin enumeration including private/generated declarations, and recursive standard-axiom-only checks. Require the source-bound receipts and independent final elaborated-contract review before any target status write. Root separately assesses the full proof/import compatibility with the new main; the bounded unchanged-source check here does not replace that step.
