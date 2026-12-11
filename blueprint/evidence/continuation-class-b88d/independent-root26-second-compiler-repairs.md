# Independent review: two root26 elaboration repairs

Result: PASS as an exact source-delta review. Neither replacement has yet been accepted by a new compiler run. Public contracts and all axiom guards are unchanged; no hypothesis, source family, physical map, or selected clock is changed.

## Executed diagnostic binding

Complete primary diagnostic packet: `003514b9c5cd22680cd46ec1e923e30454df4df6`.
Source: `0f06bccea21531f020954723b21037bf9f1e9fb2`.
Workflow run/job: 48670799880 / 149595993140.
Full raw log SHA256 recorded by the packet: `03005c644b74180b16330d287d79dafa3f34c4eaf55e8f8d16d81728a72da209`.
The packet reports two primary elaboration errors and their dependent guard cascades, with no fresh phase.

## OriginalRootLevelOuterAnnulus

Old source: `9bca0144cd1af96890027ac2a5398d827601b10e`.
Replacement: `d5decdbbd9cfbb6d93fa4272dbdc16564256eee8`.

I mechanically verified that the complete file changes only the call to compact_neck_outer_annulus_probe_tendsto: it supplies the previously implicit original family `fun n ↦ selectedBubbleWindowMap u σ a n ∘ A` and the already chosen selector τ. All three public theorem statements and all three guards are byte-identical.

The failed hClose goal had precisely those two metavariables: the actual closeness certificate already concerned this original selected family at τ n. The generic lemma's actual interface, read in repaired OriginalRootOuterAnnulus `30868f23d182354b42529cbb655d964ab581b8c6`, takes an arbitrary u : ℕ → ℂ → M and τ and concludes the same family at τ(ν n). Explicitly instantiating those arguments therefore selects the existing family and clock rather than weakening hClose or changing the conclusion. The unchanged subsequent source readback recovers the same actual physical probe.

## OriginalRootPlaneProbeLimit

Old source: `5ccbea7da908d73a5c9d02dc7462b21b68dc4948`.
Replacement: `0ee5a9f0af49cc4eadd9a76f7d89e29be47160de`.

I mechanically verified the unique complete-file replacement at the final vacant-probe membership step. It opens the target's set-preimage notation into the literal desired original strip membership, introduces `hClock : P'.subsequence (τ n) = P.subsequence (sel (τ n)) := rfl`, and adds hClock to the existing final simpa. Both public theorem statements and both guards are byte-identical.

The source defines P' literally as P.refineOriginal sel hSel. The defining primary FrozenPayloadGapRebaseAppend, blob `bd43cb50d777cd3708105cdd2a91c2da53c9069f`, defines its subsequence as P.subsequence ∘ sel. Thus the new equality is a definitional readback of the same original selector, not an additional premise. It matches the complete compiler mismatch between P'.subsequence(τ n) and P.subsequence(sel(τ n)). The original hSource coordinate equality and hValue membership remain unchanged.

## Acceptance boundary

The exact source transforms each occur once and exhaust their respective file diffs. No source-body generalization, namespace substitution, guard change, build-gate change, or branch mutation is involved. These are ready for the next unchanged root26 validation attempt; this review makes no executable-success claim.
