# Main 188 compatibility with the current owned proof inputs

The two existing Lean files changed by main `188fe6093c418124f56034e20da6e59f71b024e6` are outside the owned proof import closure. This conclusion uses the complete authenticated 2f classification and inherited-source ledger, then exact source-tree and import-graph transport to proof `1d89816b0a0353ac05a1532a615c792ddb71172f`. It is not proof acceptance: the current trial has failed and its actual diagnostic is being authenticated.

## Exact changed sources

| Module | Main change | Owned fresh or inherited input? |
| --- | --- | --- |
| `NativeRelativeContinuationSectionMovingAttachment` | Extracts the existing construction into `movingRelative_nativeContinuationSection_at_reference` for a supplied `C`; the original existential theorem constructs one `C` and calls that helper. Imports are unchanged. | No |
| `NativeRelativeContinuationSectionMovingSelectedAttachment` | Adds `SelectedIdentityAdoption`, uses its retained generic choice, and supplies regular-member/native/identity-specialization attachments. | No |

The new `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption` import is also outside the owned closure. The identity-specialization theorem is not evidence for the positive-neck same-section Fredholm premise in our consumer.

## Actual source-cone evidence

The authenticated original classification for run `48510655034`, proof `2f1e516e6780b93d7bfc86dcec0208c4fb87624d`, records 45 fresh modules and 2,437 inherited modules, for 2,482 project modules. Both attachment names are absent from the fresh list, inherited list, project import graph and source-fingerprint map; they are also absent from the inherited-source ledger.

The complete `JainFirst` tree at that proof was `b79729b9f216e412df4ed295dc1fb3aaec40d5bf`. Replacing only the consumer leaf with current blob `58b79fcbd3b0a41252eb455bac7e13d2c4e751b2`, and hashing the original binary Git tree entries from the leaf upward, gives `4ada71a04a7336070e3f3bc1a446212604a49c7d`, exactly the current immutable provider tree. Every other entry in those trees is unchanged. This binds the old actual source graph to the current source without assuming that a compact run summary contains the full cone.

The current consumer adds direct exposure imports of `JainFirst.Native.SpatialRelativeSection` and `JainFirst.Analysis.RelativeJetSection`; both were already imported through the existing Section chain. Recomputing the closure with the exact controller import grammar and current consumer adjacency gives the same 2,482-module set. Neither changed main attachment becomes reachable.

The JSON report gives all source sizes, SHA256 values, Git identities, tree reconstruction steps, classification/ledger identities, and durable compressed-evidence blob locators. The two adjacent diff files contain the complete source diffs. Root's separate complete main-tree report supplies the exhaustive main delta and unchanged shared controls; the capped compare API was not used as an exhaustive inventory.

## Publication boundary

Frozen blueprint publisher V1 checks every pre-existing `JainFirst` source path. It therefore rejects these two main changes even though neither is an owned proof input. That is a stricter publication precondition, not a demonstrated change to the tested input cone. No guard, controller, source, index or branch was changed by this analysis. Any eventual change to that precondition requires its own concrete review and cannot be inferred from this report.
