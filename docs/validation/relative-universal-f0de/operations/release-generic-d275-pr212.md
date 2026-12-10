# Release the redundant generic check for the d275 trial

This is an owned scheduling operation for PR #212. The exact generic run is `48547534408`, job `149155547334`, head `d2755c0c92e57565419fd87610e7736228d4597c`. At the checked provider observation it was queued and had no runner assigned.

The workflow is the independently reviewed one-use release mechanism from commit `6fc79d63b4bed5baac5040b1ec2bad61408bf422`, with only the exact trigger branch changed to `codex/relative-universal-release-generic-d275-f0de`. Reversing that branch substitution restores the previous source byte for byte. Its first branch-creation push, exact repository/ref/event checks and run-attempt-one guard are retained.

It requests cancellation only within `lean-ci-refs/pull/212/merge`. The dedicated common-fresh proof run `48547534492` uses the distinct `relative-universal-f0de-212` group. The artifact publisher also has its own group. This operation must not be used as proof acceptance, a passed CI status, or evidence of an exported checkpoint.

The placeholder completion job has no token permissions and performs no compilation, publication or ref changes. Subsequent pushes and reruns are inert. The operative source and exact provider preflight are reviewed before activation; no peer run is targeted.
