# Release the redundant generic PR #212 CI group

This one-use workflow is an operational scheduling action, not compiler or mathematical evidence. It is intended only for a newly created `codex/relative-universal-release-generic-f0de` branch in `gexahedron/unit-vector-flows-lean`, first attempt. The group selection and cancellation expression both include the repository, event, exact ref, branch-creation, non-deletion and attempt guards; later pushes, reruns and other contexts receive an isolated group with cancellation disabled.

The exact group is `lean-ci-refs/pull/212/merge`, from the generic `Lean CI` workflow at source 2f1e516e6780b93d7bfc86dcec0208c4fb87624d. Main f37fedbbbe9adba7ea94f8600dd733dfc5bef659 retains that group for this branch. The targeted source-check group `relative-universal-f0de-212` and original-evidence group `relative-universal-original-evidence-publisher-f0de` are distinct.

The reviewed intended members are the obsolete running generic run 48510654913 at 2f1e516e and its duplicate pending generic run 48534725015 at 0ef1a49f. The running source is already superseded by the independently reviewed repair, whose dedicated exact-source run 48534724998 remains queued. This workflow must be activated only after a fresh inventory confirms those group members and the proof head 0ef1a49f1dea74d2c352736c9ea0cff7a90f1a2b, while new generic PR #212 triggers are held. It targets the group members at scheduling time, not immutable run IDs.

GitHub processes workflow concurrency on queueing. Ordinary cancellation is requested for the running group member, and the pending duplicate is replaced. The inert completion job has no permissions, checkout, API call, source edit, artifact edit or publication step. It does not reserve a runner for our proof and does not claim that cancellation has already occurred.

The obsolete workflow has always()-guarded cache save, packaging and upload steps. They may attempt progress preservation during cancellation; no exported checkpoint is claimed until an actual artifact is observed and authenticated. Ordinary cancellation has bounded process shutdown and a documented five-minute cancellation timeout. No force-cancel API is used.

Official primary documentation:

- https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/control-workflow-concurrency
- https://docs.github.com/en/actions/reference/workflows-and-actions/contexts
- https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-cancellation

This release branch is not for merger into the proof or main branch. All existing main files and both watched proof/publication workflows stay unchanged.
