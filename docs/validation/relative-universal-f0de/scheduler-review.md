# Independent review of the scoped scheduler change

Reviewer: `/root/independent_referee`, 10 December 2026.

**No scope or evidence-preservation objection to the exact reviewed scheduling change. This is not proof acceptance.**

I independently compared `.github/workflows/relative-universal-onto-f0de.yml` with its committed version and checked byte equality with precisely one replacement:

```yaml
cancel-in-progress: ${{ github.event_name == 'pull_request' }}
```

This replaces `cancel-in-progress: false`. The resulting file has SHA-256 `741807ae8a992930297a12a5324d17ba70e4ac6d9f7f53552f0529359615579e`.

The existing group remains `relative-universal-f0de-${{ github.event.pull_request.number || github.ref }}`. The change enables retirement of superseded pull-request runs in that lane's group; manual dispatch still evaluates the cancellation expression to false. GitHub's [official concurrency documentation](https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#concurrency) supports conditional `cancel-in-progress` expressions using the `github` context and requires distinct groups to prevent interference between workflows. Root separately checked that official source and the group scope.

The source-SHA selection, trigger filters, permissions, pinned actions, compiler installation, dependency restoration, unchanged strict checker/controller, 80-module guard, artifact steps and global Lean workflow are unchanged. The six implementation modules and Audit retain their exact reviewed source bytes.

Completed validation evidence already retained by the build monitor is unaffected by this file edit. A canceled run contributes no successful proof result. Its observed metadata and any available diagnostics remain historical progress records; `if: always()` is not treated as a guarantee that a canceled run produces a complete artifact. At review time the change addresses an obsolete queued candidate blocking the current candidate, and no cancellation outcome is assumed in advance.

Acceptance still requires a complete fresh strict run, its original provider/source/compiler/dependency/output binding, exhaustive actual-origin/private/generated declaration coverage, full exported kernel types and recursive axiom review. This scheduler change neither relaxes nor replaces those gates.
