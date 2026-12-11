# Independent bounded review: pinned checkpoint seed for two source-only PRs

Recorded 2026-12-10 07:01 UTC. Repository: gexahedron/unit-vector-flows-lean.

## Result and reviewed identity

PASS, source/control review only, for final candidate Git blob 9ae847d0cc08a1533d60d6142f45d3f0e6aecfac, 9,125 UTF-8 bytes, SHA256 1542a6e5d6c66604f68164a226d06d3a0d37bf5fd19b044fd85ef8c7edf7f27d. No branch/ref was changed, no Lean process was run, and no job log or checkpoint archive was downloaded for this review.

This candidate supersedes the proposed cache-miss-only variants 22b5c605a362a36a8ba34376514696bcc7741388 and 57de0953092926cfa4e0e21f6c277c4e8f72e7a8 for activation. Those variants remain distinct inert source objects; their earlier review does not describe the final activation condition.

## Exact delta to the standard workflow

The standard .github/workflows/lean-ci.yml was independently read at main commits 12c328d9fde7d002071c04dbacc8672493899ad8 and 5248247e1a24878df4f141b0153b37a42d0ecb72. Both have the identical Git blob d752b461f36e8ae883fd45f6b03cb2c743ed498a, 5,729 bytes, SHA256 1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45.

The final candidate inserts exactly one step, immediately before the existing locked-package and official-mathlib restore. Removing that entire step reproduces the standard workflow byte-for-byte. There is no added cache-step id and no occurrence of cache-matched-key in the final candidate. Its inserted heading and condition are exactly:

```yaml
      - name: Restore pinned full dependency checkpoint for owned source validation
        if: github.event_name == 'pull_request' && (github.head_ref == 'codex/continuation-equation-source-440d' || github.head_ref == 'codex/continuation-coherent-core-source-440d') && steps.plan.outputs.has-roots == 'true'
```

Everything from the inserted step's env block through its final Python heredoc delimiter is byte-identical to the corresponding previously reviewed donor-restoration step in workflow blob 376b099d444a2f1beb703ad346ab1785713a246c. Thus the only differences within the copied step are its heading and activation condition.

The final condition deliberately selects a nonempty planned contribution on either named pull-request head even when the ordinary incremental-cache restore matched. This ensures that an identified pinned baseline is considered rather than assuming an arbitrary standard-cache hit already contains the advanced project dependency closure. Main pushes, workflow dispatches, other head branch names, and empty plans do not select this step.

## Preserved controls and restoration integrity

Exact removal equality preserves all existing triggers, read-only contents/actions permissions, concurrency and cancellation settings, checkout, toolchain installation, infrastructure test, cache identity computation, merge-base contribution discovery, planner outputs, default lean-v1 cache prefixes, package restoration, build flags, fresh condition, resource limits, failure-progress save, checkpoint pack, and artifact upload behavior. The build remains jobs=1 and memory-mib=10000 with its unchanged 270-minute timeout and conditional --fresh. Future actual manifest selection, root scope, runtime identities and fresh results still require inspection; this source edit does not assert them.

The copied script names only artifact 16364624066 from owned failed run 48466934332/1. The provider artifact-list response was independently re-read: name lean-checkpoint-1, 3,659,887,345 bytes, digest sha256:36fee0b8886188982ca92a95faffb4b0da022b947a90f8c7754c2129117496c7, created 2026-12-10T04:20:38Z, expiry 2026-12-24T04:20:13Z, expired=false, provider head 78c5fe3cd5ff52d5a17ff26a48502c2c8cc84356. Existing complete provider packet 926317c17144e4dffc8afb49e19e6d96481357cd binds those earlier full records. The script's truthful failed-progress comment retains integration b195c5433b12b057ee4b87d827afe6875f69314c. The blocked original PR #134 archive is neither named nor accessed.

The unchanged script checks the pinned ZIP size and SHA256 before member access, permits exactly checkpoint.tar.gz plus checkpoint.sha256, rejects directory/symlink/encrypted members, authenticates the inner checksum through the outer digest, and invokes the common restorer with that checksum. The unchanged restorer was fetched at both reviewed main commits: tools/lean/ci.py blob e54aab6a61d786c96d0ea94301f92240e4296ae5. Its digest, exact identity/ABI, complete inventory, path, member-hash and destination checks run before cache mutation. It merges missing files and rejects differing existing bytes; it does not overwrite conflicting files or source. The known donor can therefore supplement a partial default-cache restore without weakening cache integrity.

This review verifies source equivalence and provider metadata. It does not independently verify downloaded archive bytes, successful restoration, compilation, audit semantics, or a fresh proof pass. Restored failed-build progress remains separate from proof acceptance and source landing.
