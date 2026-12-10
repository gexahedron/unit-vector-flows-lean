# Cache lookup isolation review

During a native Lake `--no-build --no-cache` dependency-hash lookup, Lake materialized its dependency configuration and normalized the mathlib origin URL. The first private lookup view had isolated sources and build metadata but mistakenly linked the shared Git metadata. Lake changes dependency remotes during configuration loading even without `lake update` (`Lake/Load/Materialize.lean`, `materializeGitRepo`).

The observed original value was `https://github.com/leanprover-community/mathlib4.git`; Lake changed it to `https://github.com/leanprover-community/mathlib4`. Recovery first asserted that the current value still exactly matched Lake's changed value, then restored only the original `remote.origin.url` key. No broad configuration reset was performed.

All ten lookup package Git metadata directories are now private copies. Their object databases use read-only Git alternates to the original object stores, so future Git configuration/index/refs writes stay within the lookup workspace. The lookup build directories contain independent metadata and links to immutable borrowed binaries. The lookup prohibits source proof builds.

## Recheck of borrowed inputs

All 639 shared source/artifact files referenced by the five D032 qualification snapshots were rehashed from their physical paths: 125,481,900 bytes, zero mismatches. The recheck covers runs `1796831012238506705`, `1796832555398691812`, `1796833235598429913`, `1796833567788326010`, and `1796832808791326150`.

Full local machine-readable recheck: `/home/agent/jain-d032/cache-survey/shared-input-recheck.json`.

Recheck SHA-256: `ec3fde05d7092c9f18df95556591b8df8ff241046ec33e73c5c78bc0cd1428a7`.

The mathematical source and six-companion hashes used by those runs remain unchanged. This review records an environment repair, not mathematical acceptance.
