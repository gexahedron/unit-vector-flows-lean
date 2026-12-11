# Reviewed publication scope

The temporary workflow is limited to `codex/proof-reduction-current-20261210-2653`. It verifies the literal publication-plan SHA-256, exact triggering commit, original baseline, reviewed helper/specification and review records, unchanged builder/templates, paper identities, and the complete fixed output whitelist. It accepts no arbitrary destination or command.

The runner reproduces the locally validated 770-node, 2110-arrow graph with 615 Proved, 145 Open and 10 Conditional actions. The original blueprint validator runs unchanged. It then normalizes only the original builder's single generation timestamp to the recorded local render time and compares all sixteen full output SHA-256 values. This is metadata reproducibility, not a new proof or compiler acceptance.

The job uses repository-content write permission only to commit those enumerated outputs on this dedicated branch. It verifies the remote head is still the triggering commit and uses an ordinary fast-forward push. Source, validator and unrelated changes fail the path and input-hash checks. The temporary workflow is removed before the pull request merges.

The reviewed paper PDF was already uploaded with Git blob `3cea0c50a811d01174863239ee5160a4e2487a1d`; its SHA-256 is independently checked in the publication plan. No compressed payload or opaque restoration bundle is used.
