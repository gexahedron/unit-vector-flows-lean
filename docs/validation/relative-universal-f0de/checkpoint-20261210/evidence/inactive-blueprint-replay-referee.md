# Independent review: inactive blueprint replay capsule

Status: exact replay verified; no mathematical acceptance or live application.

Reviewed script SHA256: `349d6070e9a6146c4aa1a96bc7751ad3ac4bb006d095b496ac8e9cb07e1c5a02` (`integration-tools/replay_inactive_blueprint.py`).

Reviewed capsule: 20,911 bytes, SHA256 `708c932d4248b0742722cfb5a85b0478c15574a42e8289e859066e840553123c` (`integration-candidate-0a653c/replay-capsule.json`).

I read the complete script and checked the capsule's immutable base/tree and complete replacement data against the previously reviewed 0a candidate. The script restricts the output file set to the six intended blueprint files. It reads exact Git objects, verifies all seven baseline byte counts/SHA256/Git-blob identities and the base tree, and applies the target action, one node replacement, four route replacements and one new edge. It verifies all six complete output byte counts and SHA256 values before opening output files.

The output directory must be absent, and every output file uses exclusive creation. Git commands disable optional locking and lazy fetch. No checkout, index, branch, live builder or Lean command is invoked. Optimized Python is rejected so the assertion guards cannot be disabled by `-O`.

I ran the reviewed script once into a new temporary output directory. Every produced file was byte-identical to the already reviewed inactive candidate, not merely structurally equivalent. The Git head, index hash and active blueprint diff were identical before and after. The temporary output was automatically removed.

This validates the exact compact replay package for the pinned baseline `0a653c0cb26c23ed39c1d7769c9c6c0ee3dc737c`. It does not authenticate an arbitrary modified capsule, promote the draft target, update source-audit acceptance or replace the final genuine builder run. The original compiler/type/origin/axiom/provider and contract gates remain unchanged.

Independent replay receipt: `inactive-blueprint-replay-independent.json`, SHA256 `16d59f076d6cba8e54638928353520ec5bc4580556c2ce6cfac04bfd1fb8d27c`. No remaining source-level objection to preserving this exact replay package.
