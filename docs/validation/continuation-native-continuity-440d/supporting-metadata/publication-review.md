# Independent review: bounded native blueprint materializer

Result: PASS for the exact filled helper, workflow and packet below. This review approves the bounded publication mechanism and its input binding; it does not claim that the hosted materializer has already executed.

## Exact reviewed inputs

| Input | Git object identity | UTF-8 bytes | SHA256 |
|---|---|---:|---|
| Helper | 9eac0cea1cfb137a35692b5f83e64a5b53c8e65c | 8436 | f515b392302d0e673a57c3febae74cd30c184c8884d9d157817f62f388c62f7b |
| Workflow | b1478a56650f5c3ee052b782df32e00367f6610a | 2373 | 79b489dacaf75563a2d64b258b15da51249aeabedb30f22d24769cb47075c124 |
| Packet | 25be454bdda413a52bbd3050f0a92fc3177087b5 | 74444 | 9c17b67dc7ec2ba92671b83c6ed6bf949501e17abc52f9d35f60a159695bb944 |

The packet was fetched from its immutable Git object and independently rehashed. Its base is d1cf2d300aa274b477404feb7015d54a418ae919. Duplicate packet keys are rejected.

Only these two output paths are permitted:

| Path | Required original Git blob | Required output Git blob | Output bytes |
|---|---|---|---:|
| blueprint/atomic/catalogue.json | dba9200f29b3af3188183d924ecddd7639dc5f75 | 74c0a0f84063a6a19432bc8ba4fd01be6b982e73 | 3256423 |
| blueprint/evidence/complete-source-audit.json | 047c14f5fb6523d8d8b9f01aa5cc69e50c93cbe4 | 5b4c8d26b748e5f612190aeef11277b4ec4b0d2c | 4420812 |

I independently queried both directories at the exact packet base. The provider's original blob IDs and sizes match the packet: 3221400 bytes for the catalogue and 4388199 bytes for the source audit. The required output SHA256 values are respectively 0c32c39ecc82eda6c09ba57df0b3e560b9fdc49c23b1c3293975e61fcfa2e203 and 2787db8c0c8dbfca5bc7ceed8814f63287d9d404fd2f28b6fb04dd650ce789a5.

These are the coordinator's supporting-only output identities. The materializer has no output path for milestones, active contracts, decisions, HTML, SVG, frozen layout or other geometry. It does not restore the pruned live node. Final blueprint integration is to use the produced two blobs, not the temporary workflow/helper/preparation files.

## Exact change from the reviewed inert draft

For the helper, reversing only HELPER_PATH, PACKET_GIT_BLOB, PACKET_SHA256 and the literal EXPECTED_PATHS set reproduces every byte of the 8292-byte draft with SHA256 d767801ddf79ee01bfdc138bad6f081386c216c1acb8b77789b85c7bf0813f9e.

For the workflow, reversing its three helper-path occurrences and the filled helper SHA reproduces every byte of the 2200-byte draft with SHA256 da67fd2ee5c779f97ff2d306786fbd3d11e438414ac14a75b237dfa8435bcab7.

The helper now lives at docs/validation/continuation-native-continuity-440d/blueprint-materialization/materialize.py. This removes the draft's otherwise unnecessary match against the shared Lean CI tools/lean/** path filter. The preparation still consists of exactly three additions.

## Event, checkout and ancestry controls

The workflow accepts pull-request events only for the named repository, a same-repository head, the exact owned temporary branch codex/native-blueprint-materialize-440d-v1 and base branch main. It pins actions/checkout to 11d5960a326750d5838078e36cf38b85af677262 and checks out the event head explicitly, with depth two and the closed sparse file set.

Only the materializer job receives contents:write. The workflow verifies the helper's complete SHA256 before invoking it. There is no personal-token input, secret-printing command or artifact upload of the credential-bearing checkout.

The helper independently checks the event, repository, head repository, exact branch and 40-digit event head. HEAD must equal that head, and the checkout must be clean. Both the configured origin and resolved push URL must be the exact repository HTTPS URL, with optional .git.

The preparation head must have exactly one parent, equal to the packet base. Its entire difference from that parent must be the three added preparation paths: the helper, workflow and packet. The output files must remain unchanged in that preparation. Any divergent checkout, ancestry, path set or packet pin fails before output modification.

## Byte and UTF-16 controls

The raw packet is bounded by 100000 bytes and checked by both its Git object hash and SHA256 before parsing. Its file list must have exactly the two members of the literal whitelist. Both originals must be regular tracked 100644 files with no symlink parent.

For each target, the helper verifies the base and preparation-head Git blobs, complete original size, SHA256 and Git hash. It then verifies every splice preimage and the complete result's size, SHA256 and Git hash. All of those checks for both targets finish before either target file is written.

The UTF-16 implementation is correct for valid UTF-8 scalar text: explicit UTF-16LE produces JavaScript-compatible code-unit offsets, multiplication by two selects byte positions, and strict decoding rejects intervals that split a surrogate pair. The replacement and final round trip are strict. Original line endings, Unicode scalar sequences and byte contents outside the selected intervals are preserved; the full result hash detects any discrepancy. The large target JSON files are not parsed or numerically reserialized, so their numeric tokens are retained as text.

I inspected the six packet intervals and replacements: four catalogue edits and two source-audit edits, with integral ordered non-overlapping offsets and valid replacement encoding. Their exact source-byte interval and output hashes are also enforced by the helper when it runs.

## Commit and remote-write controls

The helper stages only the two whitelisted paths and requires exactly two modified staged paths, no unstaged modifications and no unexpected working-tree entries. The committed child must have the preparation head as its sole parent, the exact two-path modification set and the required output Git blobs.

The push target is the hard-coded temporary branch. Before pushing, the remote must still equal the event head. The explicit force-with-lease argument binds that exact old ref value; the independently checked direct-child ancestry makes the intended update a fast-forward. A post-push lookup must equal the produced child. No main or peer ref is selected by packet data or event-supplied shell text.

Failures during preflight, local writes or local commit do not publish a partial two-file result: the push is reached only after the complete commit/path/blob checks. A moved remote is refused rather than overwritten.

## Recorded final-code fixture evidence

I inspected the existing fixture source and its already recorded final execution output; I did not add another test run. The fixture source is 6520 bytes, SHA256 86eabfb3e6f07321400061c66681771a4d2ed2820013715ba5536e867ac220b8. The final stdout is 787 bytes, SHA256 2227d23f85dfff96e589400462848b320230179494094f16f1aab43a93d248d9, and explicitly binds final helper SHA256 f515b392302d0e673a57c3febae74cd30c184c8884d9d157817f62f388c62f7b.

All five cases passed: successful publication, wrong output bytes, wrong branch, moved remote and split surrogate. The positive case contains astral characters both before an edit and inside an edited/replacement region. Actual commits, diffs, ancestry and lease/push operations use a local bare repository; only the two destination-discovery reads are mocked. All external network push counts are zero.

No concrete remaining mechanism defect was found. No new gate, Lean build, external push, branch mutation or activation was performed by this review.
