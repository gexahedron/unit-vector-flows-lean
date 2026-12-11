# Independent owned transport code review

Reviewed on 2026-12-09 by `/root/ownership_audit`.

**Verdict: accepted for the planned isolated-branch activation.** The helper
transports already accepted bytes; it does not establish mathematical
acceptance or change the proof-evidence requirements.

| Reviewed input | SHA-256 |
| --- | --- |
| `tools/lean/disc_preglue_closeness_transport_4b50.py` | `14dfa495b8300ded6b38dbc10df029801fc010bb6735591d3e5c103981edd7ae` |
| `.github/workflows/disc-preglue-closeness-publish-4b50.yml` | `7eef5bea8915c62b0daa2476a21f4b97ff2fe567f5c42338455d00d97ce92a6c` |
| Publication transport index | `5f1c8e5745653872408acbeb89108ccf95cf889fe2e06858fa45c31dcb874430` |
| Publication XZ archive | `fa31e47a9e2a0d2e1d5176e386c7a4a48dbfcb4dd30c143e3efce57800595634` |

The entire helper and workflow were inspected. Python source parsing passed.
The independent payload review separately establishes exact correspondence
between the archive's six members and the accepted local publication.

## Checked execution boundaries

- The workflow triggers on the fixed contribution branch and transport paths.
  Only its publication job receives `contents: write`. The helper checks the
  repository, push event, full branch ref, event head, checked-out HEAD and
  executing workflow identity. It checks a clean checkout and the repository
  remote. There are no main-branch or merge operations.
- The activation is based on tested seed
  `06100d8911f3b65b1de1cb51e262a25080c892d8`, whose parents include the pinned
  main base and proof head. The planned direct activation parent makes the
  workflow's fetch depth four sufficient. Changes from that seed are restricted
  to this helper, this workflow and the owned validation directory; other source
  and control files cannot change during activation.
- Index, ordered parts, complete archive and every output are hash-bound.
  Decompression has explicit memory and output limits. Only six exact regular
  archive members are accepted; links, unexpected members and duplicate members
  are rejected. The helper writes individual verified bodies rather than using
  unrestricted archive extraction, and rejects linked destination paths.
- Each existing destination must equal its exact main-base and tested-seed Git
  blob; the new publication report must be absent. The accepted report binds all
  2,531 project sources, original blueprint inputs, controls, publisher,
  verification, mathematical review and independent acceptance. Those bytes are
  checked against the actual tracked checkout before writing.
- Staging is limited to the five reviewed blueprint outputs and the publication
  report. The resulting complete Git tree must differ at exactly those six
  paths, each with its exact reviewed Git blob and regular-file mode. No
  unstaged changes may remain. Commit hooks are disabled for construction, and
  the new commit must have exactly the activation head as parent and the checked
  proposed tree.
- Before writing, the remote branch must still name the activation head. The
  normal, non-force push uses one explicit destination ref, disables tag
  following, and installs a pre-push check requiring exactly that ref, the
  reviewed new commit and the advertised old activation head. A changed branch
  is rejected instead of overwritten.

No Lean process, metadata builder or acceptance generator runs in this
workflow. Its output paths do not retrigger its transport path filter. This
review did not execute a commit or push, and did not edit the reviewed helper,
workflow, mathematical sources, bound reviews or acceptance records. Actual
transport success remains subject to the hosted execution and subsequent
remote-tree verification by the root agent.
