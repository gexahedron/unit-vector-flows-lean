# Independent review of materializer v2 constants

Result: **PASS for the constant-only source update.** No workflow activation, new mechanism test or v2 run success is asserted.

I read the complete reviewed v1 helper and workflow directly from immutable successful materializer child `96b97f6a5c30c6e2bd5e6ccd6bd4f036f0d3683f`, then compared them with the two proposed local v2 files. Applying exactly the five stated literal replacements produces the complete v2 bytes. Reversing those replacements reproduces the complete v1 bytes.

| Component | Reviewed v1 Git blob | Proposed v2 Git blob |
|---|---|---|
| Helper | 9eac0cea1cfb137a35692b5f83e64a5b53c8e65c | 74c7fb5fc01113364680f24a7822250454c1dd01 |
| Workflow | b1478a56650f5c3ee052b782df32e00367f6610a | 05781d0e47d65f7f47dd862fcc610df2c5bebdd3 |

The helper is 8436 bytes, SHA-256 `e3defbc7ee61606bc4b3cfecb0ac447e2de462077fa9dc6a1befe33b3ecba776`. Its only changes are the owned branch suffix v1 to v2, the packet Git blob and the packet SHA-256.

The workflow is 2373 bytes, SHA-256 `689ff87f83143f8202d5d59c8c0a7943310ad3369a490a4d12ed8400e02af7b7`. Its only changes are the matching branch selector and helper SHA-256. The latter independently matches the complete new helper bytes.

The packet is `6f61e948121e7a12e3d84de2c1d59c15229b8d23`, 74431 bytes, SHA-256 `c88dc2249ee8066cc0ec0e3e63d1925b0f93d376e232bba0a72dcb604cbcc650`. I independently rechecked these identities and its exact base `188fe6093c418124f56034e20da6e59f71b024e6`. Its closed path set remains only `blueprint/atomic/catalogue.json` and `blueprint/evidence/complete-source-audit.json`, producing `7b00344fe637dfd9b0f62f80a06ce81f248010fd` and `9c7c45c8354e79df7dd27545705bfd92f835786e`.

Every control-flow byte outside the five constants is unchanged: same-repository and exact owned-branch guards; exact event-head checkout; packet, helper, input and output hashes; exact parent/base check; closed paths; write-after-complete-verification behavior; exact two-file child commit; and explicit expected-head lease when pushing only the temporary owned branch. Job permissions, checkout pin, token handling and timeout remain unchanged. This does not authorize a main or peer-branch write.

The earlier five-case mechanism tests and successful v1 run remain historical evidence. They were not rerun or relabeled as v2 execution. Full exact differences and identity checks are preserved in JSON review blob `e48746cd50fa9c85c52f0ade1ddf555410fdb6f9`.

The independent current-main preservation review of the packet remains a separate check. This update does not change the packet's supporting-only mathematical scope or introduce a live node.
