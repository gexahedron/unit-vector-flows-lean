# First consolidated hosted compiler result

Source: `45a4f693bb4f4fbaa43fffe2c6ad87969d58892d`.
Run: [48405221761, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48405221761).
Job: `148665497886`.

The authenticated baseline restore, package restoration and swap setup all
succeeded. The canonical incremental dependency build then reached the owned
`ContinuationCoherentClass.Implementation` source and failed with Lean
elaboration errors after 127.9968 seconds. The first diagnostic is a dependent
rewrite failure at source line 275. The complete compiler log is retained as
`incremental.log`; it reaches the configured 100-error limit and contains four
namespace warnings. No fresh Implementation or Audit check was reached, and
there are no accepted owned output facets.

The independent review rechecks provider run/attempt/source metadata, the
4,899,320-byte evidence ZIP's SHA256
`b6dcfe89ac5c77fdc4fd2002669cdd60c040bffc240dfd8961bb7f65f8197cae`,
all 28 ZIP members, the 27 manifest payload files, and every frozen source
file against its immutable Git object. Bootstrap provenance matches the
existing pinned main checkpoint and exact compiler/configuration identity.
`independent-review.json` records the checks and their limits.

The hosted worker saved its successful dependency progress under:

```
lean-v1-46bc52e7df9951794fac271d46a5013a-coherent9b02-45a4f693bb4f4fbaa43fffe2c6ad87969d58892d-1
```

It also uploaded portable checkpoint artifact `16337392198`, with ZIP size
3,600,261,026 bytes and SHA256
`83ead169b55627681f0e73d5cd3f9436c8d8f414fb76860c95f103ddd3473915`.
The provider metadata and complete job log are retained here. This portable
checkpoint was not downloaded again locally.

A push correcting the owned source will trigger the same scoped workflow.
Its existing restore prefix selects compatible saved progress; native Lake
hashes still determine which dependencies may be reused. Both complete owned
roots must pass the unchanged fresh gates and independent mathematical
acceptance before any blueprint status change. No workflow change or weaker
proof gate is required for the rerun.
