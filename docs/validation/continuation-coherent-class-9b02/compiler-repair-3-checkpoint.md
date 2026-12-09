# Third compiler repair on the current shared main

Run 48418250375, attempt 1, checked source
`b06403dfaccaecff953fdc4d4e8246cba2b20832` with the compatible branch
cache. Its complete incremental log reports one error and five style
warnings, after 164.1385 seconds. No fresh owned-root result was produced.

The error comes from passing the function-valued `BraneData.embedding`
projection where the neighborhood-retract theorem requires the existing
structured `SmoothEmbedding`. The repair passes `upperEmbedding edge hR s`
itself. Its underlying map is definitionally the original upper brane map,
and the original range equality is still proved by `rfl`. The five local
instance introductions use the compiler's preferred proof syntax. No
theorem statement, final hypothesis, source import, audit, compiler option
or limit changes.

Repaired Implementation SHA256:
`e36dbb7dc1f870e94a3f3d1597fb3a0bb9f72600b859c7a285941d3556ec3462`.
Fresh compilation and complete independent contract/type/body/origin/axiom
acceptance are still required.

The entire failed provider ZIP 16342830554 is preserved as base64 under
`hosted-48418250375-1/`: 59,058 bytes, SHA256
`45aa1c913e439029f6ac86748d32ec7b278c6f307041b2ca14a97231f76e9b2d`.
The associated review verifies all 20 ZIP members and 19 manifest payloads
against the provider metadata and immutable source. The previous run's
final provider metadata and full job log are also included in this
checkpoint.

This checkpoint incorporates main
`8025fe6e529d1dec536e9371a38b9303426f6a53` as a second parent. Its six
changes concern local cache provisioning and documentation, with no overlap
with the proof's 3,110-module project source closure. Those peer files are
preserved exactly. The new local-build guidance explicitly retains the
existing hosted controller; the scoped workflow is unchanged.

The class-addition action remains Open. Its statement, eight prerequisites,
selected original frames and maps, and frozen blueprint layout remain
unchanged. This is a compiler-repair checkpoint, not proof acceptance.
