# Forest a349 matched-level clock repair

Source-only candidate: `772f67b4bc185dce1a3c24f863c8cca2c05be261` for `JainFirst/Unconditional/ContinuationLevelClass/OriginalMatchedLevelClocks.lean`.
Executed source: `ee4c8e6d5f78fb4b1b187a08a9ed5157c454aab6` at commit `a3492f0be0d14dac68662aea4504881d12eef43b`.
Complete primary diagnostics: `8027ceaf02e696bdd6075361fa228a7465764601`; canonical raw manifest: `57e0239447b2e86adc43b06b763200495d6f2ce0`.
Exact delta and source checks: `deb80507c08c486adc789504245f1f0dd189694a`.

The completed normal build reported five proof sites: the continuity identity at line140 and the dependent map/lower-track projection goals at lines242,244,258,261. No fresh phase or forest audit ran. The candidate changes three bounded proof regions only.

The continuity proof now uses the pinned Mathlib `continuous_id'`, whose literal type is continuity of the lambda identity. This directly matches the displayed target; the original `continuous_id` had the opaque/reducibility-sensitive `id` expression. The pinned primary source explicitly distinguishes these two forms.

For each central/escaping case of the map and lower-track theorems, the proof first unfolds the existing dependent piece and explicitly rewrites its whole conditional with `dite_eq_left hj` or `dite_eq_right hj`. Only then does the existing readback simplification inspect the selected Sigma projection. The original conditional, all eight ContinuationStrip fields, the central/escaping strip maps, data, tracks, endpoints, payload and selected sequence remain unchanged. The predicate and branch proof are the original `hj` from the existing case split.

Full-file forward/reverse replacement equality is checked. All10 authored headers (7public/3private), all4 full public/private definition source blocks, imports, options and axiom-print commands are byte-identical. The candidate contains 13942 UTF-8 bytes; SHA256 `8dc785ca0a408c2a1d83d5af07bb0c447fb61c53526b04dca9140d31b5af2758`. No heartbeat increase, diagnostic suppression, premise change, branch mutation or control change is included.

This is a source-level repair proposal. Its runtime/compiler outcome remains pending, and it does not grant forest acceptance.
