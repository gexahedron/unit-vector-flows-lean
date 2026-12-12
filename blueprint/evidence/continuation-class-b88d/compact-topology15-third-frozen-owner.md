# Compact third-run frozen payload readback repair

Status: source candidate; compiler acceptance remains pending.

Source path: JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalFrozenClassReadback.lean.
Executed blob: 04dd250c6ff4b82cb693c7070d68a9f831c6c828.
Candidate: d0e40f6fe81ed0238bd79b7f5f859635c94f85b6.
Exact machine report: d1ad26cb13d8b3d405a42abbccc5b4209f90403d.

I read the complete actual compact2 packet 12be4af0e5de72e1c3590d8801b70aa5aebee0a9, including the full failed-owner block at raw lines 2529–2548. It binds cdd2c1a5e4fac25cbba7b12740566a7185c1bacd, run 48856849130/job 150236818559, attempt 1, and complete raw SHA256 9c64d0357c6e25c08b9c571ffae43bd6d852bc7f27005da32622d627f37055a7. The sole primary Frozen error is the application at source85:74: the existing X.payload_exact has the actual entire-family HEq, while the helper application still expects unresolved payload metavariables. Strict and fresh audit phases were not reached.

## Exact repair and original meaning

At the existing private-helper call, supply only:
`(data := fun j : W.Site ↦ W.datum j.1)`
and
`(site := fun j : W.Site ↦ j.2.val)`.

The same X.root_exact remains the root-function equality. The two arguments remain exactly X.trees.forest.bubble and the whole dependent family of original terminal payloads. The proof of their equality remains exactly X.payload_exact, followed by the same index i.

The private helper first transports the root function by its equality and then applies eq_of_heq and evaluation to the entire indexed family. The candidate does not replace the full payload correspondence with a root-name comparison or introduce a new equality premise. It explicitly fixes the two higher-order families used by that unchanged helper.

Primary CompactBubbleAllSiteExtraction.lean blob c4576d7722bea16608b7243b91a9d577f17dbece defines the chosen trimmed packing with these literal datum/site families and stores both root_exact and the full payload_exact. I also fetched and read CompactBubbleForest.lean at the exact cdd2 source: computed Git blob c39ebff5e2afb25a838c9a797dc053c58e13e3f0. Its roots definition has the literal fields W.datum j.1, j.2.val, L₀, L₁ and W.filled j.1 j.2.val. Thus the explicit families agree with both actual sides of the retained HEq; no different datum, point, payload, forest, or selector is introduced.

## Preservation and hashes

Exactly one two-line call region becomes three lines. Reversing that replacement restores the entire executed source byte for byte. All three complete public headers, both full private theorem declarations, the two other public proof declarations, imports, variables, options, heartbeats, axiom-print strings and every other byte remain exact. This owner has no material definition bodies. The changed theorem remains at79; the following sum theorem and axiom prints move by one line.

Old source: 4,596 UTF-8 bytes /4,454 UTF-16 units /100 physical lines, SHA256 80831140b76f12772273e94c47bd381e1d36151483ca54019ab732d04c6fe96e.
Candidate: 4,678 UTF-8 bytes /4,532 UTF-16 units /101 physical lines, SHA256 87b64f469b301a9ccd967d2e168627161290ab0e657142bc9ffddc85ab617c14.

The machine report binds all complete headers and private declaration hashes against the exact effective topology inventory 9c61e77648a075a35b3c55ac36175e060244c426ac173558d0167b040d50331e. Source and report were saved and fetched back exactly. Scope remains15 owners/45 public/7 material/14 mandatory private/16 fresh roots. No ref, workflow, live inventory, activation or action status was changed.
