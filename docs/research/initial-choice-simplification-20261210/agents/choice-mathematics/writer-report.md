# Initial-choice packet writer handoff

The **PLAN-ONLY** packet is ready. It has **761 nodes, 2,038 arrows: 618 Formalized, 134 Open, 9 Conditional**, exactly as the independent full-choice record review. It is not authorized for canonical application while PR162's final review and merge remain pending.

The generator uses immutable graph baseline 5248247e1a24878df4f141b0153b37a42d0ecb72 and pins full-choice-ledger-review.json to SHA256 4a8a3a2ff2e8d1ecf4cf57acfbf0f600bb14a425fc9cb856c21ec09f96de4bbf. The four proposed active records and retired original are used verbatim. It asserts every other active record unchanged, identical surviving ancestors, complete target closure and acyclicity.

The critical branch's positive datum-independent cap remains in external beta=min(originalBeta,kappaCritical) before the same sole packet call. The same F/aL/rate/delta/local-system/gap/hAcc/hOff/P/Qbase are retained. No producer-dependency edge, new action or new Open obligation is introduced.

All 761 surviving frozen node objects and 2035 retained edge objects are exact. Three new shortcut edges use the existing reconstruction helper loaded from pinned Git, with no relayout. Panel membership only removes the retired selector. The new history deep-copies all five original nodes, decisions, references and source reviews; no mutable review aliases are retained.

The original D032 acceptance.json is byte-pinned, asserted unchanged and omitted from output. Existing source-audit key order is preserved. New source-head bindings use exact current-base Git blobs, or the reviewed author pin for missing PR162 sources in plan mode, with every reviewed hash checked. Existing source hashes cannot be replaced with different bytes.

Final-mode gates are explicit:
1. Supply --base with the exact future merged-main commit; its graph bytes must still equal the baseline.
2. That base must contain the accepted PR185 receipt with its 32 independent checks and exact source bindings.
3. All six PR162 owned source blobs must be present in that base and match the reviewed author bytes.
4. Supply --pr162-review and --pr162-review-sha256. The exact final independent review must have artifact_pass=true, every recorded check PASS, no fatal entry and the pinned author head.
5. Root retains the final application decision. The script has no canonical apply mode.

The positive plan run passed. A final-mode check without the explicit PR162 final review/hash was rejected before emitting any final packet. No Lean/build/cache/model/subagent activity or canonical edit occurred.

Generated artifacts remain entirely inside this agent's own directory:
- prepare_choice_packet.py
- packet-choice/ (11 proposed metadata/layout/history files)
- migration-ledger.json
- migration-source-bindings.json

After PR162 PASS and merge, root can regenerate there with:
python3 prepare_choice_packet.py --repo <checkout> --base <exact-merged-main> --pr162-review <final-review.json> --pr162-review-sha256 <exact-sha>

Script SHA256: 4ea1d5adcb106b525e3937f1ea847bce353176e2da19215757222f76d8e16bc3
Plan ledger SHA256: b9830448d1721b51452568981fa9c196ec3e7a81b96430270063ba694bbd3f19
Plan source-bindings SHA256: b1a5ddc1dd392cd6f97fb4de4ae62d50a05c62de46fa67d70672482231508e34
Plan milestones SHA256: 9fbe01040ecb9df4abf39065684a7da9f7c18a20ae69b58492995d1574e761ea
Plan source-audit SHA256: 1ada99c222ddb77dce1a2ffce41280b231e133b868c00c8888f94bb168a83c22
