# Independent topology15 Lean audit, manifest and material-selector review

Status: PASS for source/control review only; no fresh compiler acceptance is claimed.

## Exact artifacts

- Source inventory: 5559e0f671ba5509280dfcd394787f1f7e916466.
- Lean audit: f1ab8c928d749589a4c34e370a4e4464c7208638.
- Contribution manifest: 2eaa5a2b5f45d2e345f955de52f6409653143719.
- Material metadata: 928eedad88ab8f8985d3cfb911fe93f8def9eb31.
- Independently fetched existing forest audit baseline: 084b21b43e2e46aa9eec42567d56bfadff6f9bb2, from exact aa26f07f0d19d5f2ac0de7a98772a54b0e7180a1.
- Independent checker: c84c520f6631a8335e1537c157402f5d9b63f6ac; final checker review: 688b2c6812b1b7b78ad0fb8571fd0048536c3c4c.
- Independent exact owner source binding: a1bc92780d9c77cf2c40f15bdfcbf7bb70ea4481.

I read all 405 lines of the proposed Lean auditor, the complete manifest and material metadata, and the seven full material source obligations. The 15 implementation blobs were separately fetched and compared byte-for-byte with their inventory source texts.

## Exact owned and public coverage

The 15 direct public imports, 15 direct import-all entries, owners array and manifest roots agree exactly with the inventory. The manifest has exactly one audit, JainFirst.Unconditional.ContinuationLevelClass.ConservationCompactTopologyB88dAudit, giving 16 fresh roots after the protected planner includes it.

The 45 required name/owner/kind triples agree exactly with every inventory public declaration. Their kinds are 39 theorems and six definitions, correctly treating the two Prop abbreviations as Lean definitions. All six material public names agree with the inventory.

The auditor rejects duplicate/missing owners, owners without direct public and import-all visibility, unexpected direct owned-namespace imports, duplicate required heads, wrong actual origins/kinds, missing exports, and private required-public heads. Each public type is checked for free/metavariables/loose bound variables and printed with proof terms and binder types. Finite-budget omissions are rejected.

## Private and material selectors

All 14 authored private source-name/owner/kind triples exactly match the inventory: 13 theorems and one definition. The auditor resolves each from the actual full environment using privateToUserName plus the actual module index. It requires exactly one match, verifies isPrivateName and the exact kind, and rejects an open elaborated type. It never fixes a numeric private prefix.

The private material selector is precisely CompactForestLevelReadback.sameFullPaths from CompactOriginalMatchedLevelClocks. It must also occur as a private definition in the authored private-type inventory.

The six public bodies are printed during required-public processing. The private body is resolved independently by logical source name and actual owner. All seven must be definitions with closed values. Bodies are pretty-printed with deep terms, proof terms, all binder/let types and a high rendering budget; any remaining omission marker rejects. Duplicate actual material names and incomplete seven-body coverage reject.

Public body records include actual name, owner, public category, private flag, exact type fingerprint, full body and body fingerprint. The private record additionally carries its exact logical source_name and named_private category. These tags and both fingerprints are required by the final independent checker and cross-bound to AXIOMS; public definitions also cross-bind PUBLIC.

The material metadata agrees exactly with all six public names, one private definition, fourteen private type obligations and the seven source header/body/owner bindings. Its anonymous-instance and generated-state selector lists are empty, which matches this stage's absence of declared structures or instances. This removes no applicable source obligation. Imported forest-state members remain separately accepted prerequisites.

## Exhaustive actual origins and axioms

The full tail from the allowed-axiom declaration through TOTAL is mechanically byte-identical to the current forest baseline after changing only the stage marker. It enumerates every actual constant by actual module index, without a name-prefix filter, and rejects an empty owner or duplicate actual declaration.

Each declaration receives recursive collectAxioms analysis. Only propext, Classical.choice and Quot.sound are allowed. Every actual type is closed and completely rendered; all private/generated definitions and theorems remain included. Exported/private flags are reported independently, including their possible overlap. Per-owner and global counts and recursive-axiom unions are printed.

The independent checker recomputes these counts/unions, requires all authored private rows even if summaries are altered, retains every extra exported actual-origin row for semantic review, and requires all seven material bodies. It preserves all numeric tokens as strings, so no UInt64 fingerprint is rounded.

## Evidence and limits

Mechanical comparisons pass for all owner/public/private arrays, manifest roots/audit, public material selectors, material metadata, and the complete actual-origin tail. The synthetic independent checker suite passes five admissible variants and rejects 109 corruptions. Those are control tests, not execution of the Lean auditor.

The primary JavaScript validator was not yet supplied at this receipt and is outside this particular review. Its later review/cross-fixture checks must bind its exact blob. No branch, workflow, proof source, inventory, or action status was changed here. Fresh successful execution and full compiled-type/body semantic acceptance remain outstanding.
