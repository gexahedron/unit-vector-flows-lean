# Current-main compatibility: 3743428f to 30dfdad5

Date: 2026-12-10. Source/provenance review by claims_review; this agent authored some phase source and verifier support. This is not non-author mathematical or original-artifact acceptance.

## Exact result

Actual main was read as `30dfdad5fc88cc08436c3f1e4a98f24134aad287`, tree `65bda146a4fd8e5666d6aa2faf46ec8d3a7a39de`. The previous reviewed main is `3743428f6731f92240cbec759b8eb67904d9543e`, tree `38b8a7d17c2cb10007e1eeb6680499d13255203a`. Both commit/tree bindings were fetched directly.

An independent recursive comparison of changed existing Git trees found **17 changed ancestor trees, 4,713 unchanged frontier entries (4,514 blobs and 199 whole subtrees), seven existing modified files, and ten added frontier entries**. There are no deletions, mode changes, or type changes. The truncated GitHub compare file list was not used.

No existing Lean source, import text, common gate, existing workflow, configuration, manuscript, or AGENTS.md changed. The ten primary-only landing destinations all remain absent. These facts reproduce the parent's independent counts without trusting its traversal.

## Seven existing modifications

| Path | Old blob | New blob |
| --- | --- | --- |
| `blueprint/README.md` | `764dcb7149e9c66ddd7d59689d1fde3a6fbad85d` | `33935ba612c08d4f61817e82e87059414e3b696c` |
| `blueprint/dependency_graph.svg` | `4d64953c7af66611b422f844f8a8b53febcae21c` | `16ff990324cec905b736a7a17af2e0cd6c7d2343` |
| `blueprint/index.html` | `257da16829a9702d5f73505c06eb4c4c2390bc2e` | `9e54e5162d7615c125aa3029229975e7bda1c8e4` |
| `blueprint/milestones.json` | `4c6af9c74697a6aed7727ec7ad8cf96edaa749cc` | `860c33d3fe2fed48e4fc9ecb5a6188c68a306a2c` |
| `blueprint/atomic/catalogue.json` | `b2b048675e4371c3d030bebd7158f16c3c4f7738` | `48640f1b21c4294b7040a8ff0f04613887858f7b` |
| `blueprint/atomic/manifest.json` | `ec74d88fb809b543c9c267d9b0ec18fa5c8aa0be` | `a5638e8862e9381387563113992bbf42113bea8b` |
| `blueprint/evidence/complete-source-audit.json` | `72e7692098bb1a38484dba4cd11d745c3337118f` | `17b4c0985d6fddfa8548c3883c1d130b09cf6d1c` |

The blueprint builder is unchanged at `ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7`. The README policy delta is handled by the separate status-policy review; this report does not repeat that review or peer mathematics.

## Ten added frontier entries

| Path | Kind | Git object |
| --- | --- | --- |
| `.github/workflows/continuation-limit-uniqueness-268b.yml` | blob | `666a7d8ef07ca85b35ec6e2ea17f33a13d9765d9` |
| `.github/workflows/continuation-limit-uniqueness-publish-268b.yml` | blob | `c584155a19aa786a963f549c61d0d724b84595f8` |
| `JainFirst/Pairwise/MixedStageCompatibleCoreSpatialReadback.lean` | blob | `e438d31f7b4ae5396534347be2f85eb345bf4c34` |
| `JainFirst/Unconditional/ContinuationLimitUniqueness` | tree | `ae749b5595074ec7025297b1fa756264fa9de8a1` |
| `docs/validation/continuation-limit-uniqueness-268b` | tree | `86d5dd017829212d69ea4d5516a1a55d63b5275d` |
| `tools/lean/continuation_limit_uniqueness_audit_268b.py` | blob | `dc3a8dd1e9d2a4db782305562115fa4870c9c127` |
| `tools/lean/continuation_limit_uniqueness_publish_268b.py` | blob | `7b2ce9eaa96b8f97adc03229ea7a3c00ff877add` |
| `tools/lean/continuation_limit_uniqueness_recover_268b.py` | blob | `3afd626d74a56604f3caa9f57237693f07ca54d7` |
| `blueprint/atomic/history/continuation-limit-uniqueness-268b-before.json` | blob | `bca71bfe011f17d7c9f1bba977f0077d054be135` |
| `ci/lean/contributions/continuation-limit-uniqueness-20261209-268b.json` | blob | `2581595c9ffc292b436d655d4838cf3ec469dc6e` |

The two added trees are preserved as complete Git objects. Their internal peer proofs/evidence were not re-reviewed here. All these normal peer additions must survive the eventual primary-only landing.

## Original phase and equation records

The complete phase and equation objects are exactly equal from old main to new main in **both** `blueprint/atomic/catalogue.json` and `blueprint/milestones.json`. Equality compares every field using `JSON.stringify` of the original parsed object with its original key insertion order; neither a field subset nor a status-only comparison is used. Both actions remain **Open**. Only the separate `continuation-maps--breaking-limit-uniqueness` node changes in those node arrays.

Auxiliary canonical comparison digests are:

| Action | SHA256 |
| --- | --- |
| `continuation-maps--breaking-phase-slice` | `a907a1ff0683e74b082be337ddba7db2815eeaac760d11f3cdfecb4ec66d930f` |
| `continuation-maps--breaking-equation-continuity` | `136a1a1ac76b872332c64114533dbc59775827ff94a837302248c80de80a7850` |

Their encoding is explicitly **UTF-8 of compact `JSON.stringify` with object keys recursively sorted lexicographically, arrays retaining order, no indentation, and no trailing newline**. They do not replace the earlier `40749b30...` / `2c2e07a1...` hashes made with another byte convention. Exact full-object equality is the operative preservation result.

The shared coordination blob remains `3d87033311e42fa675f263decc385e0890e65741`. The manuscript tree remains `85edb565b6aaf3b0ab24785e317ec7f807007a30`; AGENTS remains `e3eea0585ed8d7980872d63438d6e1a58bc98fac`. The JSON companion records these and the exact unchanged common gate/configuration blobs.

## Landing consequence and limits

No existing-main source input of the previously established producer closure changes across these main pins: the additions neither replace existing module paths nor alter existing imports. This is a source preservation inference, not a rerun of the graph, compiler, or original-artifact verifier.

Preview `72b85d53a17a6a6d993115bf1e163f7e8b2b2ccc` remains a historical preview on main374. No new preview was made. After artifact acceptance, the final primary-only graft must bind the final reviewed source and evidence to then-current main and preserve all peer additions and current blueprint records. The current evidence context supplied by the parent is `42e678da5b9da805a652c40812d89573a9e6e512`.

Only this report is saved on the owned helper. No main, primary, integration, or preview ref; peer source; action/claim status; workflow; compiler; artifact; or cache was changed by this review.
