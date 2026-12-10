# Complete proof integration with pinned main 74df9e63

The source integration candidate is `51257069396f53d59ad2b9421c89b15051f3805f`, tree `95fa8ee668acd1c0973c729824af9837f9537f84`, on `codex/23c584-parameter-fredholm-integration-74df9e63`.

Its ordered parents are exactly:

1. Repaired compact source `56a34c6ab1c99bc229bbcf3b3cd879966e283712`.
2. Pinned main `74df9e63a064544001f77276fa7ed9d31d4d10c4`.
3. Previous dedicated validation workflow `677a9aed8b042da1d80f723ba222b1a40999d3b9`.

The third parent provides the required ancestry for a later non-force advance. The candidate itself omits the dedicated validation workflow, so a future workflow commit can have this proof source as its sole parent and differ by exactly that one file. No trigger branch was changed and no validation was launched.

## Complete inventory and preservation

The exact merge base is `188fe6093c418124f56034e20da6e59f71b024e6`. The compare endpoint returned only 300 file rows; those rows were not used. Complete nonrecursive Git-tree reads, pruning only identical subtree hashes, established **61 owned changes** from the merge base to source 56 and **540 main changes**. All 57 main Lean changes are additions. No existing main Lean file was modified in that interval.

The candidate tree starts from the exact pinned main tree and overlays only the complete 61-path owned delta. An independent traversal of the resulting candidate against main confirms **60 additions and one modification**, exactly matching that delta, with no deletions or conflicts. The only modified existing file is `JainFirst/Unconditional/RelativeIdentityRegularity/SelectedIdentityAdoption.lean`. All other main entries, including complete blueprint pages, frozen data, manuscript and peer evidence, are preserved by their exact Git object identities.

The complete owned/candidate delta is stored in `owned-delta-and-candidate-main-delta.json`. All 540 main changes are retained in six numbered parts, without a truncated compare dependency.

## Source and contract checks

All **49 guarded source/configuration/controller/manifest blobs** match source 56 and the candidate. The compact limit repair is blob `14a433e6ca6de28cef95bfa001496dbc176c935d`. The contribution manifest remains blob `cf672484707b41cd82f78868f86f54b9fb2ff37b`, with 36 implementation roots and six audits.

The global workflow remains blob `e0b977163e7c0807ed16a601cce58e8fb57b4c06`. The dedicated `relative-parameter-fredholm-validation-23c584.yml` is absent from both pinned main and this candidate; every other main workflow is retained.

The current main milestone file is blob `cfa379d3871ec0242ee1552e99ef2734a9b7dbf9`. Its complete Fredholm target record is identical to the already reviewed c692 record and remains open. This integration changes no owned public theorem source or target contract.

## Remaining work

This candidate deliberately preserves source 56 exactly. The later raw unused-instance repair `d47fa5cf06b6384a15da81ac7b01eb14d7d80888` and the builder's pending compact-operator repair are separate and must be integrated before the next gate as appropriate. This report does not accept a build, resolve those later diagnostics, promote an action, or authorize execution of the old source-bound evidence request. A new exact-source fresh validation remains required.
