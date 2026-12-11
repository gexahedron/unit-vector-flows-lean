# Preventive compact completed-level proof readiness

## Finding and exact scope

The held compact `CompactOriginalCompleteLevelReadback` contains exact counterparts of two errors emitted by the tenth **moving forest** build. This candidate repairs only those two proof expressions. The moving puncture-representation mismatch has no matching compact representation and is deliberately left unchanged.

This is **preventive source readiness**, not a compact compiler result. Topology remains held; no inventory, branch, workflow, launcher, status or acceptance record is changed.

- Held checkpoint: `3adbb17c0917801ce02330e87c06563427df418b`, tree `35f06d1855c7175b3eeb05da41e74be063917195`.
- Old source: `46a50e1c15ca4a20e3529f30b5127a18a5ffe93a`, SHA256 `e9038145ddf4d0e6f509403732569064a2fa8bfa01c87a7d8105b13bbac696e5`.
- Candidate: `1613d892827f82327967acb92c0c25269307fb57`, SHA256 `8a054de94c97bc1a77efc7366126bc2fdc341d9a80e32a7a8457486c3059e88a`.
- Size: 14,999 → 15,065 UTF-8 bytes; 14,639 → 14,699 UTF-16 code units; 303 → 304 physical lines.
- Complete machine change/header/private-region record: `5987ddae983b7aab104f081bf3a42cb4835457bd`, SHA256 `5983bdbc470b516dd9653338cb823bf0f74a22a55922df0a419c1fd9020a5da0`.

## Actual diagnostic evidence and the two changes

The complete actual packet is `27cfa777ad57635a4370400be1fdac704689b056`, from source `ab032605500ac96953a5298c1623e024cde9fcb9`, run `48829111173`, job `150138350045`. Its full raw SHA256 is `cb05fe4175b015cb43111d7e6bf0e120cae54e598f01a2d44161f33bcec3c902`. The moving CompleteLevel owner block is raw lines 2423–2470, executed blob `3b376bb4fc005047de0058327c5fc5487f837dff`.

1. Moving error 204 leaves an **applied** composite original level centre after simplification. Compact old line 164 has the same proof expression. The candidate adds only `Function.comp_apply` to that existing pointwise `hw` simplification. This unfolds the same selected index; no centre, clock, radius or estimate changes.
2. Moving error 207 rejects an untyped tactic expression used as the receiver of `.trans`. Compact old lines 165–166 are identical in form. The candidate first declares `hxnorm : |x.1| ≤ ‖x‖`, proves it with the existing norm projection simplification, and then uses `hxnorm.trans (hBound x hx)`. The bound and transitivity argument are unchanged.

These are the same two replacements in moving candidate `80a6e6b7a975dc4c933af91fe697c3095fdfefd6`, bound by owner `4dfd492f3d80d9c3eab53f30223c1f1633029b52` and machine `275a76c917bdc6ef374a9e33f4b39343635fa262`. This reference does not assert that either candidate has compiled.

The defining primary sources were read directly: pinned Lean `src/Init/Core.lean`, blob `8e32158627177a2fa009755be2dd46b2e75f5319`, line 68 gives the reflexive `Function.comp_apply` equality; pinned mathlib `Mathlib/Analysis/Normed/Group/Constructions.lean`, blob `ef3202d5e9160cb5153440bfe02c93b6eba36bbb`, lines 250–259 give the product norm and typed `norm_fst_le` inequality. Exact repository refs and full source hashes are in the machine record.

## Why the third moving error is not propagated

Moving error 261 concerns `orderedRootPunctures` versus the separately named moving `A.punctures`. Compact `CompactBubbleForest.lean`, blob `c39ebff5e2afb25a838c9a797dc053c58e13e3f0`, lines 40–41 defines the site type as `CompactOrderedRootSite W.punctures`. The defining `CompactBubbleRootPackingOrdered.lean`, blob `3ba0982c8f6c9e15348dd26f495a45080ba3787b`, lines 33–34 defines that type as the dependent sum of the supplied finite sets. Thus the compact root's property already states membership in the same `W.punctures` appearing in its goal. Compact forest-level primary `4673b8327eb9bf78dd0f2eac5c831f5a085d143c` confirms that family.

The existing `simpa only [hLevel] using (A.payload.root k).2.property` and its entire proof region remain byte-identical. No unnecessary puncture unfolding is added.

## Exact preservation and limits

The candidate is exactly the two recorded forward substitutions, and their unique reverse substitutions recover the entire old file. All six complete public theorem headers and all four complete private theorem declarations are byte-identical. This owner has no material data declaration; the topology's seven material bodies and existing 15/45/7/14/16 obligations are unaffected.

All imports, options, enclosing variables, notations, namespace boundaries and six axiom-print commands are unchanged. The original selected family, filled maps, forest, finite punctures, full cut supports and all quantifiers are retained. Four later public line positions and one private line position move by one line; no inventory is edited here. `CompactOriginalNeckReadback` `107d46bc5e03bbb8be33b3759b1d90862a646898` is untouched.

The candidate source was fetched back exactly and its Git blob and SHA256 were independently recomputed. This handoff requires paired source review before any later metadata checkpoint. It supplies no compiler, fresh-audit or topology-activation claim.
