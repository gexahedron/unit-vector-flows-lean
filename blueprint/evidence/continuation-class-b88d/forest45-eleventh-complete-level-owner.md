# OriginalCompleteLevelReadback — actual tenth-error repair

**Source-only candidate for the next forest retry.** No new normal/fresh compiler acceptance is claimed.

## Bound execution and source

The complete actual owner packet is `27cfa777ad57635a4370400be1fdac704689b056`. It binds source `ab032605500ac96953a5298c1623e024cde9fcb9`, run 48829111173 / job 150138350045, attempt 1, and the complete owner block at raw lines 2423–2470. Raw SHA256 is `cb05fe4175b015cb43111d7e6bf0e120cae54e598f01a2d44161f33bcec3c902` (405,044 UTF-8 bytes). The run failed during normal compilation, with zero strict invocations and zero audit markers.

The exact executed source is `3b376bb4fc005047de0058327c5fc5487f837dff`; its bytes match the previous paired candidate. The new source is:

- Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalCompleteLevelReadback.lean`.
- Candidate blob: `80a6e6b7a975dc4c933af91fe697c3095fdfefd6`, fetched back exactly.
- Candidate SHA256: `6e78502053cff07f6397a75d07a27edab02f4e6cd48460be3b5115b4edeb46a7`.
- Size: 17,866 → 17,990 UTF-8 bytes; 345 → 347 source lines.
- Exact machine report: `275a76c917bdc6ef374a9e33f4b39343635fa262`.

## Three actual proof repairs

**Applied center composition, error 204.** The full context shows the sole discrepancy in the local window estimate: `(A.ordered.centre ... ∘ P.τ) (P.retains.select (σ n))` versus the same function written with nested application. The candidate adds only `Function.comp_apply` to the existing `hw` simplification. This is the pointwise case, distinct from the previously corrected unapplied functions under Tendsto. Pinned Lean Core `8e32158627177a2fa009755be2dd46b2e75f5319`, `src/Init/Core.lean` at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, line 68 supplies the exact reflexive identity.

**Typed norm projection, error 207.** The old expression applies `.trans` to an untyped `by simpa` term, so the tactic has no expected type. The candidate first proves the explicit local statement `hxnorm : |x.1| ≤ ‖x‖` using the same `norm_fst_le x` and existing `Real.norm_eq_abs` simplification. It then proves the original `hxre : |x.1| ≤ B₀` as `hxnorm.trans (hBound x hx)`. I fetched and read the pinned mathlib primary `Mathlib/Analysis/Normed/Group/Constructions.lean`, blob `ef3202d5e9160cb5153440bfe02c93b6eba36bbb`, at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; lines 250–263, especially line 259, state the exact product-coordinate inequality. No new bound is assumed.

**Stored puncture representation, error 261.** The actual subtype property is membership in `orderedRootPunctures ... j`, whereas the goal uses `A.punctures j`. The candidate adds only `CylindricalBubbleAllSiteLevelReadback.punctures` to the existing `hLevel` simplification. The defining source at the exact executing commit is `CylindricalBubbleAllSiteLevels.lean`, blob `8c1401d42603575d29767fb9e886c591de6cbfab`. Lines 156–161 show that `punctures` is precisely the same `orderedRootPunctures` family used by `Site`. The original stored point and finite set are retained; no replacement or minimality assumption appears.

## Exact preservation

The machine report verifies three unique forward replacements and exact complete-file inversion. All six full I10 canonical public headers and hashes remain unchanged. Their positions are now 115, 177, 219, 249, 283 and 313. All four private theorem regions, including their proofs, remain exact. This owner has no material definitions.

All variable blocks, imports, options, axiom prints and every byte outside the three proof regions are unchanged. There is no heartbeat increase, new declaration, additional premise, weakened quantifier or guard change. The same supplied A/P, original W-dependent data, strict clock, forest, original maps, full puncture sets, literal payload root indices and full circle/rectangle cuts remain in the statements and proofs.

The actual tenth log now prints only the standard three axioms for the first filled-level theorem and the root-cut shrinking theorem. It still reports the three errors above and downstream sorryAx prints, so that progress is not promoted to module or fresh acceptance.

The compact readiness checkpoint `3adbb17c0917801ce02330e87c06563427df418b`, its readback `46a50e1c15ca4a20e3529f30b5127a18a5ffe93a`, and all other sources remain untouched. No inventory, control, branch/ref, workflow or action-status mutation was performed. The conservation action remains Open.
