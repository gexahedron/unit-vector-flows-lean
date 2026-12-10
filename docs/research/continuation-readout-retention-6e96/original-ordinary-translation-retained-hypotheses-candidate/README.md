# Explicitly retained original StageWeight premises

**UNCOMPILED SOURCE CORRECTION. Independent review pending. No production, controller, workflow, manifest or blueprint change.**

## Exact correction

The historical source at `5de3ba8e447df36e9b95c1697b139a1583d427dc` declared `hw : StageWeight G φ P δ` as an ambient section variable and used it only in the two public proof bodies. Lean does not retain an ambient section hypothesis merely because an intended proof body refers to it. Both public declarations therefore need an explicit inclusion.

This separate copy inserts exactly `include hw in` before each public declaration. Removing those two lines reproduces every byte of historical source SHA256 `da82ba09bbbd524cf4393a3f1dcff371b42abae3b27049869d497c26cbd8cca8`. Every proof, import, option, declaration-local binder and conclusion is otherwise unchanged.

This is **not a theorem-type-preserving claim**: it restores the intended exported `StageWeight` premise. No compiler was run on this wrapper, and no reproduced diagnostic for this wrapper is claimed. The correction follows the concrete proof-only section-hypothesis problem observed in the separately owned directional build.

## Hypothesis audit

| Declaration | Premises retained by declaration-local binders | Section premise explicitly included |
| --- | --- | --- |
| `exists_originalOrdinary_translation_of_stageWeight` | `hs`, `hH`, `hu`; original given chart and strip | `hw` |
| `exists_originalOrdinary_translation_of_originalPacket` | `hPacket`, `hH`, `hu`, packet indices; original given chart and strip | `hw` |
| Private `originalOrdinary_translation_of_ambientEndJets` | `hH`, `hu`, `hRate`, `hEnd`; original chart and strip | None needed |

The remaining section data occur in the declared argument/result types. The graph, incidences, family, parameter, stage, original weight and endpoints are the same ones indexing the displayed original chart and strip. No inverse, Fredholm certificate, normalization or new chart premise is added.

## Proof-base compatibility

All five direct imports exist at immutable proof base `823065e09d10b0251c770b0f399ce9424fd15f50` and have exactly the same Git blobs and UTF-8 bytes as at the later inspected `ddf9be6c554ab60181fd0a97709930fd7aa34159`. The same comparison also passes for the directly used `stripJet`/`StripW1p` and `OriginalLocalPacket` definition owners. Full SHA256/blob records and API mappings are in `BASE-COMPATIBILITY.json`.

There is no need for a newer-main source parent for these APIs. This source check does not establish a fresh build or admission of any cached output.

## Minimal prospective audit

This one implementation owner has two source-written public theorems, one private theorem helper, and one anonymous local `Fact ((1 : ℝ≥0∞) ≤ 4)` instance. There are no new named definitions or structures. The audit should print and independently inspect both full public types, the private helper type/dependencies, and actual owner-origin declaration/axiom records, including generated declarations. In particular both public printed types must include the original `hw` premise and retain the full raw jet, physical value slot, nonzero and same-`C.linearization` kernel conclusions.

An implementation root plus one exhaustive audit root is the minimal proposed two-root scope. Actual generated names/counts must come from elaboration; they are not invented from this source inventory. No audit source, manifest or workflow is activated by this checkpoint.
