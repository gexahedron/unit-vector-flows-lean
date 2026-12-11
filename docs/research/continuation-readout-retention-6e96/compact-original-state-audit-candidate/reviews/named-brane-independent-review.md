# Named-brane compact original-state directional attachment

## Decision and exact source

**PASS for independent full source, mathematical and inspected primary-API review. UNCOMPILED.** This report covers the exact 254-line source at commit `873ba46ca8b26799341bfd1d87c1c87c39f9be21`, path `docs/research/continuation-readout-retention-6e96/named-brane-original-state-candidate/JainFirst/Pairwise/NativeNamedBraneCompactOriginalStateDirectional.lean`.

The source is 14,464 bytes, SHA256 `ec35c68962a10f9d266185e17aa946b9013eedfb0e764a2dee6bfd55af9aef60`, Git blob `94b0787e5f89f442d15417df0b9743cd5e1a5906`. All source lines, both complete theorem statements and both proof bodies were read. No source was edited. No Lean/Lake invocation or compiler acceptance is claimed. Reviewer: evidence_review, separate from author witness_geometry.

There are two public theorems, no explicit private helpers and no public definitions. There are two source-written local instance commands and one proof-local finite-dimensional instance binding. These are source counts only: the audit must discover every actual generated declaration from compiler module origins.

## Primary sources and precise dependency boundary

The substantive caller is the exact one-import correction `72cb46badd8e4247f366b2b05f23004338f1b5f0`, logical owner `JainFirst.Pairwise.NativeCompactPhysicalOriginalStateDirectional`, 19,021 bytes / SHA256 `0f86968a8ec811e2234b5c1935c43dbc6e48c586222ff63a546390daf26158cb`, blob `bcad289709b9220a968c3ea2cb293c764e01490a`. Its complete independent review is preserved unchanged in `original-state-independent-review.md` from commit `7c52b14642f030c851929aca17341a06dacf55ba`, SHA256 `abb993e174a69fb7e1952dc466b26f113ddb8863671f209095c2771b665a00b3`.

The two production interfaces used directly for the new adaptation were independently read in full:

| Production owner | Bytes | SHA256 | Git blob |
| --- | ---: | --- | --- |
| `JainFirst/Pairwise/NativeSelectedContinuationRegularityBranes.lean` | 10,105 | `6b3d2326c35b99b446a2a444ab8b0e95aac94f69d10290386cc0ae27caa972e7` | `d880e5bd0a0ed298e8a3baba1a1e08c18873d633` |
| `JainFirst/Pairwise/NativeSelectedContinuationRegularityChartProperty.lean` | 10,739 | `b3d080a90137f217a65d20aa3653fd7323d0886a7748267071166ef59d199b55` | `28a37a6a422db4cf8ff621589152892a84ec5b6e` |

Their complete bytes agree at the authored reference `916e927b6bdb9dde0f3dc155eb1594edf171711c` and the prospective package base `5cdc32f0f225d0a49e8c075f48a25482bbd55143`. The complete direct-import check for all four package owners is in `PRIMARY-COMPATIBILITY.json`: 18 distinct production imports, each present and byte-identical at those two commits. This is a direct-input comparison, not a substitute for the later complete source/import receipt checks.

No historical nine-family selector draft is imported. In particular, the named theorem does not depend on integrating the earlier `NativeSelectedContinuationRegularityReadoutBranes` or `ReadoutPaper` research drafts. The only new logical dependency is the four-owner chain explicitly listed in this package.

## 1. Universal directional result on the supplied original C,x

`exists_namedBraneCompactOriginalState_directional_rightInverse` keeps the original named `low` and `high` BraneData records, their model/carrier structures and Lagrangian embedding hypotheses. Its family, current parameter, physical continuation solution, two physical endpoint chords, positive spectral weight bounds, actual endpoint spectral realizations and full end-jet hypotheses are supplied unchanged.

The theorem takes the supplied `C` and arbitrary `x`, the same chart's geometric readout `g`, the original core membership, equality of the represented whole physical map with `u.map`, and surjectivity of the original weighted state derivative. It does not assume `x = 0`, equality of the chart-centre parameter with the current parameter, directional Fredholmness, a directional inverse, or an auxiliary-chart coefficient identity.

The result chooses one actual coefficient `N` before the slope. It retains the literal full `spatialCoefficientFirstJet` formula with the original principal and zeroth coefficients, original background, actual `fullBoundedValue x`, and the within-closed-strip transverse derivative at `(0,1)`. It also retains equality with the original weighted derivative and the pure longitudinal slot. For every `|α| ≤ δ`, the corresponding weight-zero directional operator on the original `C.planes` is Fredholm and has a bounded right inverse. The existence of each inverse is quantified after the slope; the statement does not assert a common operator-norm bound for all slopes.

### Complete brane equality, not only support equality

After substituting the two displayed support equalities, the proof forms `j₀` and `j₁` from the original embeddings using `SmoothEmbedding.ofIsSmoothEmbedding`. It then proves equality of the entire reconstructed embedding-BraneData record with the original `low` and `high` records. This is the same production proof by cases and `SmoothEmbedding.coe_ofIsSmoothEmbedding`. The separate range identities identify supports for the chord and strip membership casts; those range identities are not used to infer tangent-space equality.

The original production block from `subst L₀` through the full `hAllEnd'` proof is exactly 3,441 bytes with SHA256 `49b4d0bcc663e0051936976a219eb5d6e6fbc581697490d3686f32946743e867`. Replacing its one occurrence of parameter `a₀` by `a` gives every byte of the new 3,438-byte block, SHA256 `f9367e10a1d6c841c1084afc6afa06fabc0030ab1645b4bdfffda289ba21a43b`. The exact comparison was executed independently and repeated natively while freezing this package.

The adapted input and output Hamiltonian chords retain their exact value paths, equations and smoothness; only support membership proofs are transported. The adapted continuation strip keeps the exact map, asymptotic fields, smoothness, equation and finite-energy field. The full end-jet predicate is read back by its defining fields. Each actual spectral realization is transported along equality of the full brane records, with the same `chordFlow ... 0`, original gap and original chord path. The all-parameter full-end-jets hypothesis is transported through a continuation strip with the literal same physical map.

### Rewrite a universal interface before applying it

The additional proof after that production block first proves `hAttachment` universally for every chart `C'` and state `x'` over the embedding branes. It calls the already reviewed arbitrary-state result from 72cb with the actual converted geometric inputs. Its conclusion explicitly contains the full coefficient formula, completed derivative identity, longitudinal slot and all-slope operator result.

Only after constructing this universally quantified interface does the proof reduce the three transparent record definitions and rewrite the full brane/range equalities in `hAttachment`. This transports the entire dependent chart/state telescope at once. The final application is to the supplied `g`, `hx`, `hMap` and `hOnto` on the supplied original `C,x`. It does not choose a new witness at this named-brane layer or identify unrelated chosen charts by support alone.

The substantive auxiliary centred reference remains internal to the reviewed 72cb theorem. That theorem identifies its independently selected coefficient by the full raw first-jet formulas at zero and transports the directional property back to the original arbitrary state. The named layer does not replace or weaken that argument.

## 2. One use of a strong initial regularity witness

`exists_namedBraneCompact_directional_regularWitness` assumes `NativeRegularAtWithChart` with the property `Nonempty (ChartReadoutGeometry incl C)` on the same chart. The production definition is the exact nested tuple: one `C`, its property, one `x`, state-domain membership, core membership, whole physical-map equality, section zero, the actual original weighted derivative's Fredholm property, its exact index equality, and surjectivity.

The proof unpacks that tuple once, obtaining `C,g,x,hDomain,hCore,hMap,hZero,hFred,hIndex,hOnto`. It returns all of those fields unchanged under the same two existential witnesses. It then applies the first theorem to those same data. No field is discarded to select a different `C`; no previously chosen weak `NativeRegularAt` witness is retroactively enriched with geometric readout data.

This corollary is useful when an initial selector has retained the stronger property. It does not by itself construct that stronger selector for the nine paper families. Those initial-selection suppliers remain separate work, and the full breaking sliced-inverse action remains Open.

## Bindings, elaboration and audit obligations

Both public theorem telescopes bind their concrete family, branes, current parameter, physical strips, spectra, end jets, chart/state and readout arguments directly. Every mathematical hypothesis used by the two proofs appears explicitly in those telescopes. The ambient section only contributes the finite sphere-product index and the normed finite-dimensional feature space; the local properness instance is proved from finite dimensionality. There is no newly added Fredholm, inverse, desired-symbol or frame-conjugacy premise.

The full-record casting pattern matches production source exactly. The remaining new elaboration step is the dependent universal-interface rewrite before application to the original chart. Its mathematical content and argument order have been inspected, but only the forthcoming actual Lean build can certify its elaboration under the pinned module-transparency rules. The same applies to all three uncompiled upstream compact owners. No linter suppression, changed compiler budget or speculative source mutation was introduced in this review.

The prospective audit lists both named public heads explicitly, imports this owner publicly and with `import all`, and scans all declarations by actual module origin. The two source instance commands and their proof-local typeclass binding must be included in that actual generated-origin scan; neither their generated names nor their total generated declaration count is predetermined. Acceptance still requires the exact fresh compiler receipts and independent review of the complete rendered actual public and private types across the whole compact package.
